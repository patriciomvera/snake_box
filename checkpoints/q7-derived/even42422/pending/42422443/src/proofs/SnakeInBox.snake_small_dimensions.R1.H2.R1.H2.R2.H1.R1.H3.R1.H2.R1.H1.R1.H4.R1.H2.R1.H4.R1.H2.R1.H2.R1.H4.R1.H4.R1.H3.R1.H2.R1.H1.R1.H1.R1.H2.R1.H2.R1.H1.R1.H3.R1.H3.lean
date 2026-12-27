import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 7231952416195958210572) (lf 57349)) (node (lf 1581217) (lf 954876383787122766) (lf 7748542335944778924082) (lf 1581217)) (node (lf 118211393151111) (lf 963865985822670894) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 129755190755376) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3277117) (lf 7453286327881157722132) (lf 13624254603)) (node (lf 15570763945) (lf 864770298393133072) (lf 7674737355146901635140) (lf 15570763945)) (node (lf 1695823) (lf 1080969471739166784) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1062960569982378058) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570224147) (lf 3285391) (lf 120952453464100) (lf 5570224147)) (node (lf 1089973376620322978) (lf 16107044888) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241820741) (lf 111063492804616) (lf 6241820741) (lf 6241820741)) (node (lf 16577880275) (lf 129749620129800) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 13087506460) (lf 8707908131370195288106) (lf 1286173)) (node (lf 68723839311931) (lf 7895990182247599030312) (lf 68723839311931) (lf 68723839311931)) (node (lf 1126020867820241050) (lf 945837291984273428) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658288700) (lf 990899676335603720) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3408153) (lf 8560172032700990390284) (lf 1597575)) (node (lf 30239724199943) (lf 9663873040) (lf 7305793459875714990136) (lf 30239724199943)) (node (lf 7047012361) (lf 12483231802) (lf 7047012361) (lf 7047012361)) (node (lf 16040927463) (lf 945860937456959544) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940491) (lf 3260743) (lf 7674692292762348781588) (lf 9731940491)) (node (lf 8633913991695749628042) (lf 8043735258429244735504) (lf 9002947964452679057476) (lf 8633913991695749628042)) (node (lf 5436465229) (lf 119854821228620) (lf 5436465229) (lf 5436465229)) (node (lf 16175194343) (lf 1062970471157170268) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 891820483057057828) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 8053686296) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 860268902083624972) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 936842186350477320) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386186381) (lf 954870335063883822) (lf 936852081955274800) (lf 103914386186381)) (node (lf 532543) (lf 819747499211669544) (lf 532543) (lf 532543)) (node (lf 16980353243) (lf 107758515421220) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 1098989367538040840) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 9002947933666353479692) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 6715371526736136437776) (lf 8117504242315940200504) (lf 8486322024707362447522)) (node (lf 99740291179273090748661770) (lf 117661971955796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820840) (lf 891820484734795844) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892722831) (lf 3490127) (lf 8707773011286746021908) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 85767007469592) (lf 8707854103567829532742) (lf 91277957943850287122169870)) (node (lf 63228026200147) (lf 963886876543598676) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991999184976) (lf 990868890009567240) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691192343) (lf 878287698908119056) (lf 1062970465587003428) (lf 3691192343)) (node (lf 66524816023593) (lf 100066027552796) (lf 66524816023593) (lf 66524816023593)) (node (lf 135254360342678) (lf 891789698409218060) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577781943) (lf 134148203610120) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939724) (lf 14631067738) (lf 1098987168514752560) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 8855364989270316662824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 17181671584) (lf 882796792805621798) (lf 17181671584) (lf 17181671584)) (node (lf 2105591) (lf 666609713886167052) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 6789149498030877360148) (lf 13356032135)) (node (lf 26940786647049) (lf 8855220860888101011472) (lf 8707746011679214305340) (lf 26940786647049)) (node (lf 59929625469003) (lf 8855364996966898057270) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 936857586962661446) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907429028706310520840) (lf 3277149) (lf 828753594659684388) (lf 82209907429028706310520840)) (node (lf 62125695639569) (lf 92367030124568) (lf 9003056057440805912656) (lf 62125695639569)) (node (lf 8929206034056162730178) (lf 81368088477704) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731804368) (lf 990873288056143880) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1269787) (lf 107214597963800) (lf 8560226090190170095654) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 981870486714155036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 105013292859412) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 1044936275599491080) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564827) (lf 954870336271843392) (lf 1099008059235991600) (lf 1564827)) (node (lf 97926681115943859833552900) (lf 11677925422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 105015306240048) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 1098955282677268492) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 8560117989505461846028) (lf 155655)) (node (lf 417827) (lf 981901280086278228) (lf 7748569357542543196210) (lf 417827)) (node (lf 1035941177349128326) (lf 116560447045686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443580645) (lf 882810542271004722) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624369291) (lf 3440961) (lf 7231952420594004721684) (lf 13624369291)) (node (lf 10994520702000933650442) (lf 864770301345923088) (lf 8707755023276515573828) (lf 10994520702000933650442)) (node (lf 100949364644900102929432590) (lf 113257751363660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 990906273606893648) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 3482023) (lf 882803388063301668) (lf 10403094675)) (node (lf 1499191) (lf 100060658843672) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 115461539381256) (lf 5704818709) (lf 5704818709)) (node (lf 16309182643) (lf 882796790993436680) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537319477269) (lf 107212853674012) (lf 882803388063301680) (lf 33537319477269)) (node (lf 1423205656064114716) (lf 100066832859176) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725718605909) (lf 1044916484390510612) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245757) (lf 909835981346619400) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335443) (lf 3473693) (lf 7674737324360576057356) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 963849490866044944) (lf 8117450199120411656248) (lf 88858040197222780681601030)) (node (lf 860229) (lf 131954281152576) (lf 860229) (lf 860229)) (node (lf 16040911047) (lf 882808887433527356) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246853) (lf 3195211) (lf 7305793440084505690132) (lf 10537246853)) (node (lf 15906349197) (lf 8855401004873196158992) (lf 9002956971651933814852) (lf 15906349197)) (node (lf 62127843434513) (lf 8043735292514105196622) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 1062977062656868447) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 1062957271447273508) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 981901273039798296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 747674510333100044) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706416615636) (lf 1098971775351734280) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 103914654638229) (lf 107214061633582) (lf 909834881834975280) (lf 103914654638229)) (node (lf 1581247) (lf 864783492532666408) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 111057050353700) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345000124) (lf 1062963868517138440) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 8707908114877520871436) (lf 13221666949)) (node (lf 1384489) (lf 7822176171160722800656) (lf 8707809059874974351416) (lf 1384489)) (node (lf 129207314768011) (lf 131955757547606) (lf 129207314768011) (lf 129207314768011)) (node (lf 1080992019110461608) (lf 945863686705791044) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706439) (lf 3277139) (lf 8707800032884510294036) (lf 13892706439)) (node (lf 855780147877691534) (lf 85769960259608) (lf 8707800062571324244042) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 1080980466855444564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279994892218925104) (lf 81366276538376) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429642899) (lf 878301992559493136) (lf 828753594659766310) (lf 14429642899)) (node (lf 11511308765289750265880) (lf 113260167282716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120885333) (lf 936853735249412108) (lf 8120885333) (lf 8120885333)) (node (lf 8658034805) (lf 936846584397053960) (lf 8658034805) (lf 8658034805))) (node (node (lf 778273) (lf 1597560) (lf 1062960569982206000) (lf 778273)) (node (lf 1153027620231119008) (lf 954855488033030184) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 860290894329774122) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 7453151215494289850380) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1677860873) (lf 3309875) (lf 828743699055116308) (lf 1677860873)) (node (lf 57727112224777) (lf 105562780467216) (lf 7674755365147364638780) (lf 57727112224777)) (node (lf 59928820162629) (lf 7896134307331279798330) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 1044943978019749958) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 3514795) (lf 1062940778772611108) (lf 114908697059469)) (node (lf 11216124826914795094032) (lf 954858784151683096) (lf 8707908153360427843666) (lf 11216124826914795094032)) (node (lf 8929206034056095482002) (lf 12818087944) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255348851) (lf 91262015537160) (lf 8255348851) (lf 8255348851))) (node (node (lf 6107127819) (lf 10939367448) (lf 9003074048749571244070) (lf 6107127819)) (node (lf 103916399583387) (lf 8043708243428550230044) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 105013292957716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 891816085010481160) (lf 16846250203) (lf 16846250203))) (node (node (lf 855771900466610318) (lf 1080971125838446656) (lf 7674728338052042227762) (lf 855771900466610318)) (node (lf 125357547602052) (lf 864786791067549742) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925315) (lf 107764957872176) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 882782497342357516) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 7674692288364302270476) (lf 1106053)) (node (lf 1315073083908046852) (lf 117660831383638) (lf 8560235103986494619698) (lf 1315073083908046852)) (node (lf 581701) (lf 138550679928886) (lf 581701) (lf 581701)) (node (lf 16443547845) (lf 936853737799548978) (lf 16443547845) (lf 16443547845))) (node (node (lf 42332338626565) (lf 3547567) (lf 7748461254658811691028) (lf 42332338626565)) (node (lf 90068884532267569981440010) (lf 79172890886160) (lf 8117477227315245695044) (lf 90068884532267569981440010)) (node (lf 131405666967751) (lf 1080980466318344268) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 990907373118521426) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3277173) (lf 1044932977064558628) (lf 14161207443)) (node (lf 30239992635415) (lf 954868679756480536) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 127550328659976) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1044926379994693640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51131384569869) (lf 864783498371137576) (lf 891813885987192880) (lf 51131384569869)) (node (lf 12685107357) (lf 113260972589096) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556749) (lf 105014769303588) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719085) (lf 1044943972181000200) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3408159) (lf 8117477196528920117260) (lf 872488965)) (node (lf 100617059377319) (lf 6198808649475800924176) (lf 8117459206319666413624) (lf 100617059377319)) (node (lf 663561) (lf 14630469708) (lf 663561) (lf 663561)) (node (lf 15503777959) (lf 945860937725395004) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301739535) (lf 3342667) (lf 8117450179329202356244) (lf 5301739535)) (node (lf 129754989936780) (lf 981863891657768976) (lf 8707908145663846449220) (lf 129754989936780)) (node (lf 7583965201) (lf 8855401038958056620110) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 76968229961736) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771907383428) (lf 3359103) (lf 1044946171204288548) (lf 85771907383428)) (node (lf 1515577) (lf 117655797940248) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 76972189679628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 107756703318024) (lf 8121147495) (lf 8121147495))) (node (node (lf 121508719763613) (lf 13087752250) (lf 1044942872669356080) (lf 121508719763613)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 1135028616763703452) (lf 120959097602084) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056879) (lf 1098993765584617480) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 81367081975828) (lf 2617319431)) (node (lf 57727112241189) (lf 756683910288834576) (lf 9003002001051137835064) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 16107110512) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957033566376) (lf 1044942872669356095) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9346855575561) (lf 3293529) (lf 9002956945263654748180) (lf 9346855575561)) (node (lf 35737416622121) (lf 837761893560287256) (lf 8707908148962381332554) (lf 35737416622121)) (node (lf 118211795902611) (lf 1080981566367072342) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347177) (lf 801722100888010760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870385950048390) (lf 981874338628845584) (lf 1044926379994775590) (lf 963870385950048390)) (node (lf 105565532897448) (lf 10469965852) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120885273) (lf 990896930777956364) (lf 8120885273) (lf 8120885273)) (node (lf 8121032761) (lf 1098976173398310920) (lf 8121032761) (lf 8121032761))) (node (node (lf 778255) (lf 954870335600754742) (lf 1098992666072973360) (lf 778255)) (node (lf 614467) (lf 1134999473396580392) (lf 614467) (lf 614467)) (node (lf 942187) (lf 936842187357421610) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 9002677717688710758412) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1138699) (lf 3506487) (lf 909808493555744788) (lf 1138699)) (node (lf 57728185999369) (lf 117657408552976) (lf 7748569363040101335100) (lf 57728185999369)) (node (lf 59928820162573) (lf 7896134310629814681664) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 936859785985917002) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936836693155233932) (lf 3309923) (lf 936842186350477348) (lf 936836693155233932)) (node (lf 11289668611578869858322) (lf 12214255640) (lf 9003056064037875679324) (lf 11289668611578869858322)) (node (lf 7852433491) (lf 105015306240008) (lf 7852433491) (lf 7852433491)) (node (lf 7986896947) (lf 101158828146696) (lf 7986896947) (lf 7986896947))) (node (node (lf 12550643867) (lf 117658683621400) (lf 7231925411090868355114) (lf 12550643867)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139083) (lf 860290892853379092) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 990895278289027080) (lf 2072701) (lf 2072701))) (node (node (lf 2214797329) (lf 113262784528460) (lf 8707746006181656166450) (lf 2214797329)) (node (lf 5839118407) (lf 864786794020339758) (lf 5839118407) (lf 5839118407)) (node (lf 1876069) (lf 111057050353712) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 945832893065068556) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 7453367388276404027404) (lf 1597573)) (node (lf 1315106069256880132) (lf 138551552344184) (lf 9003001997752602951730) (lf 1315106069256880132)) (node (lf 7047094343) (lf 116560715481146) (lf 7047094343) (lf 7047094343)) (node (lf 7047274535) (lf 860290895269298232) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474236461066) (lf 3293509) (lf 9002839851673342902292) (lf 9887797112474236461066)) (node (lf 12550758539) (lf 8043708236831480463376) (lf 7748569367438147846212) (lf 12550758539)) (node (lf 1071971074416656526) (lf 1080981565829988428) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449960495) (lf 1098993765584724050) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 3277175) (lf 990893079265738788) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 105561169854488) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330785941) (lf 129749620613128) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724918087124272316500) (lf 828755793682972680) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85837127663781805736280076) (lf 11678277678) (lf 990893079265738800) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 11275272232) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492372788973043788) (lf 105015708942372) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224653501) (lf 945866977925742600) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 7748569336651822268428) (lf 1409392645)) (node (lf 127005875314855) (lf 8855139796094808195088) (lf 8117477220718175928376) (lf 127005875314855)) (node (lf 50033081294923) (lf 116562057658446) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274537) (lf 1062954528037240892) (lf 7047274537) (lf 7047274537))) (node (node (lf 5301985295) (lf 3539277) (lf 8560181044298291658772) (lf 5301985295)) (node (lf 26941189349391) (lf 756690501989793816) (lf 8707773038774536716358) (lf 26941189349391)) (node (lf 16174948497) (lf 981897976518230094) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695729) (lf 882782497342062600) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954848892909928580) (lf 3506559) (lf 1098992666072973348) (lf 954848892909928580)) (node (lf 31339772715033) (lf 7084306414808068325404) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 846753702135431180) (lf 135804116164807) (lf 135804116164807)) (node (lf 113038991888536552793096246) (lf 115454224236552) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 121508719730829) (lf 1597516) (lf 945864778902454320) (lf 121508719730829)) (node (lf 96718788228421268288176160) (lf 954855485617045544) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 17248788689) (lf 129755190755364) (lf 17248788689) (lf 17248788689)) (node (lf 974943) (lf 1062977062656868360) (lf 974943) (lf 974943)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 1044916484390027284) (lf 11208351879)) (node (lf 31338833174537) (lf 7084333429808762830864) (lf 7453367414664683094076) (lf 31338833174537)) (node (lf 44535388921869) (lf 8043645207327418089526) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398541) (lf 3490139) (lf 8707908119275567382548) (lf 44533509398541)) (node (lf 62126769446959) (lf 954855485616750616) (lf 8560280156475442823248) (lf 62126769446959)) (node (lf 133605361377491) (lf 9298239996915272777818) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107210014928) (lf 891794094777597960) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1677893641) (lf 95668450738200) (lf 7305793449980110340134) (lf 1677893641)) (node (lf 12886417576) (lf 7896071240443822080028) (lf 12886417576) (lf 12886417576)) (node (lf 991257) (lf 1062954524816015372) (lf 991257) (lf 991257)) (node (lf 8389615675) (lf 909828284765110280) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319055) (lf 107214866939962) (lf 1062970465587003440) (lf 1319055)) (node (lf 1663171) (lf 11677564974) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1044940128319766570) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 936825693676011532) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 5033517067) (lf 3391803) (lf 1062930883168043028) (lf 5033517067)) (node (lf 127555698237606) (lf 138548129792016) (lf 8560280145480326545468) (lf 127555698237606)) (node (lf 59929625468941) (lf 954868682172563520) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 990902975072010314) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 3244397) (lf 108856349163556) (lf 1543675923)) (node (lf 102816619585683) (lf 13825064984) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 107764957872136) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 111055640756232) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627467) (lf 13087211544) (lf 8560199070791429079082) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 95668786282536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 891794096455729172) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 891820483057057800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12953329821) (lf 117653516156963) (lf 8117459203021131530290) (lf 12953329821)) (node (lf 5839052807) (lf 7896161322331974303790) (lf 5839052807) (lf 5839052807)) (node (lf 7047258149) (lf 120959097602096) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 7231925394598193938444) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 7453313345080875483148) (lf 90117)) (node (lf 303139) (lf 113262784872526) (lf 8117477217419641045042) (lf 303139)) (node (lf 127008023044231) (lf 1080959576134516782) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 134148203995184) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3350935) (lf 7674647256766074994708) (lf 11476787339)) (node (lf 1400875) (lf 7822284257551779889168) (lf 7748524331441874059332) (lf 1400875)) (node (lf 44535523139655) (lf 954876376337989708) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177963) (lf 1098989367538212938) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570256915) (lf 3375473) (lf 127550328537124) (lf 5570256915)) (node (lf 1089971177395601554) (lf 983064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852499029) (lf 111057050353672) (lf 7852499029) (lf 7852499029)) (node (lf 16577880243) (lf 134148203511816) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944730714125) (lf 878307490923020316) (lf 9003056036550084984874) (lf 15944730714125)) (node (lf 68723570860061) (lf 8855220874082240544808) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126020867820175514) (lf 990896931314827284) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672121417788) (lf 1044942872669356040) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3424537) (lf 8707745985290935238668) (lf 1204363)) (node (lf 56628540203047) (lf 864770297587499024) (lf 7453367412465659838520) (lf 56628540203047)) (node (lf 663621) (lf 138550948364346) (lf 663621) (lf 663621)) (node (lf 16577798375) (lf 990896933730746424) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246859) (lf 3293511) (lf 8117414150532183326740) (lf 10537246859)) (node (lf 12684976269) (lf 8855391997673941401616) (lf 8117513256112264724548) (lf 12684976269)) (node (lf 62127843434573) (lf 1135026961187029068) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 1062970465587028060) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 909834881834975268) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 954876376337989656) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 666609717040283660) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 945849385739436040) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506572230797) (lf 981891932828155950) (lf 1044938474622779440) (lf 121506572230797)) (node (lf 516155) (lf 7084387486198430908456) (lf 516155) (lf 516155)) (node (lf 14832853149) (lf 108864469516324) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 945870276460675080) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 8560235083095773691916) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 7084306408210998558736) (lf 8560226100085774745656) (lf 8486285992611741450374)) (node (lf 99740291233316286277107722) (lf 131955623329876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789404841) (lf 909834889686761540) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3539279) (lf 9002920916466635718676) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 954848888546885656) (lf 8707908146763358076998) (lf 91277957943850287122137102)) (node (lf 102158438020456222141603906) (lf 9298122900026426048596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225344864161882050265136) (lf 1044912086343319560) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5838675991) (lf 878297594512916496) (lf 1062977062656868388) (lf 5838675991)) (node (lf 66524816023577) (lf 102265050841116) (lf 66524816023577) (lf 66524816023577)) (node (lf 135254360244374) (lf 909804095509356556) (lf 135254360244374) (lf 135254360244374)) (node (lf 16577650871) (lf 882803388063301640) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 983075) (lf 936859778536783920) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 9298086847040151207976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752254009504) (lf 105014769352746) (lf 140752254009504) (lf 140752254009504)) (node (lf 2105583) (lf 6789068428839538032652) (lf 2105583) (lf 2105583)))) (node (node (node (lf 891803995751956615) (lf 3195187) (lf 6789167512429386874900) (lf 891803995751956615)) (node (lf 57727649128485) (lf 783705508053106704) (lf 7453376421863937851452) (lf 57727649128485)) (node (lf 51132458688525) (lf 7896071256936496496698) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 945864779774967878) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072140) (lf 3293533) (lf 882796790993436708) (lf 82209907429036952849072140)) (node (lf 62126769446929) (lf 1134999473395925016) (lf 9003074071839315427408) (lf 62126769446929)) (node (lf 8043744303020015894674) (lf 105013292728328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597586640) (lf 1044916484389896200) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3959660571) (lf 107214866432024) (lf 8560235097389424853030) (lf 3959660571)) (node (lf 103916399648939) (lf 85769960652828) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 81370236092436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 1062950674377408520) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 963877535526600768) (lf 7231952437086679138354) (lf 1237135)) (node (lf 125908377182341) (lf 138550143057966) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 105015708942384) (lf 1892547) (lf 1892547)) (node (lf 2105597) (lf 9002758782482003574796) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 8707691942095406694412) (lf 155659)) (node (lf 1368227) (lf 1080980471888609364) (lf 8117504239017405317170) (lf 1368227)) (node (lf 1035945575395639430) (lf 117659958689846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 882803389875388466) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3473729) (lf 7305739396888977145876) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 963849490866470928) (lf 9002902928456405270596) (lf 10994736881380318601250)) (node (lf 114912858300615) (lf 1135020364117164108) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 1044949469739343952) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 3506545) (lf 891810587452260388) (lf 12013707411)) (node (lf 31339772796967) (lf 981884780365135896) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433429) (lf 115455096930312) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 891803990382395400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537050976269) (lf 783718705078321192) (lf 1044932977064558640) (lf 33537050976269)) (node (lf 1423205656265465884) (lf 102265856147496) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725718605901) (lf 1062954525352886292) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180253) (lf 936857579513495560) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597587) (lf 3490077) (lf 8560181039900245147660) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 981863889643962384) (lf 8560172056890246201400) (lf 88859811120685952419553314)) (node (lf 565257) (lf 12885884992) (lf 565257) (lf 565257)) (node (lf 16040911015) (lf 891816086688284732) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 3244363) (lf 7453367392674450538516) (lf 702640716170477700)) (node (lf 12617859212) (lf 963849493148254224) (lf 8560280149878373056580) (lf 12617859212)) (node (lf 7583965261) (lf 954876378753957966) (lf 7583965261) (lf 7583965261)) (node (lf 16040911055) (lf 1099005860212703327) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046451145187332) (lf 3473789) (lf 1098986069003108388) (lf 10182981046451145187332)) (node (lf 9076653869361651925142) (lf 1080980466318344216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 860280996711710732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980628) (lf 97859890708488) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506840682645) (lf 1135014320159031342) (lf 936856480001851440) (lf 121506840682645)) (node (lf 1564859) (lf 7600923341861002149928) (lf 1564859) (lf 1564859)) (node (lf 14832803997) (lf 114355585286180) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513899808129212) (lf 1098992666072973320) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 107762072780933) (lf 3506473) (lf 9003056020057410568204) (lf 107762072780933)) (node (lf 26940786663461) (lf 7895963147455695224848) (lf 9002956965054864048184) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 14362280022) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080992019110461608) (lf 945863680263340100) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892968591) (lf 3293523) (lf 9002947938064399990804) (lf 13892968591)) (node (lf 1071961176664260774) (lf 783718697226534936) (lf 8560235117180634153034) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 8855419057754612645974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 747678904554258440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 878307490117713936) (lf 882796790993518630) (lf 12282159239)) (node (lf 11511308769138242289688) (lf 116558702215196) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 5839167513) (lf 936825694683004940) (lf 5839167513) (lf 5839167513)) (node (lf 8121131113) (lf 945853783786012680) (lf 8121131113) (lf 8121131113))) (node (node (lf 221199) (lf 16912769148) (lf 1098989367538040880) (lf 221199)) (node (lf 1597507) (lf 963862687287787560) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 882810541734133802) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 7674512144379207122956) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2751602697) (lf 3326259) (lf 846758097833033748) (lf 2751602697)) (node (lf 31339370061833) (lf 9664299024) (lf 7748542341442337062972) (lf 31339370061833)) (node (lf 44535388872717) (lf 963875879145537600) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1044943972181205062) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817677) (lf 3162467) (lf 93461709930532) (lf 114909770817677)) (node (lf 11216124835161333678096) (lf 963865983540641816) (lf 9003056058540317540434) (lf 11216124835161333678096)) (node (lf 1744981) (lf 6375637000) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 93461307228168) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107389979) (lf 13086851096) (lf 882798990016774186) (lf 6107389979)) (node (lf 138001394393259) (lf 8855364982673246896156) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 81370236190740) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 909830483788398600) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830105) (lf 105564055994432) (lf 7748515314347014651954) (lf 2214830105)) (node (lf 1026937276495052932) (lf 7822284274044454305838) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 107758515421232) (lf 1925283) (lf 1925283)) (node (lf 2105537) (lf 891789696731316236) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 7748479264659274694668) (lf 1138821)) (node (lf 1315106069458231330) (lf 119859854639194) (lf 9002956961756329164850) (lf 1315106069458231330)) (node (lf 7047012421) (lf 105565599039546) (lf 7047012421) (lf 7047012421)) (node (lf 1099008067021611204) (lf 945860937054306354) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 42333143965709) (lf 3178821) (lf 8117396136133673811988) (lf 42333143965709)) (node (lf 12550791339) (lf 1134986279256686608) (lf 8560199085085080240196) (lf 12550791339)) (node (lf 114912858267791) (lf 116556286296140) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 1044950575089516626) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 3309941) (lf 846777889042399268) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 963875879145439256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 127556167467016) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 1062940778772611080) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85835946946058649289785356) (lf 878307491728326696) (lf 909828284765110320) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 116559507521576) (lf 16980091067) (lf 16980091067)) (node (lf 51132995575837) (lf 93464864047140) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719069) (lf 1062958370958917640) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 8560199054298754662412) (lf 1409359877)) (node (lf 96218610196615) (lf 85771570872336) (lf 8560181064089500958776) (lf 96218610196615)) (node (lf 7047094281) (lf 16107044940) (lf 7047094281) (lf 7047094281)) (node (lf 9076870068535266164902) (lf 990896933999181884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301723147) (lf 3391821) (lf 8560172037099036901396) (lf 5301723147)) (node (lf 15839232140) (lf 9298140877041540218896) (lf 9003056050843736145988) (lf 15839232140)) (node (lf 16174948559) (lf 963883578008715342) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 76969035268104) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 3383707) (lf 1062960569982205988) (lf 954848892909928580)) (node (lf 35737953558569) (lf 1080983764853276696) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653250196) (lf 860285394758287372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 108856349163528) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386137229) (lf 12886237248) (lf 1062957271447273520) (lf 103914386137229)) (node (lf 35738222010417) (lf 864783495485456424) (lf 35738222010417) (lf 35738222010417)) (node (lf 778331) (lf 120952655151140) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 1044956066809085960) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764803079) (lf 3260715) (lf 828743699055018004) (lf 4764803079)) (node (lf 31339370061863) (lf 9297915697060171284496) (lf 8707908139066776682552) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 138554572243056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 1044942878508122180) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 3359067) (lf 8560280123490093989908) (lf 26939175854089)) (node (lf 26941189333009) (lf 864783491727163416) (lf 9003056054142271029322) (lf 26941189333009)) (node (lf 133605361361107) (lf 9298239994716249522262) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507057856721) (lf 828743699054886920) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301653) (lf 1080971122617221136) (lf 1098969576328527910) (lf 31337759301653)) (node (lf 12886417590) (lf 138548935098396) (lf 12886417590) (lf 12886417590)) (node (lf 991317) (lf 990868890211549196) (lf 991317) (lf 991317)) (node (lf 113643749955258445950943288) (lf 846777889042399240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614215221262) (lf 107214598504502) (lf 1044950569250865200) (lf 86441664369572614215221262)) (node (lf 680003) (lf 100067235512366) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 945849386612178986) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058960071049406) (lf 828739301008506892) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 2885787659) (lf 3522871) (lf 936830091722620948) (lf 2885787659)) (node (lf 89464347826477860678582308) (lf 119856431841296) (lf 8560226102284798001212) (lf 89464347826477860678582308)) (node (lf 59929625468997) (lf 8043708263219759530048) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 936859779543466058) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114359947894926) (lf 3342691) (lf 97859890708516) (lf 114359947894926)) (node (lf 11289920815357227327522) (lf 12482723864) (lf 9003074085033454960744) (lf 11289920815357227327522)) (node (lf 5704933397) (lf 105015708942344) (lf 5704933397) (lf 5704933397)) (node (lf 8255332435) (lf 103358119837704) (lf 8255332435) (lf 8255332435))) (node (node (lf 14698127515) (lf 117660831105048) (lf 7305793452179133595690) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 8855401011470265925660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 882810540257738772) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 1044938474622779400) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346521) (lf 116553870311459) (lf 9002893911361545863218) (lf 4362346521)) (node (lf 6912860231) (lf 9298023799943902789678) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 114362027737136) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 990868890009862156) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 7674728317161321299980) (lf 1138823)) (node (lf 1368103) (lf 702640708586242064) (lf 9003056040948131495986) (lf 1368103)) (node (lf 5436399625) (lf 117660227125306) (lf 5436399625) (lf 5436399625)) (node (lf 7449927751) (lf 882810542673657912) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 3342661) (lf 7231970434992514236436) (lf 9887797112474035109892)) (node (lf 15772115115) (lf 927820696129224720) (lf 8117504248913009967172) (lf 15772115115)) (node (lf 1071971074416623758) (lf 117655797940300) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449927727) (lf 1044956066809086015) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 3375481) (lf 1044936275599491108) (lf 1220629)) (node (lf 135802102669491) (lf 116553870311448) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 134148203733000) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 882798990016725000) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86322065875085) (lf 878307492130979886) (lf 1044936275599491120) (lf 86322065875085)) (node (lf 16980091037) (lf 138549740404776) (lf 16980091037) (lf 16980091037)) (node (lf 12839352759550854397980) (lf 105015977410596) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 141304224522429) (lf 990902974870536200) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 8117504218126684389388) (lf 2483134469)) (node (lf 100617059360903) (lf 702640714760290320) (lf 8560199078488010473528) (lf 100617059360903)) (node (lf 58829979639883) (lf 117661569302606) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098345) (lf 1098983325056270396) (lf 8121098345) (lf 8121098345))) (node (node (lf 9731956875) (lf 3359055) (lf 8707754996888236507156) (lf 9731956875)) (node (lf 61026184060971) (lf 10469212184) (lf 8560226107782356140102) (lf 61026184060971)) (node (lf 131955422773392) (lf 9298140911126400680014) (lf 131955422773392) (lf 131955422773392)) (node (lf 70926084186161) (lf 891789696731021320) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 116558702747780) (lf 3539327) (lf 1044950569250865188) (lf 116558702747780)) (node (lf 66524279136297) (lf 7600815248872875294748) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 882810539720867852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 120952453464072) (lf 16577880279) (lf 16577880279))) (node (node (lf 6936696433977169445004) (lf 13826023502) (lf 990900775847247920) (lf 6936696433977169445004)) (node (lf 96718788228421268019740704) (lf 1080956277062467624) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 14832771233) (lf 134153237332004) (lf 14832771233) (lf 14832771233)) (node (lf 909407) (lf 1099005860212703240) (lf 909407) (lf 909407)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 1062930883167944724) (lf 13355835527)) (node (lf 57728185999399) (lf 783705505100316688) (lf 7674728343549600366652) (lf 57728185999399)) (node (lf 51132458688581) (lf 8855301946572114755638) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 1098986074036666436) (lf 16040960235) (lf 16040960235))) (node (node (lf 26940249612297) (lf 3539291) (lf 9003056024455457079316) (lf 26940249612297)) (node (lf 62125695688721) (lf 963862685005709336) (lf 8707854109065387671632) (lf 62125695688721)) (node (lf 120410953375891) (lf 107764958093380) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 909808493555515400) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825410069) (lf 107214061027352) (lf 7674728331454972461094) (lf 3825410069)) (node (lf 1531963) (lf 864776898415689756) (lf 1531963) (lf 1531963)) (node (lf 1549304248285167640) (lf 1062926485121916940) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8255135803) (lf 936849882931986440) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 1135014320964337722) (lf 1098999263142838320) (lf 1564833)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1062954526829281322) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 990868890009763852) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597722763) (lf 3506491) (lf 1098959680723877908) (lf 9597722763)) (node (lf 15570641062) (lf 7084369458605781860368) (lf 8707908141265799938108) (lf 15570641062)) (node (lf 100344827939109294114947140) (lf 8043744292016778559552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788193594314408012) (lf 1044946177043005514) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1812111379) (lf 3260781) (lf 111055640854564) (lf 1812111379)) (node (lf 133603213631667) (lf 14227767320) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 107758515421192) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 114354578292744) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111115) (lf 138551552344088) (lf 8560226092389193351210) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 7084333443002902364200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 909832138022010900) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329235005) (lf 909834881834975240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319069) (lf 119857706909772) (lf 8560181060790966075442) (lf 1319069)) (node (lf 56630687883271) (lf 8855392014166615818286) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 120952655151152) (lf 7852630117) (lf 7852630117)) (node (lf 3408135) (lf 7674647252368028483596) (lf 3408135) (lf 3408135)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 7674674273965792755724) (lf 155653)) (node (lf 319523) (lf 1135020368882270286) (lf 8560199075189475590194) (lf 319523)) (node (lf 1035945575865442498) (lf 102266795671606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6778560549) (lf 860288695843356722) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3375425) (lf 8560090972305744085012) (lf 13624270987)) (node (lf 32438747488267) (lf 7896071233846752313360) (lf 8117459212916736180292) (lf 32438747488267)) (node (lf 100948774286038799349235726) (lf 963883575726948428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 945870277333106768) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570453523) (lf 3408241) (lf 129749620228132) (lf 5570453523)) (node (lf 1089973376418857106) (lf 16912449560) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820693) (lf 114362027737096) (lf 6241820693) (lf 6241820693)) (node (lf 16846315731) (lf 91262686642184) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537051025429) (lf 954870333855924252) (lf 9003074050948594499626) (lf 33537051025429)) (node (lf 68723839311901) (lf 783718702192640040) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126020317460381850) (lf 990873288258060308) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105067245805) (lf 1062957271447273480) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335435) (lf 3375389) (lf 9002893890470824935436) (lf 1335435)) (node (lf 56628003266567) (lf 79169937670160) (lf 7674728341350577111096) (lf 56628003266567)) (node (lf 7047094341) (lf 12885524544) (lf 7047094341) (lf 7047094341)) (node (lf 15638257863) (lf 1044936275599810616) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940485) (lf 3342663) (lf 8560136008302017871892) (lf 9731940485)) (node (lf 15906349227) (lf 954842293893496848) (lf 8560235113882099269700) (lf 15906349227)) (node (lf 44535523155985) (lf 138546787582028) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 1098999268176199772) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046451145187346) (lf 3375485) (lf 936856480001851428) (lf 10182981046451145187346)) (node (lf 135801968320663) (lf 981897974504865816) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206549) (lf 105012755988492) (lf 134705007206549) (lf 134705007206549)) (node (lf 138554908754148) (lf 1044928579017981960) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 121508719730843) (lf 1080971124630487086) (lf 1062952873400696880) (lf 121508719730843)) (node (lf 516151) (lf 7600896320263237877800) (lf 516151) (lf 516151)) (node (lf 139103053766869) (lf 108858027065380) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131228) (lf 990906273405468680) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 8560280119092047478796) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 756683907336044560) (lf 8707800052675719594040) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 14228062292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388457) (lf 909834883244310596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892706443) (lf 3162451) (lf 8117504222524730900500) (lf 13892706443)) (node (lf 96218744414351) (lf 963856087935844376) (lf 9003056051943247773766) (lf 96218744414351)) (node (lf 102157552558725185994768402) (lf 8855419056655101018196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991998988336) (lf 1062926485121237000) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5838659591) (lf 10939924496) (lf 1099005860212703268) (lf 5838659591)) (node (lf 66524279021593) (lf 105563585773596) (lf 66524279021593) (lf 66524279021593)) (node (lf 1108003719927611542) (lf 909832137485139980) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 891810587452260360) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8117414157133615890572) (lf 1335416) (lf 990902974870536240) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 8043735271623384268840) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17181573280) (lf 93464864096298) (lf 17181573280) (lf 17181573280)) (node (lf 2105535) (lf 6936642381429482881036) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1677795335) (lf 3227955) (lf 8707628896098669903892) (lf 1677795335)) (node (lf 31338833158153) (lf 100065222246416) (lf 7674737350748855124028) (lf 31338833158153)) (node (lf 59928551710733) (lf 102262635069498) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 990900776048754758) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849072136) (lf 3342685) (lf 936839987327189028) (lf 82209907429036952849072136)) (node (lf 11215908654132681310224) (lf 11677319192) (lf 8560280157574954451026) (lf 11215908654132681310224)) (node (lf 8929188018558074372242) (lf 81370235961352) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 1062930883167813640) (lf 1990771) (lf 1990771))) (node (node (lf 6107144219) (lf 105564055535640) (lf 8560280133385698639910) (lf 6107144219)) (node (lf 103916399648923) (lf 1134992876326453276) (lf 103916399648923) (lf 103916399648923)) (node (lf 104575551798932480008470554) (lf 747678908379611156) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 1098979471933243400) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 981891934036115520) (lf 7305793456577180106802) (lf 1564823)) (node (lf 125358554259650) (lf 7084369475098456277038) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892515) (lf 101161445556272) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 828739301008605196) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 9002839847275296391180) (lf 286739)) (node (lf 1400995) (lf 116561319755860) (lf 8560226096787239862322) (lf 1400995)) (node (lf 8486466157489704943750) (lf 131953610063926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 891817741525762098) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3506497) (lf 7453313349478921994260) (lf 1155085)) (node (lf 10994736874783047434250) (lf 981863889644388368) (lf 7674755369545411149892) (lf 10994736874783047434250)) (node (lf 131405666967755) (lf 963886874261880908) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980484325) (lf 1062963868517261392) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 3539313) (lf 909824986230177828) (lf 14161191059)) (node (lf 31339772796951) (lf 100063611633688) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327672045637) (lf 120959097602056) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 936839987327189000) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 878297596123529256) (lf 1062947375842476080) (lf 51129237020685)) (node (lf 12953559227) (lf 105564391079976) (lf 12953559227) (lf 12953559227)) (node (lf 51133398229021) (lf 1062930883168428052) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180221) (lf 945864778902454280) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 8707754992490189996044) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1080943082922508304) (lf 8707746009480191049784) (lf 88859811084653856798556166)) (node (lf 7046995977) (lf 138551351017536) (lf 7046995977) (lf 7046995977)) (node (lf 16577781959) (lf 909832140706365500) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3260747) (lf 7674728321559367811092) (lf 1171471)) (node (lf 15839232170) (lf 9298122862643030704144) (lf 8707854102468317904964) (lf 15839232170)) (node (lf 5436448785) (lf 9298113889528636407886) (lf 5436448785) (lf 5436448785)) (node (lf 16040911023) (lf 1099008059235991647) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 3506557) (lf 1044943972181000228) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 116556286296088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 765688908842614796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 138554908639444) (lf 101158828245000) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 103914654638221) (lf 13087719478) (lf 945863679390810160) (lf 103914654638221)) (node (lf 1564855) (lf 7822284270745919422504) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 115461539381284) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 990907372917112840) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3162411) (lf 9003074034455920082956) (lf 1105927)) (node (lf 31338833174565) (lf 8043537100045640073232) (lf 8560280143281303289912) (lf 31338833174565)) (node (lf 981897982089117834) (lf 14630715482) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108541542568) (lf 990899682979577924) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7600842263877932630150) (lf 3342675) (lf 8117513229723985657876) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 11274616856) (lf 8560280153176907939914) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 981902374564741206) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107217) (lf 765693303332175880) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642887) (lf 954852740864573456) (lf 936839987327270950) (lf 14429642887)) (node (lf 106115288719529) (lf 119857237147676) (lf 106115288719529) (lf 106115288719529)) (node (lf 991319) (lf 945860934504169484) (lf 991319) (lf 991319)) (node (lf 66528306077753) (lf 990889780730806280) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778267) (lf 16913031292) (lf 1044949469739221040) (lf 778267)) (node (lf 565315) (lf 1080956277599633448) (lf 565315) (lf 565315)) (node (lf 876647) (lf 882798991828877354) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 8559955859918876213260) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2751668233) (lf 3359031) (lf 882786895388868628) (lf 2751668233)) (node (lf 57728186064937) (lf 113259361976336) (lf 8560199080687033729084) (lf 57728186064937)) (node (lf 59929625501773) (lf 1080969471202000960) (lf 59929625501773) (lf 59929625501773)) (node (lf 9224444023324234301610) (lf 1062958370959122502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87970662170764) (lf 3228003) (lf 801734195516096548) (lf 87970662170764)) (node (lf 1466419) (lf 1080959575597105176) (lf 9003074072938827055186) (lf 1466419)) (node (lf 6241820755) (lf 12818186248) (lf 6241820755) (lf 6241820755)) (node (lf 7852679219) (lf 3221520392) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361555) (lf 113262784528408) (lf 936842186350526506) (lf 10537361555)) (node (lf 102816351084699) (lf 7896161312436369653788) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 860285395295158292) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 936852081955274760) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 107215269593152) (lf 8117450195821876772914) (lf 2214830097)) (node (lf 1026937276495052932) (lf 7896071250339426730030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 108858027065392) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 909804095509233676) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 8560136003903971360780) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1135026965952036954) (lf 8560280139982768406578) (lf 10773348921001831055364)) (node (lf 4765294601) (lf 12482871354) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 990896933328093234) (lf 1892455) (lf 1892455))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 8560117993903508357140) (lf 9887580933094851559428)) (node (lf 11745452171) (lf 7822347307946563190800) (lf 8707773037675025088580) (lf 11745452171)) (node (lf 1071971074416656582) (lf 1135023662652096588) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584210991) (lf 1044950569250971730) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 3342709) (lf 882806686598234148) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 981890277923356696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785989) (lf 127550328922120) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250681444) (lf 1098969576328445960) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85837127537679366701088780) (lf 1080956280485314600) (lf 936849882931986480) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 117659019165736) (lf 12953559197) (lf 12953559197)) (node (lf 68725718556701) (lf 12818186276) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 1098987168514752520) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 8707773006888699510796) (lf 2483101701)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 9002902921859335503928) (lf 127005338443943)) (node (lf 860169) (lf 983116) (lf 860169) (lf 860169)) (node (lf 1908841) (lf 990895278490615868) (lf 1908841) (lf 1908841))) (node (node (lf 3154239495) (lf 3457357) (lf 8707745989688981749780) (lf 3154239495)) (node (lf 1433647) (lf 1080943083460100112) (lf 9003074065242245660740) (lf 1433647)) (node (lf 14027448465) (lf 9298122896727891165262) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946225) (lf 828739301008310280) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 116558702747794) (lf 3408255) (lf 1098989367538040868) (lf 116558702747794)) (node (lf 35737953558553) (lf 131949449314328) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 860288693293219852) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 111055640854536) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 13087801408) (lf 1098986069003108400) (lf 121506572181645)) (node (lf 96716463925156082222497824) (lf 9298023796645367906344) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 778327) (lf 127556167467044) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1062970465587003400) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 846758097832935444) (lf 4765048839)) (node (lf 26940786663433) (lf 95667175669776) (lf 9003074058645175894072) (lf 26940786663433)) (node (lf 44535388921925) (lf 16912449656) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742795) (lf 1044942872669577284) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 3391835) (lf 8707854076080038838292) (lf 26939175837705)) (node (lf 62125695688745) (lf 92364077334552) (lf 9003074068540780544074) (lf 62125695688745)) (node (lf 120410819158163) (lf 1135024762164019286) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419347153) (lf 846758097832804360) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1677910037) (lf 107212048367632) (lf 7231925408891845099558) (lf 1677910037)) (node (lf 12416630952) (lf 7084369465202851627036) (lf 12416630952) (lf 12416630952)) (node (lf 696345) (lf 1044940126306500620) (lf 696345) (lf 696345)) (node (lf 8389615723) (lf 882806686598234120) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319067) (lf 878307492936286266) (lf 1098993765584617520) (lf 1319067)) (node (lf 1614019) (lf 102266258800686) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 990896932791222314) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 882782497342259212) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 5033271307) (lf 3277113) (lf 990873288056373268) (lf 5033271307)) (node (lf 128105521160359) (lf 131951059927056) (lf 8707800054874742849596) (lf 128105521160359)) (node (lf 51132458639373) (lf 7896161332227578953792) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792429645) (lf 945866978798223434) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 114359947894924) (lf 3211625) (lf 101158828245028) (lf 114359947894924)) (node (lf 11289920813158002606098) (lf 12885426200) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995625029) (lf 101161445556232) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 107756703219720) (lf 8255332403) (lf 8255332403))) (node (node (lf 12550627475) (lf 119859854393368) (lf 8560172049193664806954) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 963856090218020892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139035) (lf 882786897200971796) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558125) (lf 1062952873400696840) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362346513) (lf 116559171977292) (lf 7453376416366379712562) (lf 4362346513)) (node (lf 5302181895) (lf 1080959575597350958) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 114355585286192) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 1044912086343614476) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 7748515293456293724172) (lf 1204359)) (node (lf 30239724216359) (lf 756683904919994384) (lf 8560136028093227171896) (lf 30239724216359)) (node (lf 860231) (lf 119859250413626) (lf 860231) (lf 860231)) (node (lf 7986798631) (lf 882806688410271800) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797112474236461060) (lf 3162439) (lf 7305757411287486660628) (lf 9887797112474236461060)) (node (lf 15771984011) (lf 9298086833846011674640) (lf 8560226106682844512324) (lf 15771984011)) (node (lf 1071970524325265550) (lf 1135024762163740748) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449731119) (lf 1044956072647655516) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944596496403) (lf 3449251) (lf 1098979471933243428) (lf 15944596496403)) (node (lf 101717107859607) (lf 117653516156952) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 134153237331976) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250566740) (lf 891806189405683720) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 103914386186389) (lf 107214061273134) (lf 1062950674377408560) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 7084369471799921393704) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 12839492372788973043740) (lf 103360468844580) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 1044946171204288520) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 8560226075896518934540) (lf 4630618117)) (node (lf 127005875364007) (lf 6420223621556246741008) (lf 8707773031077955321912) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 13825409102) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584161833) (lf 1098981670956818492) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956871) (lf 3408207) (lf 9002902902068126203924) (lf 9731956871)) (node (lf 25841409253391) (lf 819740897712504856) (lf 8560235114981610897478) (lf 25841409253391)) (node (lf 1728595) (lf 1080977168320561230) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 909804095508938760) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 89619861536784) (lf 1098993765584617508) (lf 1237015)) (node (lf 66524279136281) (lf 8855193845887406506012) (lf 66524279136281) (lf 66524279136281)) (node (lf 135254360342726) (lf 882782499154460684) (lf 135254360342726) (lf 135254360342726)) (node (lf 16577880247) (lf 127550328537096) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117288054694580748428) (lf 14228676692) (lf 1044943972181000240) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 7822347321140702724136) (lf 106115557171361) (lf 106115557171361)) (node (lf 17181671632) (lf 134148203995172) (lf 17181671632) (lf 17181671632)) (node (lf 115457138689183988937637950) (lf 1099008059235991560) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 1098959680723779604) (lf 11208417415)) (node (lf 57727112241161) (lf 7822203192758487072784) (lf 7748515319844572790844) (lf 57727112241161)) (node (lf 59928551710789) (lf 864791192066850870) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 1098986069003329604) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398537) (lf 3178845) (lf 9003074038853966594068) (lf 44533509398537)) (node (lf 35737416572945) (lf 981877083783626776) (lf 9003002014245277368400) (lf 35737416572945)) (node (lf 133605092909203) (lf 105012755791880) (lf 133605092909203) (lf 133605092909203)) (node (lf 1085498367919587536) (lf 936830091722391560) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410057) (lf 1335320) (lf 8560172046994641551398) (lf 3825410057)) (node (lf 33539064487979) (lf 954848888547278876) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 1098983321835044876) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 945857082320945160) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269911) (lf 107215269232704) (lf 1062977062656868400) (lf 1269911)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1098983323848310826) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 1044912086343516172) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10403029131) (lf 3522875) (lf 7231925398996240449556) (lf 10403029131)) (node (lf 127555698237606) (lf 8855256889685120040976) (lf 9003056046445689634876) (lf 127555698237606)) (node (lf 100344237589254090412032012) (lf 8855401031261475225664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590604) (lf 1044946171204460618) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 3309933) (lf 114354578391076) (lf 3422724115)) (node (lf 133603213598867) (lf 14362001432) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 108864469516296) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 120952453365768) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698373275) (lf 756694358065217564) (lf 8560235099588448108586) (lf 14698373275)) (node (lf 1548349) (lf 783718699239850024) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241098) (lf 909808494965243924) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852675792889672658419804) (lf 936856480001851400) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12953329809) (lf 119859854393420) (lf 9002902918560800620594) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 954858786567913518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 127556167467056) (lf 7315693637) (lf 7315693637)) (node (lf 3424519) (lf 8560090967907697573900) (lf 3424519) (lf 3424519)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 8117396131735627300876) (lf 90119)) (node (lf 352291) (lf 963886881576763476) (lf 9002920932959310135346) (lf 352291)) (node (lf 963883583311200390) (lf 105565330604086) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906709733) (lf 860290894866645042) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3408193) (lf 6936804515414115024916) (lf 11476885643)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 8560181070686570725444) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 981897974504865868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 990906280049344592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3457393) (lf 134148203610148) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 864791188308672536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433477) (lf 114355585286152) (lf 7852433477) (lf 7852433477)) (node (lf 16846315699) (lf 828753594659684360) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143888187405) (lf 963877533110681628) (lf 828760191729549360) (lf 18143888187405)) (node (lf 1423205656265465914) (lf 9297942731852075089960) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810525) (lf 1044940126843371540) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1098986069003108360) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1597579) (lf 3391773) (lf 7453376395475658784780) (lf 1597579)) (node (lf 56628540137479) (lf 954842291477086224) (lf 7748515317645549535288) (lf 56628540137479)) (node (lf 5436383241) (lf 116561118134336) (lf 5436383241) (lf 5436383241)) (node (lf 15638257831) (lf 882810542942093372) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537279629) (lf 3162443) (lf 8707709960891962720276) (lf 10537279629)) (node (lf 15906201741) (lf 8043744265628499492880) (lf 8707809066472044118084) (lf 15906201741)) (node (lf 7583965263) (lf 7896161339924160348238) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 1098999263142862940) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 1044942872669356068) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 963886874261880856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 76972189581324) (lf 134704470204565) (lf 134704470204565)) (node (lf 138554908754132) (lf 1062942977795899400) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 88521223348365) (lf 95668451344430) (lf 891820483057057840) (lf 88521223348365)) (node (lf 516143) (lf 8855274917277769089064) (lf 516143) (lf 516143)) (node (lf 121510733455517) (lf 111063492804644) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131196) (lf 1044949469739221000) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 8707854071681992327180) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7600815242275805528080) (lf 9002947957855609290808) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 138552693194836) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 936856481008582724) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745222791) (lf 3227987) (lf 8560226080294565445652) (lf 11745222791)) (node (lf 131403384971431) (lf 981870486713761816) (lf 8560226109981379395658) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 981901275053113428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991730552880) (lf 1098955282677071880) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282159251) (lf 13087408144) (lf 1099008059235991588) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 10469605404) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 712789) (lf 909804096918732812) (lf 712789) (lf 712789)) (node (lf 8121147509) (lf 909824986230177800) (lf 8121147509) (lf 8121147509))) (node (node (lf 270351) (lf 983107) (lf 1044946171204288560) (lf 270351)) (node (lf 1153027620231151776) (lf 8855392010868080934952) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 860285396771553322) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 7231790286609372577804) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 9002776801278559600660) (lf 22541666230281)) (node (lf 57728185999397) (lf 102264245534736) (lf 8560181066288524214332) (lf 57728185999397)) (node (lf 51132727140421) (lf 1135009369000869946) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 1044943972181000255) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 1044926379994693668) (lf 82209907429036952849055752)) (node (lf 11216124835161333678120) (lf 864786790262095896) (lf 9003002015344788996178) (lf 11216124835161333678120)) (node (lf 8929206032956583854226) (lf 4228153352) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986913395) (lf 1098959680723648520) (lf 7986913395) (lf 7986913395))) (node (node (lf 6107127827) (lf 107215269134360) (lf 8707908129171172032550) (lf 6107127827)) (node (lf 138001394393267) (lf 7896134290838605381660) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 860280997248581652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 882808885621522440) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564815) (lf 1080969474624847936) (lf 7453367409167124955186) (lf 1564815)) (node (lf 116561454579844) (lf 8855256906177794457646) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990891) (lf 105015977410608) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 846753699786522636) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 7305757406889440149516) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1135023667417153620) (lf 9002947954557074407474) (lf 1466531)) (node (lf 5436399685) (lf 12214796342) (lf 5436399685) (lf 5436399685)) (node (lf 15906676933) (lf 891810589130145842) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 3522881) (lf 7674674278363839266836) (lf 42333143932939)) (node (lf 10994736881380117200906) (lf 1080943082922934288) (lf 7748542345840383574084) (lf 10994736881380117200906)) (node (lf 114912858300559) (lf 981901273039798348) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399416036) (lf 1098992666073096272) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013723795) (lf 3178869) (lf 936846584397053988) (lf 12013723795)) (node (lf 65424767508519) (lf 105558217064472) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 120952655151112) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867123) (lf 945847186716147720) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 51131384569877) (lf 837761900606865448) (lf 882806686598234160) (lf 51131384569877)) (node (lf 139101174472891) (lf 11274911784) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605853) (lf 1098983322371915796) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 990900775847247880) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1089541) (lf 3359007) (lf 7674755338759085572108) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 79172890460176) (lf 9002893914660080746552) (lf 88859811120682653817520134)) (node (lf 860241) (lf 14227767372) (lf 860241) (lf 860241)) (node (lf 16577781927) (lf 909830485197799484) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154255887) (lf 3293515) (lf 7748515297854340235284) (lf 3154255887)) (node (lf 15839084684) (lf 8855419019271705673744) (lf 9003002007648207601732) (lf 15839084684)) (node (lf 62127843418129) (lf 8043744299713359953998) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 666609712007053320) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108525670533) (lf 3539325) (lf 990902974870536228) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 981902372551442456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 105012756086796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 103358119936008) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682637) (lf 12483584058) (lf 990899676335603760) (lf 121506840682637)) (node (lf 1564847) (lf 7896071247040891846696) (lf 1564847) (lf 1564847)) (node (lf 139103053717661) (lf 115455096930340) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 1044950569250865160) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 747678904554389524) (lf 1543577607)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 8707854095871248138296) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 138553095848026) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957033582760) (lf 990899676537126980) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1187857) (lf 3277145) (lf 8560235087493820203028) (lf 1187857)) (node (lf 1071961176664227982) (lf 819747494782369816) (lf 8707854105766852788298) (lf 1071961176664227982)) (node (lf 133605092925651) (lf 9298140915524447191126) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192074449) (lf 81367081844744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429905047) (lf 954870333050617872) (lf 945847186716229670) (lf 14429905047)) (node (lf 105565532897448) (lf 131951865233436) (lf 105565532897448) (lf 105565532897448)) (node (lf 712729) (lf 945832893937762316) (lf 712729) (lf 712729)) (node (lf 8121131065) (lf 1044932977064558600) (lf 8121131065) (lf 8121131065))) (node (node (lf 188431) (lf 878307492667850806) (lf 1062963868517138480) (lf 188431)) (node (lf 581699) (lf 9298239969427482083368) (lf 581699) (lf 581699)) (node (lf 942183) (lf 891806191083634730) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 8707529812508821061644) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 891794094777827348) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 116557896908816) (lf 8707773033276978577468) (lf 57727649128457)) (node (lf 51132727140365) (lf 105561169952832) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 1098987168514957382) (lf 1941613) (lf 1941613))) (node (node (lf 114358941237388) (lf 3260771) (lf 909820588183601188) (lf 114358941237388)) (node (lf 63225878470707) (lf 95665565057048) (lf 8707908158857985982556) (lf 63225878470707)) (node (lf 5704933445) (lf 6375735304) (lf 5704933445) (lf 5704933445)) (node (lf 7986896979) (lf 97859890610184) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537361547) (lf 116561319460888) (lf 1098971775351783466) (lf 10537361547)) (node (lf 138001260109995) (lf 954848890963263516) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439131) (lf 828743701672427540) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 945859281344233480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346525) (lf 1135014321366990912) (lf 8560172053591711318066) (lf 4362346525)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 111063492804656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 936825693676109836) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 7305793435686459179020) (lf 1335429)) (node (lf 10773348921001831055364) (lf 131954482544752) (lf 8707854092572713254962) (lf 10773348921001831055364)) (node (lf 663623) (lf 113262180548666) (lf 663623) (lf 663623)) (node (lf 7047274567) (lf 1062954527366152242) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797105876965343236) (lf 3260741) (lf 8707691946493453205524) (lf 9887797105876965343236)) (node (lf 15772016811) (lf 7896134284241535614992) (lf 9002920942854914785348) (lf 15772016811)) (node (lf 936862535504150670) (lf 981902372551442508) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449960527) (lf 1062964968028889170) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161436819) (lf 3252619) (lf 936849882931986468) (lf 14161436819)) (node (lf 101717107957927) (lf 1080969471201902616) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206611) (lf 129755190755336) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681428) (lf 93461709930504) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85837127663781805736280084) (lf 1080971124227833896) (lf 945857082320945200) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 131952670539816) (lf 16980123837) (lf 16980123837)) (node (lf 68725718491165) (lf 6375735332) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653533) (lf 936859778536783880) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 9002920912068589207564) (lf 4630585349)) (node (lf 100616656707719) (lf 7895909104260166680592) (lf 7674755362948341383224) (lf 100616656707719)) (node (lf 1663051) (lf 16912449612) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 1044940129527726140) (lf 8121032807) (lf 8121032807))) (node (node (lf 5301723143) (lf 3490125) (lf 9002893894868871446548) (lf 5301723143)) (node (lf 26941189349415) (lf 1134986279257047056) (lf 8560199086184591867974) (lf 26941189349415)) (node (lf 132505178595473) (lf 8855419053356566134862) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 846753699786227720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558232961156) (lf 3473791) (lf 1044949469739221028) (lf 116558232961156)) (node (lf 66524816023607) (lf 92369446043676) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839151175) (lf 860290892316508172) (lf 5839151175) (lf 5839151175)) (node (lf 7986798679) (lf 114354578391048) (lf 7986798679) (lf 7986798679))) (node (node (lf 121508719730837) (lf 1335372) (lf 936857579513495600) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 927833887450169384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 127550328922148) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 1098999263142838280) (lf 1007711) (lf 1007711)))) (node (node (node (lf 79187223900077411688054791) (lf 3326251) (lf 936830091722522644) (lf 79187223900077411688054791)) (node (lf 57727649128487) (lf 6715398548333900709904) (lf 7305793462074738245692) (lf 57727649128487)) (node (lf 59928820162635) (lf 864791189114060854) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742763) (lf 1062957277017636932) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3473755) (lf 9003001981259928535060) (lf 44531361882121)) (node (lf 35737416622097) (lf 927833887449874456) (lf 8560235120479169036368) (lf 35737416622097)) (node (lf 133604958691475) (lf 1080983765390327898) (lf 133604958691475) (lf 133604958691475)) (node (lf 141303419314385) (lf 882786895388639240) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 31337759285257) (lf 107212852920344) (lf 8560118003799113007142) (lf 31337759285257)) (node (lf 105565532897448) (lf 819740902141902876) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120868889) (lf 1044912086343999500) (lf 8120868889) (lf 8120868889)) (node (lf 8389615707) (lf 891813885987192840) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319063) (lf 954870335869190202) (lf 1044956066809086000) (lf 1319063)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 990885382885965866) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 909804095509135372) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2885902347) (lf 3359035) (lf 1044916484390125588) (lf 2885902347)) (node (lf 12349415590) (lf 9664659472) (lf 9002947960054632546364) (lf 12349415590)) (node (lf 59928551661581) (lf 8855392024062220468288) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408036) (lf 990902981514461258) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1204243) (lf 3178861) (lf 107756703318052) (lf 1204243)) (node (lf 11289920815357025861650) (lf 622616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045651) (lf 105015977410568) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 108856349065224) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111123) (lf 131954482479128) (lf 8560181056392919564330) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9298122869240100470812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 891817739512496148) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 1098981670956531720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813393) (lf 116561319460940) (lf 7748524321546269409330) (lf 10805813393)) (node (lf 6912925767) (lf 8043708253324154880046) (lf 6912925767) (lf 6912925767)) (node (lf 7047258181) (lf 115455096930352) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 1062926485121531916) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 8117450174931155845132) (lf 1335431)) (node (lf 56628003282983) (lf 783705503086870544) (lf 9002857885863061717048) (lf 56628003282983)) (node (lf 581641) (lf 131953878499386) (lf 581641) (lf 581641)) (node (lf 6912794663) (lf 909832140437930040) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3211591) (lf 7453331363877431509012) (lf 86321394720907)) (node (lf 102816082649227) (lf 7896161305839299887120) (lf 8707800059272789360708) (lf 102816082649227)) (node (lf 1712209) (lf 1080983764853276748) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1044956066809110620) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190542357) (lf 3539321) (lf 1044938474622779428) (lf 46731190542357)) (node (lf 135802102669479) (lf 119852807847960) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 134148203995144) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 909820588183601160) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230805) (lf 927848737299611694) (lf 1098979471933243440) (lf 121506572230805)) (node (lf 1564735) (lf 8855256902879259574312) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 107764957872164) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527037) (lf 1062960569982205960) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 8707800028486463782924) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 92368640737296) (lf 9002920936257845018680) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 138552290541646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032745) (lf 891820491177246788) (lf 8121032745) (lf 8121032745))) (node (node (lf 11745239183) (lf 3457359) (lf 8560199058696801173524) (lf 11745239183)) (node (lf 61026049810471) (lf 864776894657298456) (lf 8560280150977884684358) (lf 61026049810471)) (node (lf 50033618231379) (lf 8855401042256591503444) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129454063665) (lf 936825693675814920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910023) (lf 107212047581200) (lf 1044956066809085988) (lf 1677910023)) (node (lf 35737953443865) (lf 95667980976156) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211594469526) (lf 891817738975625228) (lf 118211594469526) (lf 118211594469526)) (node (lf 16577781975) (lf 129749620228104) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 14362894422) (lf 1062958370958917680) (lf 8117414157133615939732)) (node (lf 141300197728441) (lf 8043708250025619996712) (lf 141300197728441) (lf 141300197728441)) (node (lf 14765654176) (lf 860288695038050342) (lf 14765654176) (lf 14765654176)) (node (lf 2105595) (lf 666609713080860684) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 747678905225494548) (lf 13355901063)) (node (lf 31339370061861) (lf 7895990169053459496976) (lf 8560172059089269456956) (lf 31339370061861)) (node (lf 42336231399437) (lf 100063611813942) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 909835982755938374) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907356971112272592904) (lf 3244381) (lf 91262686642212) (lf 82209907356971112272592904)) (node (lf 62126769446953) (lf 1080956277062172696) (lf 8707908152260916215888) (lf 62126769446953)) (node (lf 133605361344659) (lf 76972189384712) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837136) (lf 945837291111350280) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84626873552489231146975240) (lf 1597464) (lf 8560181054193896308774) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 963856087936237596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 1098955282677751820) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 990893079265738760) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269903) (lf 927848738507571264) (lf 1099005860212703280) (lf 1269903)) (node (lf 5704884293) (lf 131953073193006) (lf 5704884293) (lf 5704884293)) (node (lf 1925351) (lf 1098971775352168490) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1062926485121433612) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11476770955) (lf 3178813) (lf 7305712375291212873748) (lf 11476770955)) (node (lf 127555698237606) (lf 837748703581650960) (lf 7453376426261984362564) (lf 127555698237606)) (node (lf 100344827939109294114897932) (lf 963875881427320896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788193594314358860) (lf 1062960575552520266) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570207763) (lf 3342701) (lf 115454224236580) (lf 5570207763)) (node (lf 837769598262853778) (lf 14630469656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158293) (lf 108858027065352) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 127550328438792) (lf 16443662515) (lf 16443662515))) (node (node (lf 8043618171440365453450) (lf 10940022812) (lf 8560280135584721895466) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 7822203205952626606120) (lf 35738222026781) (lf 35738222026781)) (node (lf 990912328639266970) (lf 936830092729516052) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792889672658419772) (lf 945863679390810120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 13087211596) (lf 7674755359649806499890) (lf 1319057)) (node (lf 127008023109831) (lf 8855401021365870575662) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 127550328922160) (lf 7315693605) (lf 7315693605)) (node (lf 3457287) (lf 9002812825677532119052) (lf 3457287) (lf 3457287)))))))
set_option maxRecDepth 524288 in
private def p35280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c85744e587b61392a10c1ef06fe507e0b18196a83b13fc951541b8c0e1932416c891105950663b18374a82f189c3264b078d421a7c2f74acf960e505c5698337159d505e1a1833d17392c1e1a2833b06822c1aa0ac6270c9140de22e8477206d504e85b84f32551504686b92af09fa4b9a586c7c10f8e1e92272c70909c90ce619c8b0ca81f0f6c1ea852e93b327644c4540d8fc21a2c3d351d5a36a41ec27e91d489cb045c27249d993da0dfc4ec4c5d87b219ac2f7437787560dda5d0c65700e6174c14688f310af220c42b433986720cfc19a8ba086732ecc19c8c5c961b2c3457083331631502e08684e6a81318bc31587d285eb082417a540785b62fc2a02c3db021a1392a01c76306ed4df63f0937ca8030f6c272480391ce200a877c20b0c4e090242cd0ef10b14ffe05782c286f30eac1bc53fd87561d8c1bc53fb82e207029fcc1f7014e03c2167c3af059d4fde1d481f907814fd616593f38d5a1aa42f753f1840e01cc14743c98fd60f2206ec0dd27e2407c22e9046a7e303749f8845b20454fc623080dda06a40c4239901881af037479680d71fc9037606c80dd1d69418e83481591e593c6678c815920c54fbe9f793f1180e0d0c60753f1866a0cf461553ef96062bc419b8af4a7db1f5c3c0531b87a2196498d93e6a7d7118c22f92aca7d300f49f153e7840e01e414753e58e4e1bf429553e38bfa0f8244cc8e711314f8607f803f09fe4cec464d333024d2076473881c842f180c10188c9118a24044908841121e085c1a28718a7bf18343cf8724903f220c40f53dd8bbe17843b753db8bae17643b7530b8c624c2a9ecc4b5018212629ebc3a90fd608041e253d58fd608041e342c18d2a0e9c16d80af05814f4e493892912090e661cc93d18fca0f1a9e7c7d9076d4f360fe83c6a79717ec01a9350a79317ec3bc867ca78f17fc32b820700e64d5414693c5909a20ea9e1c6ed0a1603f409382f501ea20629e0c1ff27414ee63f593b8a77f05642858126a77b01e41464861852a0a5c22840f592422182077c0f503b203ba9ddc15920d9296616a82df14b14ee610085c4a76f4edc30185ff25694ede89485fb2255438e130825521c54ed687b824f22954ece9d9929f0c024b8a9d9c5fb0bfa4a829d8c11709d10c4e1d28312a75f0c5c98553ad810211329d5c93310b1417e828824f20bd4ea64948826a74f43bc45d53a58ebe1d742f753a383fa4e8605f80f2a29b43f48a6824f1e6d090e1058242a73f0204227530b84164c2a9c8d1cf08ba470a964d2c9253e4e4494652c9a592117c22e903ea5934b2423b902ea73b199c227844b004a1d942f7539b9efa3ea422e8f96a7330ea41e453978ac6159c23293958396038a9c9c1650ad14e46232845d20354e3e34a82d50d8d4c860659320a71b0204228538b9efa3ea423b8ebea713199c2f75387a70e4a7c23a903ea70f11cc23c901aa70b40ec96d847725354e0e022932700594e063ad816b06bd4dfe1d5876b26fb1a7c3e9537b8b5617021f4c04907d14de610083c8a6ef1c2408b8302a6eb02fc0fe80ec838b1be439441c3838607540e253738a2603f409453718bf2085a9b7c83d1003248c400536d8d4a1b7a9b5c04502614d9e0859366a6d306042d85367808a06cc09853658fc21e929b1c8f9107d4d861348214a6bf1ddc23c867ca6bb00c423880d7012d4d6e1318214a6b3176c2ea8408a6af1ddc288871aa6ab080c01d8218a6a7195433c5351840608629a7c6570cf14d3644a88f9922e23e29a5c7790e354d263a1814f0655229e453892111254d1e35984baa68b229c490883aa6871804020851307c14d0636886cb0fa54cfe383876d06094cf627f80ff02514cee3018218a6731d0c0a78540a66f0f4c37580ff09914cd609493339082206e480881aa663229c4908804a65f011c1f4532d8d461b7a995c6a5059d04ee3b08580826b04ec00a8134a6530f64994467f8c4e09d418e805d048919ee33f85c90cf51b8e99381308dbb1b743e186e2a65319ac045844ea64f042408381e8a64b2184490890ea6470f5430783e8a6431abc24c531f87aa122c1f485d7089d0b361d782cc8f5f1abc24e47ad8f5a1efc3d748a391ce228a98ec7bd0d8e24c4877c9331205227649088a68fdf1fbc44e48b5921222d21f5c3d507d523d632b865521dd2136490884c913f11848d747f38fe623223f8c7f111e9219e3f9886690c71fc444f48499092248c431531b88821fdc42a53199246212298bc6090c1644aa1f5c61107d54c561ea860b07d10fae29383ea85930ebc16448af87aa0fa23fbc7f7115d4c4e4248923109d211e490884690a3245c42848139212204a988c149029a00b2987c14b028e00b21e3c3a9078d4c3636f86070dc14c2e0308244a61321dc499892487730e841dc472d82160c0a393c72d0bb21c9a983c4731f494c16982922908be48e2982c46308ea488a981c16f02e61142980d301247a11dc911530188ca117c91652ff862e0d4a10ac20304294bf610585e105f6091a97dc7c50f7e05c41bb495392a627a44a582db1335254e97d89a505ae254a8d1d2fd0d7a1adc8d152fda34a1afc93d52fb85b20b8c4a152f980b201740f44a6385b20b8c53152f7808e0fb297ac04502713efe97a92f7006200d47df52f7a5ea3b2401d8eaea5eb00cc01c803f1d61) (ReplayFast.packedGroup 6 0x515e16e9456a8bb161ca2cc1ff0b8144065819101173201b44108efd28b22c0a880c1ff1732208467385c309723144880945b85be515a673c5a919cd516653b8b5103d60df42d08c35189a024c0b281992752221ca2a9457872e30aaa2ac33f05ba0ed27e9c1ff0b8920867e985871042514e0fd85c0a8a30f7c21c91a89fa72e64581882118aa0df4a288c2b06b21f6419f81f312622234443888312023f4aa28c395104150b624f942ca89f0b343578c3ca897127c25c84b518a230f431e86930d8d510e40b88daa76b4ed407248219042510ca25544d9176203aa25cb99160630ac1ce833f21ea512616f82dd05a2314453b8be1017e0a4ca23c6a50599511635782cca8870f24410c82106b150de16f82dd18a212e453b542da876039aa09c6250c994756a1191d4a7ff182c1f24821877a0cc44108354a7eb03949da86c6a7a7204c414482190422e64581806d1dd920865a88c55286e31541be8b0316a217142e0882119cf1554622482197322c0c03681eb0b3e313461a85b302ca1d5c41093d314ee0b840498ec919ce31440cc81550966209461e80b10ff54f4e24f84b9096a314461e87d70c7a19cc34986c127a61e0a9f5c25d22054fa6480878287930ea41e4511d8b0e17027e9cc5506fa44640dc85a3036e16ac7e98c4d20a61c9c6228c350eae44743c184ff08ca158a9f1c857106d4f860b98c4ca79f1fd441a53c38c0e19229dfc1d311dd4ef607186c5276b205c48646d98d461b629cec75712394e5e35282caa727045c3848304a70f004400e8138a70b1e042fd8782a6fb16cc9cb4ba1840e2e829bcc3af27e94dce10493c2a6e3508ca0950e3a1c64ed29afc033277d4d5e2fd9356a6b7180c9a5533b8bf64d7a98dd38727092b3e1d5942c94b311949f5493b88ee4fa249cc75f26f924de03c931a926b0e9c9ff4339959e0ce2499c2e114b124c61d093ce9253080c9f04927879a4f8a491c659277924863f486de90c30f64430491d8b664e4a48cc7e726f1245e01f933a9213180c9a848e984064dc2473c3d9273923660209372912317e49ad42f184120bc2108c20304210eee1d083ba8517081c145428f840e0a3a148c20705210a36103828c888b0f442224315874a0c52117c205045d08ae102822a845b08141164229840a08a2161c3a7058511061e884408427080c1094289840e0a2217bc20905ed0bce10482f2876f0e841db43b587420ed21f0c3cd07c1131e1e984c687fb0f3c1fe44c387a6130a265c3d3099513161e984c48acb16cc2b245698b6615a2243c5b7090d158e2d98562905f2244417488f9122223a43ec89110f921ce448887290b7224442d48179122205a0e9c8e903a520ae474882a916f23a445b48c191d22302441c8e911b120564748814801f220c007484591062112406c883101921ae441886a8feb239c3fa48e391ce238a468c8e711a1202e473880a9197239c46547f992121fe2483c909120d22fe48488be8ffb24743fe49019252249a46ac92911a922ce49488b290f324a443c48ed926623b23fdc9330ff5234e49988d2917724cc45d4877926621da436c93310d91ce648087389223240448848e192022382467c901119d2206480888090eb240443a48df922e237a455c9171155217e48b885e9013245c404485d9246217241cc92110711fb649087ec918b248446247bd926e1ef2479c93b0f7923c649a87bc91df24e43de48ed92621ef239cc9190e71174e47785d291d723b42e9483991d6174a41bc8f30ba520d647885d283a720dc0e94833906a074a417c83903a51ffe41981d28ff720bc0e940578ff6015a3fec7fd00ad1fe63ff8056801f1fe400747f58fea003a3f6c7ed001d086610185fb04315106024852307d90d7e1d1835e86c30e8c1b045678b66159a242c5b7090912262db8488887f0f4421f444387a2110a21ec3d1087913261e984c8a8330eaca0c43c984020f2297bc3d525ed31761068c5ca8070eaca01540b87b6502a9d7c631275d4f9e32c93e6a75b0f649d653b18e124ec29c6c3d927194d0e1e69342a87f17fc9aa537b83f64dea99fc20f267d4e061d19380a73f0f649cf43e987aa0fa2997c3d5265d4cae1d7932a85970ebc16543e787aa0f9a1f6c3d507d90f961ea83e488a70f64229444d87b21132225c3d908951cb6107872c86530eb4194432d875a0cb2197c3ad065d13861ed84e086f70eac1bd437587560dd21b9c3ab06e5091610582448483082c12042478416091a17fc20f05fd0c0e107830289d30f6c27444e387b6138a11fc20b047d102e1eb840a864f0eb4193432b875a0caa183c20f060d0c061078300860b083c18242a1841a0a82206c3d7081910261eb8408880b0f5c202440787ae101a227c3d9089d11461ec845089cf0f6c27343c387520f0a1e2c3a907890f061d483c0a6070f64981439983f20e629bbc20f26ed4d261d69348a87b011c98a467f841619fa1f5c04907d550ee0498c34a8731a94370482781e601641214823923a208a410c1eb0236161c28c81972672209c6258929028620840af54378b2e30d2a1ac10d027120c641881d2a8671784392486f923a21baa18c05903d14c9699282f4a85f1a9436d542d85260dcaa15c171037550a640e89128d0f1a0434385ee82f705ec09d5427818e030c01654258b521702a11c4f10a16)) (q (ReplayFast.packedGroup 6 0x4bca51815ea9570b8c1ca8c2aa9530e540a944378ec610daa53c04707cd52362e0930d82c6161c2d08199189a2094469819299cf12b461a4437890e10dc21c8c4d0b424c32482c2010b811b26422889a82a71b240338ce70fc21a2c0a98a7703fe12e42e186dd0dbe508461a85a90b42191434f86a307da24146228c4d089630f4946c3df08724a320a9c6c919ce1a2c3f08153120a30d20a9c6c919ce1a2c3f08b51072e30ac0f783931842019c1be89c9138a054c16b8be1075e1a949b6942f0c8a190c61a93a50fa652342c385930b1a1e946228c4d0df217bc14b82cd0596077c118813b099a1d12a46cc350126058c0cc882910265234581549b8b4217020c9c75b087215a20a9cce70d921f84345949b16a20e4c6108163072e30ac0f783a106fa30d4049949501c61ecc407881110261fec9d4888b03260ed40a98b02a93702c40578c3d17c212cc9b6511d852e19b2673d49b0d921f8c0ff911d0b86339c5815421814a03ba88ed49b0d921f8c0ff911d293612d461e8c3516a21b243f181ff072e30ac1c98c21160650842e054a586624fbc1188276a9470cc49f7823105920b3c14a87cd261e0cb2a10c1630b5216846228c4d023e10e43ad9421272a15a2a4fc0b90911526e6288b510d920e4c6108163072e30ac0f7837d14ee0b8ca33888d10561f8ca4d949ea943127c2de549f96a250b42de549b8b0e50ec0cc542d85c6519c446881503de50b40348b02a91f1db42c2548b8d1217ba9e9c0a5014200b2364d3d30fce2d4462a8c350b2e1b24033837d13922714a458c2b073a1f640f7948f14ee024ca4d949d17c21a949b6829305961b84154823104ea4fbc802549d85ae02bca4a549b96a230d44e289c900ce523c53b80930b2e522c61581ef0fb20df42598c3d0162525416b8be10d4a525e14982cb0462525aa4cc0450155525e6158b0327de52344108930a92b0ee441080e2a91f1f9c0ff84b9291e524e15480eea91f1b7c36e87c90d3e1a8432285ef01de029405082a3291e00b4a48c0bd01e5523e0ba82fd06f5522e1be838d18422c0c0b181eb291629dc04981991052204c9dc948d896630f403480b101bd522e25c93b8a7a730d43648c5516a20df462887d70ce64f4c3e187eb18560e74a448be1052652041668a7701960b8c61e8693290d522634a82d9290d520605f93e985260b329e9cc51186a315433986c916a24f4c9dc8c2b1fa629dc04982e31fde0aa48e753d3986a315433987d716a2165c364837d27a630ac1ce948114ee0b8ca339487110e1ed49f45481986a19cc3eb806706fa07fc25a8c3d0d265124626948705b252045f05487a8ce4404362548182fa1db41d580bf05260b340f482c906f61f34356805d04624ddc08784090a7a0542a24c6730fae165c0b2875708721e0ca378568a7a719cc3eb859700ce0df41009399071a0d346108b03181e0e8c0b1875903d605043c1892d10560664046809314ee12d461e85b703a602b4076539591a62092986c17d0b0520c69d4883098971e0c497c82d125d1b2661a86c9095a29da364cc35095631443f3890503fe0aa424f80f101821b22482c49f0dbe1a8c364c4a118791b0e0cc93d301c50cce0b5856881cb4e540cc40678d862e641be87e700ce4c343648905185603941998a7700d6521a199cc2b17325214072c7e7097212cca1b8c3514ee30f403581f5016203944078813275622ec44583b507720ccc12687b1181e24d42438489075a2f8421c83f10d4a313462587610e861f4a482c3970d931b0c3f38c55120a51f462a948118561f64482930d0d862e641be8b51073a07bca2483b9111a2054364548796060d6419f8f5a8d9330ac0f78b99186a521453b80930d9152163f38fd2a907189c121548198aa24149dc54618c1e0f92482d30d0d862e641be84b9096629dc61e806b0162241461587d9286e07d4a30490597324c343618c35097229dc2598c3d01622414035837d0b2e07b404980df1022204c9d4888b0332058c610838d18561f64a1b83b8a8ff07ec2d685c2a61b4c3461a547d83f61712986c49f0d861f9c25684a114ee30f435180c10dc24c34a09849aa8f705cc2c154798d26121aa3bc631081551c63ab8568920b0e545a846c3973231444828c350fc61fac61582df18aa19cc1be94710c7a1b0ca3ac90d111e518ca39c1f3160551c662884ab186951be441892ca8db17fca1f946ba6c619f2a34c6931879516e08f8196a71f1f342a14905920a4e3ca2e8b50a71f2e64628945b0c7a30d4255837d072e30ac3ef9467110a222c43b8907271e1b1c5f087b50d221a4c61e8393019630840b1946586c20a0c16646c980d6039a361c6c90f621b0a482cc3517323144255863d18aa519433987d70d922414480890d111e51a45a881fb0fae0df41c88c210eb244743c1546998a2315433987d706fa165c3c187591842519c1c68c2aa8cf07bca3154658ce61f5c1be82e105be0b5453b8c2b17c202fc1ca838d16a230842cb81630eb21e0c492892b10ee241c1b086c105061a4416654638fbe0ee2a30c3b901ca208640a888c80cf20841cd8066a8bf02fc166545d8b5a514aa2bc0bf288d51562348fe8a203223c486406796a220845cc837d16064404a2e8a7728ae019c2c381eb28be08046159455111a2054a1685bca8bf509462285931869) (q (ReplayFast.packedGroup 6 0xc3445c808d16a230ac62882d917c202fc3ef81ff06fe10dc4078c550fc65232407c37f0eb2165c3c1892f126910de62880670cde1ae43398c550fc64c3421b87ab0f5a49e43e48609059e08d4323430d98560b644118be08383270c6159473012207045f080bf138630ac61a81ff18a2019c1868b51014e2e84a6345918fc65172186c1c117c231444e18c2b0fbe024461a84b5187a019c1868b990c7a512c486888f28c651341bf8c551842520414986ad27fa193c0be8179189a113421c91c6861b07045f08c51138630ac3ef8091096a30f43498c3500ce0c342c886c5290e242c1bf83851056308462a8935052616349fe817d1899164661587df186a19bc3398c550fc610dc49a93a9110e52941dd443780ce161c2c6928c861b30ac3ef8067294a0eec445890710661b120e0cc51138630ac3ef8091186a12d461e81ff00ce02e4407843716a2029c18693fb184216440e08c54901f02e4349888d11162304483880e886f024425a8c3d017231444e18c2b0fbe1a4c61a9467077651341bf8c55184210dc46188bb10b6240c43e49c380ce4f5249ac0bf00ce27244e2808d295222e6610948105261f241648379046605d49e948b78506205e0b1881682df05b40b7802c90fb1b1c31a83310586086c12d827f173120ce33782b2902f0e0c45b480f89121074363467583fa4f42338c817117116460fd91a488fb204c41943f391aa22f2186c6950b4616b46268c55297e19cc45d89030d89054e31e806b27e902461868a7700ce27244e2809103f64f5461582dd05c60b5c5cc8c5117c2203c3f384b30d4a30f405885c1186a31545f0806727aa30ac4e385870b4616ac6268c450e4e0f7c0a98c2102e22b3c14994c5059602a40da823107ce4ddc9b8415388721d5c3ec838102d6064c46b88db11a622d445f887d124a11f423d848527020d849c2878107e6054a1d0c7e30ec61eaa048c30d03f616443f384b3012202a41d085c08c3b1f641c0949487eb05c45678ba1037e042ca1343a1987a30d42d185ab189a4eb462283e728a102462c884b3187a30d43f3830d03f629dc04885c0861f3fcc7f4845b1fd9024603393d5185652c44e389c30b0e168c2d585ad189a311462a87d9061e2f84a628c21070202441dc430f8fb21a7405885b70742271c4e185870b4616ac6268c450eae52fc21c83df117a230c45f88b311aa205c42d888f0f7a11ec9be893507760c3c30e86ef0ce219d425f83f48b230c3453b81fb00ce4f546158c5129624eaca648fe70b2146963f185c09fcf1f7ca5880671fce30d433993e1174230841c09495234a02c4153944ea7c302b4065946927793f9e0338fe7298a4f82a64ca7729624eac628806727aa30ac18681fb011a30d4a6294c7984216440e0c7df00ce19cc3ac838102d2161c2c581c0a98b0a4c15554c388be46caa60c73b0fa552fe21c94bd8d3a121aa5dc76706ee52e638187d2a96f1fa41e354b58fe220f2a59d30309392e860b88ba0a963019c0fa94afa7aa30aa9d5cc5100ce2f849ea8c2b0fbe0c340fd8a772756303c61a86730b214eae1868be103f602349d585918b223152a56d4ad08ea118c8d454ada35e117c8e254ab8cd20a829d5cc5100ce4f5461587df0d2a29dc61a867305831b1448193ab05820a0c15554978ed60de29f0c381184107069f081c0a85b1d842d087aa981f02bc34a93bc861b30d45a88a7700ce27244e293d5185650b462884b3187a1ec416e82d717322f844078c550b2e0c32407c6a5075e1f9c345942f0c8a190c9d287ab281a1f4c2d481c4861b29dc5a88c35285a314403393d5185612cc61e87b105ae2f8435282dd173202c42db809303da0e14186949718410c361c283a102c61d64a548825275221dc3fd888706be0d84498830d0506303c11882ca8f6329dc058806727aa30ac5a88c35012607b4071880f1022204c45d93a91116513462a94ab18420dfca5483b90f62121c3458461234952ae0f6806727aa30ac058809301c6204c445944d18aa203c45d84370d221a745f0829327d2077c9fe54a982c60dfc0cc544d870a1f641dc542da85a024ca518be100ce4f5461582e303da0dfc1c28c2118aa0a4c9fe81df27d21a443578c3d016210dca2680e2a85b019c9ea942d1855528e03393d518560b8c3ef81ed015e1a54a3a93bd101e19bc9d582c105060ab2a3ac0af05ae038a9fcc2930f7e1f0c1bc81df27d14a363d5876118992e861498b03a7d21f241bc48b78eb20d8239cc7e70b851a5e61e8c350b4616ac626844d188a0f9c94644c18c220fb21fac7390ba505a61dc81678f06057e480888682a71bb45d0409187be10e43ab80b1111a221c44188c1116e24042b48563090e121423e938502d2059c26086970c360fd404893ce80cf019c3f38b0302a615549bd8c4480cf314461a84ab02a607ec628806714ee057ca548c2b05b22f840538823817e03b20afc15303f6057c2c8c7e30b5a17020afcc51295230ac3ef8c3506fa3154339815f28ea1b120afcc5100ce29dc0a98693187a12d406093f880cf31440a994ab02a60e6c581806902a652a461581f506fa3144a318889111a205461a8c550ce6222c48387d70d8a1a4c61e888712021ed43c185870b2231142c58c4d02e61a545f083af019607ec0f48b03027a208c03389c9138a039c04681bd0236) (ReplayFast.packedGroup 6 0xc1c69f8cf11cd233f46bb8da31c1a4d1e2fc80fd042a210c40e8159024d33c66788d870842338a686c481019e4d1a678c3ab075a0c1c275841f19d2344c67885f901fa08444218841103a2444094818d1a1a148468e954d8dda54baaa5c83b10861fb440e808f025134fe6aa8d3f08423372aa4c8cb1085551e1d683af2a8b18c40308246aa0700fc0ab9502aa87006c12355418cbe4e32a9fc60b07d154f600d80aaaa7720ec421883f113a202c47c8441012e12a433c553980ea54de421880b013554d62459328aa6715ac9c6553180ea026aa97c74b0a161c6297bc61125ed1c5642089110e294bde29092f6aa5b0eac1d6952b822e1c2418355298cbe1a3aa93c60b25ed549647c8676aa47202404b552198520b5c5ef551f8dfe0c02a8ec37f1845546e039809aaa33008c09b55178ee21caaa8ac65727e12026404883eaa2753cc10a55118c121ca2a87c1b525e9543637e950b8f3a1caaa84cb4516860e045a955078f460e72a82c63b1385540e093933311d154061d483ad06a553fe01f812726660852a7ec625081553ee37b8105098d53e61d683a927dd53de08681369b7f0eb41d4835327de36faa7ad35129e71c64a78c911108153be3b88181073953b637e940aa9d70eb41d4834ea70b1a549c247b189661ec2a74c3a30eb223b2a73c86d110952563ef81f505c65252364c6c904295396106820b059552e638394b8a9c71d643c14b51805a509c5a854e1807e0842a6fc09303da0662a6ec611265d536e3f381ff0972170aa6cc2cd059e0a5c11a85eea9af1a5425882db0d8d53560ff84b90f61534e330868ea97b02e4a5e54d18f821f3436d536fa6de0852a67c17d0eda1602a66c0bb017a00b2a65c1630eb20d7aa64c39327f930ae1008c2aa98f1d0419754bb89761712a58c395078d52be0f594a98b2e2e82a52c845106d528e8ee8fb904c2450aa46c26522052e861c18ba0a90f521ca46911b04c2466aa46c26f04d243d2a43cf2d1ec2098c778533f87064cfaa42d3110a8551fe4838828a70701fc1069382a8eb1cd419e8752a8e70cf40a094698e6a0c52a33d46724a61d3c97954678e961d4492a4bd18c762f42a2ec14f0a89514606e8a59252211dc967544f822a04440f4544b899a14f2a22c2750c9950ee0fd85ab0b7d50de1d6834d123105a63ec87570b1605a29fdc6af0196126a199c75b066522e60f687d7012622e2327c64f0baa1942072c1ed102a20ac07248618d5e272406582cf10c208cc11a840b09394fe6063823b059d11f623e80e2a7eb13342a0516da2da05dc17f53e18c1a1c92625c6af18954f4615289c909754f060f1832ea2db4ddc8b68300a77b1fac2e053ab872a4f529c8c7570f054e1616d86c4a6fb2f840cb533f8ce62e82986c38d27a94a36182933f0e1216028e8c7c70e7a1d0ca028580a2db1c1c2c0507387224fea7f3c10b05fd339e0a7854298ab0c4c43988f298a30b3c119823b06a93136a1382ce8aff0f6c1ec857e9897032c1674c45803a04c261ec82f118530d60bb81e898571fac2e14c218f7e1f0c2c181df093124be497819897c320ac43d4ba182c61d646258198973324bc3c04b51852a0b32581c88310f52b3e11882cb05921f340f1832c94ef133499c487d871a21f24e4c0cb288920ce153936c80cf270c62887e700ce127c4198fd314ed1ce60fd8738938f0eaca5d49c583be03ca4e1cc350956019a49ac4bd0a5d243634586de9067339c03342c1821604da033c0670582029c4194091a72246aa033c2c100ce0244481c1ff0fc61712459c5d70bce1ca2033cb5118aa0b040488067290a3142419c09101dd1a5e14c883280cf270c61580670582024416c93c117c1019e048806723420e14a574195823e06521dcc3b9087706641fac82b11190b064e18c2b14ee024421d82c105c60b5c6288be107ea02a405181fb0fce170c9b685a30d064e34990869687eb02441718c5105ae2f8442d8c5500ce5314610838105661a2461a81fb0fce170c2d58c4507ca0f7c92d42c19856024403389c9138a468416080a9186a07ec4438c55070230844598be107ea2e842d180cb189a30f49d68439238522ce048888718aa1f640fd808d00ce4684a589475102222cc45c8c510fce170c2c381b50b5641cc622872723a21de4289847e917319cc60742c19856024416088878fc651fa160c1fb0122019c8d08c550fb20e0461094c527f62f842d5872723a21de416087b18fce1712160c06718a21a54160443b938630ac53b809116a210ec17182d718a22f8435287b10fce4db415382cd03b217123d8c09110b61ec462a485b8fc21a2c9b647b180ce0e1461a8093202110ee5a889c3185629dca58809100ce46841c2837f18aa308442d808d0f622f84149916d27fa077c0be8179059a313434886a50d521abc6288453187a1f7c8e180b108764f9c21c80e3277a213440a88f7121619f42f986c68f6329dc5a889c31856019c04891a1070a315442d808d0fc6528c628868b0dbe1a8c3d88c3c90fb4fe414983c703aa0764581485b81222d44a1d8fee83831d6c48e4091812212e40e0483385f200b2186c7e9279907064e18c2b18a202440e082d917c2203c5a881ef0619203e05f843783fe029c076430d8122270c6158c5103820b645f080bf286e2e6461a84b5187a07fc03389c9138a)))) (q (q (ReplayFast.packedGroup 6 0x34cc6908d3501fa093410a95b11085088e30280431b7e4d42110cd8308e6362a10ec0772aea342469d8e0919e235cc10e830b2a02386a10eccf12b5e03f401f88491cb60874713821101fa13ac41d884301ea207417a81290dee063c72485171c99087601f80fd19e2088c142407780ee087411048498c061bb410a82f505df03d441d4285850a20ec10a85cb0b8e0bd4424822a850b211c07a8d9084470a8cacc42219a760ebc1108bdb0546372cacb8cf0844335cc28585051cb61bc4726421d80ee55d468482851a4214246848d33044234ac07e860500860f3467883ab075a0ebc6048c1917b60bbc10e8215107621141114cdb88ba3562110c0fd0a1233c41d583ad075e302460c822117b50a161428501050a14246c186f10a0e363a1dcc1ef07710a161518cdb1ace0a8c6e380fd0c0a010c15493511bb6210c420881d1132244409383e108e6375414286f11bb90a16376828499b7336c6f08cf1075e0adc5ed4dbf8dda03f44218841103a244409382858ab21c62110c2850c0a010c1e68205043a0884aaa4cdb8c0a010c1e68cda870f04141c34dad8c0a010c9a84cdba6a20a1c41d483787c2226c37ac84526a11bc61d583a903720e7e3d0839c870f1bdc2644077aaea342403b8e271a6e010c30282bf108622641c38e39073e249c22e95a51c590e7e2848d70870f010c3028e071ae20afc41d83cd2b2a372414384fd0a1e144c7188e331fce38ea143ccf1040a0eac1d683af181230645ed82ef050d0afe67882150496379a03bd5751a12076c0f080771a7634cc69081bb008618149a8883b108a0afa188c45d0caa19f2111ccf1040a0eac1d78222857f03f41e68b41057e0c441ae82f11a550c461e68cf1040a0eac1d78bd504421fb40388dbe85e333c410283ab075e0ea4177837f17ae088e1118221106e1fb4329807105410afe2848b4a80ef55d46848dad1ae634247048cf107560ebc03b8dcb06ba565c5ea407781fa00fcaaf95952b3a390c72b86530bae179c1e885ff26a220ec42280f5057e1dc403b42bf99e208141d7872b1cb61bb43bc883705ea088c5f14077807e336c2ff93511076210441f884d01ea220447c80771b96567432985df1bd219dc35c86b30c8e394a03bc0fd19e20e7c1ae865705160a3c17b838707120bc433b82bf057a01dc37886f50fbe062418893bea6870adc6b44dbb8c0a010caaf95951af6362c9a8845d108622641f04dad9b5a0eac0ed81e107523064613837f07022d2c62385ad037d36b66d685091ad936b66d685091b753f9e306950c9b7718140218d672abe5654ace8d7b1b16194c2eb85e708ba4d4441f88f9279219f4a8b8d8e9b5b0d741d583df1829247e447891e90ff03d443f4d9f88e6249a5a0c3ab075a0ea46028c0706fe2d0230ec1f50c39364611585cf05e9342668495691b2234926cdc2532b413646a968dad1b3e0eac1d683af07520bfc7f3830101ee008c6b085e10dca179c2ec86ff054236ec6c88d9b2b660e740dc82a9268636c43bb8db8ab6736ec6d68d9f1ac21dc49a1c2a91b72195c9a183cd19e2081447e88350cee186435986471b694d0e27e88cb113213249a1855d08ba4e346d34d9b8756179c1d782a11b2236b46cf8d6109fa33c46cd95b3056e3652ad9c3ab075e0ea45ed8bd517ae14c41c0837f17c616bc59f55b1903a5632ad6c847045955a668495690c02367aab4cd0907560eb4a8f8dba9a130bb468486050c0655a2ad2d55f05594d3600a8023015538361f0934d0cf13426a7c95a52b4656c4021952d2b663834ad6842b1a113836706842b1a3956b6ad68214ab6710ac67155838c0e560aad8ccf1049609241d683a9069e378aad2d5a32a5a33c47248d73007e5694ad682152b5f092c6f455ad8dd613fc07f95ab9076210c42088c5103a244426381270aa21c629a5c4ff0dd64d2aad4c7192b4f154426355a585da55a2ad1c3ab075a3f9a143c223050e20e2ad0c2b707660b92acfc215049609346f1559d87560ebcab3559b8bce0c02acccdcb2b2f0adc6f4559587560ebc3309566ab27195c99d55918abe110aac7c21326c74d8c33c558d82b6049aac5cd2b2abe3512aa3c8fd1016558a730c2db05c62b9a71fc6fd280136fe1d583af2b1133e620a84271cc133c66df8cf12b16551c71f841f19f12006400883d0421562eaa3842b082233f2ac4c2b30556198415055878da656163d19528ab071b4c323408f811e1fb2ac0d5810bf217dc6cf55819ca618146da557f8bbe1a3aabec1b7026555ee2f3868eaaf30b8c16d8beaaaef197c9cf550b8c1a542aabac3ad075236669f78d98aae71d34033438b87660e2aab8c3ad07524fbc1a98e1aaadf179c3924d9986a63662ab6c011003a04daab5c30105fe178400e8246aad30eac1d68e5b2a3e3822ab3c07f054155960dc82acaac701cc04b55618bbe091aaafc3ab075e39a6335808b054133c66df8cf10c16551caaf841f086a39a2aafccfd083a344aaaec6590881556e17182db17d12c86590954daa9a317aaacc01507d9555e1a98e04aaab1fb4aa9c83b042955465408a5b05b22a3aaa7c5df089d553619a833d18dd33c66df83e519e222ba706c3ab075a547a6d1c0ff0dd6131a6bbc5f52a9934fe2db80b903a533c6275954707560eb41d78011002a00bc0248047047e091c12485e10c4e) (ReplayFast.packedGroup 6 0x157c2b086b30fae1a4c9f68fbb0492192c492861511da1bbc41a4e2d80ea1954a9d4e278c4a102270cce190251388632c884d0fda20e411289229c374cd4a1f4e198992231440c4e17880e3bda709c4810906102477b4e0988163b62703c74b1dc538162c483e49bd3062c99e4ddd8ec215f26ddc9291b76245a6edd56301b23d026e5c5f926a137262f082449b8f062c99a93509b7f197c2274dbb9076210446289112b5136462ef82429b0719ac2284d71a96a08522c4c047009200bc00986110c1e0f8c305806509e616226b6c26f220d34362e88444980b195423289f31386343433c49c380ea119404b45898b12270a40dc26120ed16262c484f11dcd16262eb85f11036162427890c3089e108485e848b0866432a2c4c58909e243722c4c58909e241722c4c4650caa01d413482151076210c41f889d101623e44f9844326ba025c04d86790cfa12042ae8589019e06043598771097616c4862481b89e23f42032c02f002a004c6028065086a206a69bc363060927ce03a86551a6d206e2ec85d70be23b947648ee71d5e1baca1f883b1086210442688c51016244438d935b0ee21ddc76a8ee107f23b441c3855d08a216c476d818100ea119404d43f9860a0d6c1b195151d9901962eb85f10baa00bc009801101fe01943758d6d10363c0475883f9118a243c6b843f987a6131c26485350aba102c2288ef71df2185c03a865508ca27cc1fc93ce90371bac07f83d30406360c7628b41098e132429a855d0816114475d8ebd0c2e19542af85d31d82244440d871b267a1dc49b44b4184062d026c1c2031682360a6c7c845122d360e6c186eb01fe131c29a840b0a6e3e4a6c1c6eb287e2104488952e9adb17c43758d6d122654ba6b6c0ff1ad935ce9a5818b1226207499e4d718dd654ba6b6c81d26bd359e18b8244850b1d8c3d340658bb217c4017801500ca3f847638269050a4d1c7ff428581fe3f841349503050a40326a6c4b508110a16134830306120c5c7f1861900a208bc142821480cb03fc2f8802f07a635348a38fbd04d2451c1018fbd00ca08526a6c5d7005e004c21a80ff1e0650fc421881d1a9a04a26aec40b1f293536617846508e2024c7d08fab14de12d42274d3788ca1102608c31706050196421881d024e30bc032954a980b17642ea802f002a004460290d921b641647718fcd182214d4205853721713046608840b19ef107c85c4c118dd612f499c943f10762314263810506064212602cc11081614d469b8c051f7233dc9794d37a0963b0c67bc15919ed301607f8d3702b2301269bc0ff19ee4514695c8c9287d33de07f86eb098e33ce466881f024d3046608912d258a3e4460dc1591251304607f8537083e30167dd8eff0dd6080c2638b41aa92245a4e1c4f309e2436a46cc74328b9219e2eb85d509161024429c01b089d1bc601d80351d710e7e14c817906e50bc608282f705de4d4215fc03f06ba03f41478853109a219c41d82f70b964d4208ec11d1a650a1e3028043042908761258214823b047469b821d03b61f142e04285a63220f210ec3ab075206dc1cf411d8c0a010c9a8883b108620fc42680f5113223e408e821d050a562c28084ef1aa2353437e950b1ab2117432a86790aa6270a142c35d27ce351428084ef1aa2353437e82238ad6502a10ec0430c0a4d4441d80f51086226408e83cd050e0872110c30b1a690876021860507c234acac5845d08b611546ac8d511a9218343ce86610d1e1b4c2148d54823b13ac28f852507c235346a886f7020a116c17b835d2b1501deaba8d0900ee0874110811d044610ac67b4223850a33c41d683a904460c2c1a98cf2850b18140218d6d1c0e4d44421881d09d607941d587cf07520a140c78e150a2e384c2a080ff057e306c2a78126857f0e0c1bf82f0850b0eb41d48d912aad088e1d581db03c20eb41d482be823b181402184eb0756076c0f083ad07520a141118e0726a2210c40e811d057f2d046028c07037e16bc1c08c10823b04747038d6d07520afc0c7838306fe3854178c5a918590afe6b684eb03b607841d4812b057e1bc45a242bf875a0ea415f411d9ada13ac1d581db03c20ea460982f1023a2d0c378c5ab037d04766b683ab023a2bca178c3ad0752049c15fc3352aad088e3028043079a13ac1d583a90446363c71d80fd26a220ec4218845103a04a40c78ea5057e304c1c285a918450afe0c08b4106ba0bc46ee422399e20eac1d782231ae236ec6b3835d26862f52111c6ed0c0a010c67883ad075203f411182bf107603d417a830b06a63862111c0fd0dda1814021822326a10a1630280431a66348469b8d5d01fa4d4437682239076210c42080f5103a244417b88d907061c6a110c21d00ee13acaba8d092a020a141108d331a42088c6ae4221850a181402184eb07560ea46c18843103a22641f082a9044206e42d4839c84431f2c1d587c5075208843d2839d030204a407e8e1508e6385a142c60500860a14302804309d6360c421889907c235cc37882a9044135ce0218d831086207441d884d1ae638141518dc709d633c41548e171bc2195c15b828d001656326c8c4eb02b604aa6c1c6050086567c6784d7381fa010c2758cf11076210c07a881d024e33cc1858d7305e933ce2158cf29ae71bdc3e281db1ae6145c2e04d7382b63882142c4eb19e2)) (q (ReplayFast.packedGroup 6 0x3b64a7e8ee280af04fc017805710762422080c6271acd015e006813f00ae381205ac74b0c81015e02480ff020a3b4467181010012180c10186eb09d61624017801707aa0f4c9a8884112221c6c38c8771016a1de4772868f0e963b8c36586d1297217bc30a8057107102d627586eb0c0600bc02480ff26a221044888719016a1d3c76940b5802a012407f81051da2213476a88470012002c08183f9016a3b92081c0491daa13ac3758603005e4d4442089110e361dc438c8ce30b12011c00a80130bc21c0c38381031dca1a3c9a08e06820719bc3a58ee30c9a092413a8ecb055e0d8c15082ff056a0c2411440578c0613ac42089110e361c643a787d50eaa18544238ce119ca1d2c77186271d963b3c1258056816b0a9418283031d9a3b3c1ad831705120adc7654057845a08bc34c873518a9003609f86eb1c0a13ac2c48049005e00441e986530bbe040c02b800d001603fc7648edb0c06242441d8841113a20e4488871b0e321dc43a5874f1dc63b4c32682751d96187c76c8409090227cc2208ee508b223fc76e40579c0a04fc08186eb09d60124017801100ae3b2476d82030c0601d405a883b26a102d62ef865307a6231441c87ed098e14d41fd8e0880af381409f81030bbe194c37584eb0b1200bc00883d300ae082405a8ef900ea05146ae88cd118e1fcc4628efd103e21ac00788ab121e37a409382f51de6056c6bb8ef11dfe061c2fd8f010f4623fc77d84591c2611020c3c5df0ca6174c11394451dd102d609f86031c0a015c10486eb09d636ea02bc057016a061c6c781870c061bac27588cd122a131c38c85511251061e02b80b50206177c32986eb09d61624017801507a63c0477c8eef0cc201d47758145119a232c40f8857001e061c41a81c12b1a3bc20e0c5e70ca60c14181835b062e0a441128ee8830f197467485e70bbe13ac2fa8eff024e056c77883030c8e0c6c9a0418380ea118cac8414589d600440c184c6816b080c1038f010cc23baa02bc1030bce177c0178015002212f42fd8d7300ae02d41018ef91dd63bbc779846506c60c1c99c818313f102d62fd86530dd60f4c0a280b51071051602b802f0bf635cc2f380151076245c7758eef1a6e3bca05ac02f0206177c37584eb00220f4c46284c70a6a102c05a87ed07f63bdc2a78d2a816b01d41fb8f8880af00bc2fd8d730ca61bac27583d3040e02d402b8838816b01cc103802f0bf6179c32986eb09d60054008883b122e02d4777405780e6081c42693f100ae0a32081c5e70ca61bac2758049005e0054008865f0cd607040818ec91e023bac07f85fb040e01cc05ac1870cf1015e1e988c50fda13242638145016a08941fd938110f2015a081c1c105da00bc02484eb0cd6197c32986eb07a6080c301865126a203fc081883b108233946708ee51d9a213441c891126b64f1c9f8871b0e321a6c3ac87d50e6223c443c835e838301240e08651020a03fc768465189d6180c008802f0dd6197c33593511082244438c871b0faa080c32983d3107620e446285df0992131c2d985350eae102c32886e50a6e3c72372c737040601cc9e387ed074e1a6c0a280b5044a0fec3fc87bc8ca33c9c7c9807307f61fb20e0c011005e0124275866b0cbe177c32986eb07a63b247808eeb1dde03fc2fd820700e6061c14682b50306131c46687f310d6003c2e982f5044a0c241238ee8830714d429b8182830f177c32983d310aa214446587f511d6131c29a83fb0307102c77b413f8b1200bc78186511f7a17fc09f883b042a372c7dd8249282e3c541258f40827f2314426802f00923b9c07f8f031c0a13ac3288fbd0bfe371c09f8fa10406346c68f801307a6386c6958187030606340aa86e508a219ac79480732a2a4f1c3f680b503a620bc43d88db0de6070426446e589d615742a784c48ca304fc7d08f0300923b9c07f8e0509d600bc00a80130cbe11442ae8651109a231426483870ba2172c3728f511b8e3ddc1528f290cf34fc41ad83048ca33814009813f1f42197c2288f0300923b9c07f8589005e20ec40c865f1a3a13ac094818b031a3ddc7db87a30ae21a3c6e582111f7609242b0d3410c46506a09fc0491dce03fc7818e0509d6162401780110ac23ef46ae8fb70ffa3eec09f8805103204a40c58f770f460a9447f8f291f5611646ed413f80ea080c07f83d3118a1fb4377813f0b9619e209fc3d300ea03fc10187ed109a35747db8e211a36347c6e393511eee210c3d182a5103a3ca4094812727e2248c0c38183027e02d40e9887b11fe1bcc7d584590ca138862e486591b8e3ca41528f769abb01d407f818d08c6157c0948819113a231422187ff8ba213223fec0ff0bf2371c7bb80750406346c68f83d3054a372c794883b1086196442687ed103a4fc44918129024e02d40c38183027e074c3ff887b0de620e471086170ff91bce37986f706bd23fe369868f0bbe560a33cc4c70a6a14dc6ae465187a6227446287ed0882131c37784810a6e10247ca456180923b9c07f8f031c0a13ac2c4802f0bfe371c2b0865108ca20ec41f8e2d113a23e46028faa8ca301d423285ff01fe195410183d31b9608547dd82490ca21acc33c88f70fda1934377c6270c4a3c5402a8f948ac3119432a85ff00ea080c68d8d1f07a62014406880b113a23fc42189f3088619e433e8dcb042a) (q (ReplayFast.packedGroup 6 0x11947614f8b88223e2aad3c61f07f95696283892788ba249aacfc17d02ea139a961c41f25853e4eacf8f92ab43513410a559f883a3ee2acec14f06595666ad6883aaa4b549441f544da89a20ea0c3c61f030d565e0eb85c4ab2b4b44824845f2561564642e883d0429563e0f78385126156360ff80ecaaeb513c27355698076558c9c8c809042924be0b2892f2721557e9448f9308223e12944c42b083e4a229a2c7c30b81110e9a28442aab300fc10a55578a2620daaaac409018e0b22aa5d50300c21abc724553b868a2c5aa97c05d0489094e13582531dd154b62a68553164d545e9298f63085a48b2a89c59f1bb544ce9c9832e9fbf44a47ef845f226554360be837aaa07018412154ed9dd2095c77f54b180ba52c2a44c7dd03e65222a14c7c90f8650a2a73cf951f76104c7c354cb8d724a7aa64d4cb299153662ac8066a9971afc35e90d8a993432435c90c6a97f1cd40a093bea96b19fc0f45313883a3bda116d313045952c618e8244a95b52b477a84111ded52b620f842b224152762328486a91b12440308408a91351cca7383b6a8ef00cc77a5465a09603547dd545d836e04d2a26c84d124551160f180eca85316a43d253f183fa4e629f6d44f09d1027624693288133202c4e14003813a000c04c53cf817e0b229e4cc2900ce0d0c58053c797622f341a18adea77b0b1c3584fd5a77a448c2328fd4a77b11dc22e8fd6a76307540ef80eca5ab4ad496a845f20994e060878302a6df1bb407e82f6a6d300f409f536182524d76005809aa6ab07dc07642f581fa0bd2716c0351c594d2e2ff958e85e31bdc1784e1b8076386a695c03b1a552d46a728b509a134fcca6c4c51818e3142607c2db181d0476684811c8c6f010c31b48918bf622426e3c03b1b8d04fe22e813e917312bc45c53478fbe52229a1c1f5293939363108e4c906f181441b53418076085234dc03d0d3537a601c8de8862317f41884d3f874e34fa99ec0b9297d064e0b58192a66b1fa49cc47bd806a1ef2378c0430de14c961c194caa5fb07bca2652bb8fc6509249dc3cd1275248e103892292330ea448c49178406245a8afc51f29d943168bd82b722c13ffe25280b103ea24c441080de888313fc220426da90e097c1368efe9fcf01cc7f1c65705193ede2b5845099cf1d0c6734fa18c42188c3e94efd83f252c276dc5a30e713b2e03f807b05993ac6011801501d606bc0554eaf82e61602752c1fb0b7d396e2f185db0c8d395e02f84069ca707740eb81bc9c9b196c30385ee9c9318a42044e3b80b607a271cc26b04e25232719ce491c6638ec2108e389c6739247198f7d08323e0a724ce4d1c76392471c4e4d9c663de2724ce3b08664a0271cce39253938ee2138e3a9c8718641164e3b885a105495d4e398866106c9434e339c663e9c2098f8a9c6710942078f909c6310b420a915e9c5b093c69dd36f00dd047608e8d3a99db33c4127824b19d93886a5c83049c2f03040f4497384160f5c31893a492e325c44b985ee943707bc0fa81f31435384e5a28c271c1b047c57a4e09872e19d2703c6a70bdd376e10093bc9b9702242b98450906f010c41b4dbb8f861f243d24d8f83fe12e40784d7782c2077ca3246e58dca138a220c03f08810bd637682f48fff00fc99a82148307157c3ff81829ae7184429083ec9acf03f437693251aed35761018917278a248a69bc2932991347608581389a374ccc62a4ce3842a210c40e871981fe13ccac6463989fe1c6231bc5c70b9e18dc31c951299c353c410a4c55807e049a61ec55100cd08ae15a822a93f30c5c18049138c1e4cba475c4f119811c4e3a58712905b20b447948918eee1c4a43cc023027121ae0118130900b042c09847fd807622423fcc89d13e51ef62fc93608eff1e843954755987a121a39bc5f926a91cc637f86f382160c12220c6eb08824cf2377c65508c2157c21e46e58bb25562364c60f28811a6e22f83e08d331bfc182415f82be1dfa33cc0430d920f82328c32f06a5174e0938441a8521c6a1fdc6ff0e490fe6231818d16bd0fde99780ec861f1e74292872685230f6c9d842898cbe112a112c76d02fa0de209fc6550bfa3832081d4ad061d015e0309476801b015c09f8e05001a040a0a2c31725fa0c0a081c0491d9203fc37584eb002600440818f01028a232c3fb84c9098e157429a84511df227cc29b84811c2d05160818f010bf6012476480ff0dd613ac01789130e32089c77f8225098e051429b86251ded0896466881f0ab2049a081c0491d9203fc37584eb005e004c0818ef908a2157426488cd103e4cf40c6859f1df9040e081891300923b2407f86eb09d600bc1128ef31bd2206446284c7028a14dc77b86251dfe089e2fa952e844b21a442a80491d9203fc37584eb005e00441e982a51dd6081c32c89231dda0ad415b8ee9044a233440f812702b63bc4113824706120c5c17a8eee844f185431388350bea3bfa112c0491d9203fc27584c7028a14dc3188ef68207012476480ff0dd613ac2c4802f002220744658de9267a131c779818d0a6a3bf43d1868f028a14dc3f386a11dee101c31284b30dc1015e0178057027e180c70284eb0206080c37595ab122d070640e88cb2b4e049a0c3c0550459040e02b813f0c061bac70284eb009200bc0089351107621044628911098e1c6429a85370e96) (ReplayFast.packedGroup 6 0x4deca905617aaf257ceaf98c76946b07cc0f58a34abe70b5c5fd49eb85c60b6c4f555db96ea0f241a686512a7a591aa90d5211505569e921874b248d548655182d914b950c632d868ea80f0e5c9ea533f81464cfc0b881a12ca20ab299fc27b063a028c3e8965903d206b41564ae98d1a17ba4d3cae905c6269a4f6c9ed12a9316e3e895db2862091a601c2e305ae585a5f3d34d26d52f962a88a5e97c7045c2734b138b421e92588cf65082a48ba575c06714d20d0c5104ae995d2316a53ec59729bd29ee02a95a692cb29ec4b28a7c95d30b6c5f24a5794f20e1451949ed93da0b5c4d44a2983aa170a4f5c55717d5269e16b8be692cb0b6452b469faa420b8c16d8bd68ca31f0c328869f0d9e51f24adcbf505ae31b234fc7c30ca23bf463e46518c421f3451d86450d9e1a8c9dc86510d3e300c4ac82d712ce259458385530a9a2c44af98b1292b31a8c3e6895b12b22c1c2a9854d15d257cc575469f8ca228ec36786450c42156434f493d856e357234fd3b90d461f342a7869f05ae27ac4f68c7f0aaa2c1caf98c788d3f1a8c3e689a71352300458385552be62ff2328ca3b0d4619143108b750f9a1944517893f127a2c1c2a9854d144e57cc51446518ab21f0c51d86cf0b8a075c9dc86a30d3e19143108b750ca22f562a78aaa947702345ba8c7d27aa376c1c683970b0e28eca6c8ab796022ad616d8ae494ff2cfc5ec8bd5267e2f8a51dca211476156455a4a3b8ab228ec53f8ab7152207ac3eb933e98fb2dd45ffca630ab23982542c6cb2c75297e5ff8a8514bd2ffe5ff82db05ae31f25ffcbed05c62ffa542ca8505b22aa2601cb1905ae2bba531d67514c6320416b8c0294c7298ca035675acea2ad2730d6771cc2288c16c8a1eacef2c5c51682d715d959d65318a88ac030ab41e3807f03aa5802b39c10d0a5159c69c987310a5559be00b8025015554f6008953cabff1f243e195feacdb191434486dcacd719549a54abd957e0cdc55e5669939e0cdc4b0566793da0cd44e956659c121a3ab31c60d0d1d56ce08795b281e307fc06084b501e159860439650ac4b4ce41a94bf98fba0eda5bacb750cb61f443e18bf9279a07f415480ef276251143668e172c492fe6a6a8b750cb61f0c3e694591fa612d447896230d621a3c3148bf8acbf1ca43d2565d8c521032b2dd2750d7249cab2cd601062e09eab2bc45f21695956b2a86bf0d723ea2b2acfa70d7a3ee2b29c6ff0605593e0608496926f0d7449b4063817a018ab00c7c905460ddcb2855db80ba58c25bac7c31fa653545ba84b52c712dd63e194592c9e12d4aed94d50142029405396010f861f34b2193cd06fa58945ba85eb2909590e03385592c855916a968429086a3d9aa96d25f08563dca5bacb751663167c596cb2d0a9e15642aa8cc0965b54b4596854716612dd6b22854f0ab233546598b7519363334a248cd0ac9f12d4a6a964eaca31994150564f8fa21f243e1827b281258fab00c7c32c023f4ab26c6092bed592e30595f6ac0312d43e1960128b159263148404a88b075ca225637817a052c03156238baa58dab00d4d511e25804b1c96491c9238243e68bf98b4216a4ae0962317f2019ab24ce09017a576cadb801f803e006c0088237261e018aaedc6292bb5591eb18827aac8b2c1457c8b0115ee2bfca248abaac872bd458082d915c919463e695f10a8657b472480610ca209daa42d5ef290959064ef84a113b9580e0eb9602ac371bfcb0d563d841a0abab12c6b12c7258f25fcc5530a9a2fe416c8cbeac47588c2a69624ac7f1ac433282aeac7b18ac13d563b8c0e57dab1cc7d10f921f0c7d095f72c6f175c35856358e4236eab19cb3f070a2f8ab00c5e32c0158c63e887c90f865882b17c37b073958b6331844e80fb01f403d81e8ac57004400980ccac53044c1b282feac4f016c20456258a8e31e2b11cc7f0aa631d2b10d409048d27160ea89c4ac3f198c9cf561d8a5614cc37e8724ac3757b4297561983fe5092b0bc55717f5585698494e2ac27155455256118f864deab07c54d15f958362a78b74ac172cdc08f8b9289a7169c26949cf92ce0cf44e7494992920cf449f56098f3e1caa872cf0d04c24392a46c6292919581e1058276ac0b136438548f18bc2179c358487f8b6e064c3ad88f0871321fc1c4560383c603ca267c4cf0a8158062f486b0abff1c7c3d255fd8416083c19455fba7264ce2478c8d511e157e63108648abef18843234e078d56381a269c4d31d5d57d621d83b6abe7133caf8c5410a7a053420455ef87b60f5c29e55ed841e0f6c38485eeabd744b420a9126abd3083410593cea88710e448e944301bd579e3d08726abcb133c29e55e3899e4ce2136c26d04d6521a49ac11b1269578606681e8ab83150cae0853c87e7064c1f9933cabbf38c48ae55dd84c6092c78855dba91a09eaaecc26f04aa098487355d78e4250a2aeac0232ba7007406655d1829e0cbaae7c26120b157365a7811f1885572e2a88a4aab9308c413c55c783aa1602664c5590aaa3322ae2c5a90a65570e1a98278ab83052427355bfa24e09847c155bdab7a09bc1318efaab7b44dc1308fa6ab7716842c155b984f608c4adbc353050144862168421224156d602183e0ab67044c0f455b1a602402c800845d200556be13d95ad84620d4aad5c6090c163e1aad4cfb91f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x37c41083b6a3b71784b135075a77a46bc8ed851320e952562549494ad47102c02d8498ad4301241f3569f8cce112a253c2df0d26129c363569d8f921efc36d569b8f921efc09586daa34357ec9a45133829e339c99c9503226520068d191a08c971f243df86de8257190c32293a4824b0354400806e800b04ac00281248ad31894325448784c256720e5c4390d261f5c339858b0eae1b044858883118215a40e584869e2703fc07e91ea9747183c3474b3996722ed41c18ba28883180c22048b985b622e2332c6651e255a1e3029686a7d706d49f556598fc65962b0ac66f2c2928d60f88a34899f1cec26755bb8ec256eaaf2c73b2bc9527e34e949eab3b17fc9a044d38eca134aaa5c7432b39540e31895028eab16dc3aa41c181fe070247fc60711fd054e25881528c5718acaa55699892239224d2c6cb1349508e16f82d916f94b26964942308d211c422b9018ad2f5a5cb4c846908e24002b4cd00508ee4892b4bd245245a11ac805569588ae488ab49c1ff0b855a4623a846720095a3e3a7875123bd59ee2b7817ea31b59ec283850920f541e683c91dd231a359c8f05423a84611642359294a847408c22a9034a6e34dc4a11850909de43425fac2d117e95a360ee8580912b237c44a53e3811215e40bf53bda77a41ec286906ca77b144428791b497f70b4416f8bfaa2af19649f18922a2a3455c8a8516795be2b4c16c8acaa2034404a37499393262ec2789c62b2779097679f82692209094612891672286093c7dc425184ba3c041288f1284bb09a412e568b8c52124435856899d6a10b48005683a336463c2168f2cabbb3ae475d84131d85576621684152589557631f863d1669440688086c4a9db01e4aae417b82f636fa8abd5d92bba53b288dcb7f175a0b645e350e98c02451212ed0e904ba450a873d089213213ec8484f0584ca3c12774c60323c1096e873911b1dfe3ba412d8ef0a237446c133824d1e21446eb418f60a1cf446c138825904ca439a88dd15721c2097488d515784d2093c8ab539ba73611542348f9ead0f17f42fb9142ad0b17e42ff860525615a0e1288f06ad035a0428984fd24955a0691784ff244d59fe376871aacf746d4285906ca7d7011428c9434a2a3454479e967b1dd945468a893eb21bd4546134824f22a159f679e82671dd959ee13482511e0959d6375871a974f1964a524b3d967a10c42118f30967b3cdc21591aa934b18849e1499785aa2b9a4c9cba706fe2cf24c6c98d132627a416a899a93270b7c16889a4931b265c4c682d9132559a6b348f37239a10b48d55669acd210942198f30acd33cf421391b0accf580c4e280f31c2e589a716c0511c592d5e1bf8b56acc31a9c9c6964e976f129c5db5243a44a3d6c2169242acb316a42e152eda5da3dcc7b384251ed94bb69768433085a496a976d25f084e49ca953d2ed256a13c495352ed89de141c9764be38e122f8a404c809042158f601f8ed6ac7717fc10a56158bfa4eda8c8d18f232210547965611ac2246f420891b0ac23107421491a6abe757cc79e842b236157ce21a84291e61538e22b846923512d5e0b183b8957b2d5c1a18abca8e718ec3634aef8f9a18a4af89648939f273c57750cda19a13ec858546f8fbe0eea584c33706862c224e7d6690686273a424c0fd10911b163ef86c4a8c73b0c81084152055421e0ac9086a8b74404a315451822e14baa1bc29302e20e441bc4c5b85260e4c1564b75811a0aaa5abcb57066a2b22577d66712f1296630683fa93d7198c246844a8b4b16943d24651acb21f0c3288efd13d5037606e945114b211e423a929493db168ca29482d8fb20e040c9946f29c5194641694070ca227aea6c945a92b3339c59646518ca220b44f5868b2c7a2dd44ac893f145e575c2a98a2692b315644f5882d0d161944b1e8b7513d920b6b2c89eb29b259d4a1b93d506fa0e34328820118b6256455d86a3074e2c1403386910faa2be457b8af115e616dc2cb87350eb2058c41694de92b31a844ac8aee98b71a2462d545b98fa0b5c57a4c7da9b22b9262dc6a10c8a0abcb308c5b04f5314e80280d51eb5307e21c902e956f1c942974a7f841a0aaa117c055045d28ee73482ae93d729fc5ba87c314763bf47308a6313d6155c9bd95f293d71f0c77e8a632c2227aa53fcb750f8658ec51dca3b18fa0d341e44a7d8b2a516a45bc877116d28ee5ba8a3b06fa31f41c683972c2a019c55b8a7d181a0b6c5e94a7d94fe2d3c5ef8c1f18a6058ca39882514fa30ca53fc2db167e0b6c3ed81f11bb6161c5ec809314fd58565108a6514ea019c6ed8a791466161c3ed8a5514ce51cc4928a6b2bb719cca71547390da21dca3982b7102d55e6b0a881694772dd49ea8a3b1cc14cfe0eb85c094772dd49ea855914c5269e2d487a892cb269c4b24651abb628ec3e195792bb61f0cb2395db0ca24cfcb3d547b8b4651eaabcc6cd28f94cfe140933f03be55e2b3dc7c32bb63bf432895b6abb7576cb3a5679869a0a02b3bd32f2c8959d6a6c8af52cb2019c16b855915c919c625280df0ce211fab09c281063a09ea4f6c9ed2c26575e2d495d72bfe2c1ab2ccb7529b22882abcc281055a01fcb2c4c0380fe0ab251dcb750f8628ec77e8e6114c659d42ab937b2af2300c63b567594762dd43e1963b9dfa3984b1d8a62ac8f06e4a29563b8aae) (ReplayFast.packedGroup 6 0x3ec45484617abe6185c338c935224257aa30bc603169902b63f480c3285e4f5410080ad0f461702056c3a90fd21a941e4887d27aa030ca1782a5059627e437084b3059a031c54980ad05523bf476384b90cde1e0417582b50c2e2c0c5c78a3f17222b345cd8b370e6e024c0f885971d76104c3384b4d8de23192581ca3f00d22b3230bc0c715260ad42b386170e6d27e6a5c89f8952718c420447379dfe3e747618f250c0600ec49193c526a1185e2fa8a930406098c7998f351e563acc78b83cf0c2e1bb45d38736952717d47778ef91dee3bac10486ed07a2185c8ab49359dfe3bd42098ef68eb710447c8456780da01ac51043618e7e150a0cbc5df0bae1932061c6a507924f5410087b126124ee43698ddb29aa1e0417594e50fd21acc1d883a9072e21f477e89350186065c1248275069a190c322932b05960a0c151836109bf52e4180436183c6161c1be82b51526137ca2e85190b3e14fc2b3836100cd159e2b393b71e623ae477a803b18c9159e300875b0ace2c0c3788c65169310447994b039faa3c021b0c75b0ace29cc1b08be100d22bca26fc1e303be012c58185b1226a509c2f784df02312c0ea07852f284e135c2f74a9387ca1454548c53f14f329b40334a738a9a29c2536c5592c1d065e35283c904021fa477e887d27721b4c6ed83a9032e50f430583e5115e0abc2cf8013002a38840bf8fe10c160f240f182c506aa531c32649358bae0a5c54841978fd23bf49ea83970d4a0f2410087b12612376c3c083a9032e19fc31389350b6229b40f480c712b20912536c6270cfe15bc2ba853f0fa60c7ca0b85d90e8924d61e4867f1dfa21f49ea83971bb608041d4859f126a0a5416281e902fe0424533d44f0a5d24d631383a9059a2a4406393db048a20ae18f87d28eb720ac61b41978d4a4ee410087b10fd23bf49ea887d072e376c2c3849f29aa1e041be932b059602b414193170b3e1d6c0cb882b989e308c53c8c3f16a605940c9939529bd1d6e2b383610eb629cc5368a6703262c0c40b4361969a2d0c5a4875706c11d6e0f6809317c22e2c60e8c1700d61d5ca214567968e29ac6188c15102e45bc3ab816510f6046c441852f097a159a1b0c16b03262c0c1b0419796ca328c5498c6703da058c3ad836110f620ac4418197126a159a98bcddb0b0e472c6178a6f188e30645a58be182c6205c5f094dea397154c0334c418a9a31028c1c60329e93d167a284111e8545be0f6913d82c64df440b5135939a3efc4de4fe1a96a4caa7dfc71100cd030e99480c3089d270e8ec91c508ca3fca380c7050e021f4a403c73b0fa61c142a247818d4a08043f483a92d8a1e043049511284a1c923c0c3a90fd21a94b6293d527be50ba175d16f27aa0ad43f486b307621e04a178ddb0552270c175904b04c617e4403902500863192403c6c91f7e3192175c7e9056a45bc3c0942f0d4a1b8425993d51d8e270c15486b30762201c96986b3056a201c15291831246213c42e946505d5270e9ea82a9228a3f844e18429264644aa763cdbf2652030e06182cc9387376c76389c31f631454a304ec7a27a270c21a800c938710a489548078ffa098c41f885f05cd1e063c0916f0d665b0440391471f7a0ad435983b10c0a472a403c2b507624ad43058ec707d243748a3826105ce217441e94e08f031e043f4866f26da12cc8b783c90d4a0ad435983b11f624c5c8958a91287a0fa49948ec71fc23efc89a80d513860bac42e88069f631e048b782b50d660ec42ff91cb1d8f56ac7c3943d07ca22bc763800d1f6214546ed51cb806a472a3c0c7e90cde4db425984b904021e042e053099c4e1894b1380612655472e1308c65ab220b9a598c62704891e0659887e927aa0e5c43e8efd0f012a46b5e82ca8f0319bc2c3837d0d660abc1419329206e3194275859f186e2d1c60a81630eb2205c3c0887b19422a44415888303da06649b4891c98cb161c1be8c2f18ca019c5a38781186d31962a98c648f031f543ac881726121e02598c7e927aa0f2435283a903720e5c43e82a32a7a0b2c71382750c4e091418f8ce70fa65af459893daa2df1fa4359916f26da50bc25996c30bae182c30491b5220e4784021890528ae167c275844b027e472ab61c7e90d4a08041d496c32d8a1c94a128728ad873d048b787e926da12cca17842b236a22bc0088e27083e47028b7d3d50d4a0ad43f483a92d821b8425996c3059a030c6df868922de1e7cb63c7252d8b1bec37c87d2ab43544c9ee516f8d12477c8e5916f2b4210a48da55a1a20e17e448983e91e823efc13495a0ad870a949ea56c18da64ee2b5fc2a505955af613a9416a8af4f543f4942f27fe579c6c7d1b508563d02482c7e9120920cea2b87e7097220cc6c756bb8c0e191a574c68515d144ce3a19132ad7307fc3f59398ad6f16a42de56b583c6126ab59c9c3266227caa37c2e328dd5ac625986a30fce1b82b57c02508a15ab629d805f0815363e05f8d8eac2f182c1f64a4394862e0c52782d717615486b0b9520ad5718b43e956a99f42191ab2fc5d70bce597a91ad6a70c9d2dee313827696232c4491a4a4394860b8c16c8a3c94872dec16d8a42ac93015c16786af2c91597e3af965e90b318ec5cb42c38d2a0b0c42c94738fb651ca999c03f042a4ccc09056a784ee5a963138646a77b1784323482183ea)) (q (ReplayFast.packedGroup 6 0x3f4c2db8711152a12b464147119526059c24f87690b7a16847e985b710d612b4388486b8b7a16842db8c888e232a743888a9a8ed330fc24f8167039a1f04b07859f27ea1a9e0eb85be87eb17842f283ff0ed107360b38ca3152616dc2da849f146e07343e187e70fc632cc66a8cd1193612bc3398aab03fe4f642df856b2a52167c4758e96839b127c2db85b51fa6073454b84ad190907360b3849f0b7a167c7e985b5039a515c64641cd893e17140ec81670b7a167c2d0947d1fa64ee46518a930b6a2c9c1f2886b2642126435386a30d1e297c0e695492af639120e6c1cd039216d46358b5f163a0e1497e83f514f92c9e24f81670b7a16847e985b5155a12b464e4a3782ce328c54985b70b6a127c6638a370e222c9c2de85c50b42076465a8a8d09312c9e5498a370e22331c0b38ca30b6e16d43f387e3196a327466293d9151b2a344354a37893e059c2db85b5146e329c2cf85bd0b7e1f9c0ff8cb1152e12bc6424a3782ce328c2da849f164e167c55785bd1d4a16fc61087e703fe54a451b8a8b0962326251bc4ad0b6a2ab45548a370ce6165c7514b2782ce127c2da8c8d164e1f9c2558cbe964f16d49dc8c75039a07243d985bd1fa651f42c385a1153e2db46618093164e0e141a195f4998f059c54985b5093e1f0c2de8fd30b42167cad5948b0d4657ac662c71128ca12bc6694ab38a163622546c4eb07da01242818f170ad6142c2788d8093f7140c78b486b8a0e140c2788e4f0ad6392a3d8c01310d5112626695e5289614fc3e3873f03ba4c442f784490b091da670384950936111c0f183610bdd1a1e20b84231c81138e35195f682cf059c1dbc5b50b660edc3f38ccb0956325a1dbc5b30b6a127c7e98ab282cf1a1c271842f19462a4c24f816709d61da49ca83ff26fa191c3d887e703f6335a0b3c687093e4ee427187b70b6e16cc0e487b3198e15040eb85bf0b8a161c3f38cc50b5627ec6398b69164a32e465d8cb7190e0d0c1c2867302ce0eda4fdccc7093e138c2a081d70b8a1f9c3e181e3194616cc54689fb265e03c2662c5b3198a12ac6474cc78d0e127c9dc87c10f9a16f47e9947d0b8a161c0ec8cc709323362663c4e3093e1f042e281d70a7e0f5c7e9873f0e761f3465185b3198e197c36f8a8c99b316dc2d981cd03921ecc6398b691532321c5928cb919760d0c1c294df07ea0eda663d6af0bdd328658f84ad1455327e65084ad15611a1e24f84e319462a4c2d98aaf110e1f8c7e985c503ae327c3b4854107ae1f3439d873f151a0f943438b290ab2331a343d6bf284a1a1c36f4c9f8b6616d4559caa7095a325a557c7e32d6d1da62db85b30ed2075c0ec85430f9a126c6548cb90aae2c923b4c5c50f821f0c3f185432d6a5b22271c4e319b216cc24f87690f861f9c54681ff0b7e14544fdcca30b6e16cc24f89510c8e189424d8c87095632da4a8c42f15651da666c849f07b6328c2d985b51fa6171454681db193e1a8c3808499093625442568c9713f61da24a8c70107b616cc2da8951154e1da629c83ff27121f4a271ccd9152616cc24f84e30ed251f45578cd78b6216f2557c5b3093e2a4c66c84e3151a1da42e281db1946327c5578aa1095a323a64fc5b70b66321c2568a98955f0f6c2d986a30e02126c270940b0a720ffc4fd9590951b327c55784ab1519327e25684b1193d138e7e981ff0f861f143f185bf289e5b242d884e309ce4f6424d85e70a764c0c0f44ab3884639523b4c7e70fc62acc3b484b119ad336624f81d90b8a1f9cb614cd799ae1c4466c56c98b6e16cc9ca8ca895672a84558871115655b0eb6185b70b6612ac2588c8701822a32b61c5b70b6632dc64f80c1095a2abaa05c4eb07be502c1f2850b1ae95b062838e54ad7f5afc72585131b015afe27d96bea6fb13ac9be56bf89fe35d2b07cca307c9523e0be948ea91716dc2da948a94531f8c51455eb953e12bc65f55ab993632743888c8ca72b16dc2d993949453168451495baab234e943e9557b88ae3962aa4c46709f611ac22a85131cf2351c6be93eb1ce91da655084b119891d963b287690bdd1dee30184f70ef659d2a7ac0c1093552d602483eca917329c65987111969519655687111555515e2568a9ea8872114ace5425802e00a40994879802621e29edc6230e7617ba645c7e10dbd3226645871119114e5665c871119754df674a83e509f639529b4c047010202aa98bc51507c945ce2818e4ea2df30dc0c688ad22af23842cd512187d214b27f0c50b19c93c5e2858d849def197c2f74eebaa92313a6c1c5b70b6601e432c8444994730fc305842f08623452633c7e30b792e3e21e8b8f0b3130de2db85b3186d21ce439831485e71bb417942238a32088a2ccc5b30b31313e2d985b50dd6130a61fc423086233ea2ccc7770b3110f62db85b30caa10f261bc075087d30c627583e6984706342cd4c178b6616d407f84c4974f10fc5c7c89d11b92d963f385bc96a7183c1f44b4d8a465a82549c4311a3d2a463f283c2843b181410e49f990761ef249ac7790bf619da482c60d2af64f7a3c0c68329151cde0458d828c2f018454942eba5f2091a061d17322ea108478d40ad87921a949ea87e9018650bc37084b318a202b454996be815b02b43f480c3120a4f54a1782a90f020bac3f48249285e1a9415a86b307620a9416681e30c2e) (q (ReplayFast.packedGroup 6 0x122c54e44c988e2119423c84c92406482c227848b1e9a2a7620f91f88993019429080ff099213ac23888af001a2a7460dd10f02b234aa54ec0650a421324457800d083e119470d8c1b240e2a748fe4e1ba21a2a7488544c988e21194308860b0992481c907921b10ce4522264c0650c1611c423284790992411c70d8515242a10742ee4e1b8c164804908886721cd1776901886723f113261ea806507c61774264802d009a182c275847108ca023c886910f10ce43a2047c0ff07a600e410189171c36023c41d44c980ca182c30885d509d600e42328479209a1324900910d240a484e90391ff8dd61d2c8c144c9803a03dc08d84510aba05dc0a4840b21d2132490d9149883a47f2874d111083a442a264c91710762314264921121cf10748fb504d8a2a1354228920280cb0194811c01507cd0196873904d2046046c337808d27fe0f943b483e700ca10d4908504da1d2413481184651e2e4ffc21a9204a1d3408c23c843527fe4852873d04d08ca11e428584f321ce43a478b8769240d43a63b49218a1cf1da4909504d8bb20f92823d20b23fe3edc904502388ca11e42c44f478dfa3c5e2b584e68b130f941f385d71e9a3d1c00985891f6e3d2a782c6090c1647ca607c1ed0126303a45bc597174206643378825116e0ab20ccc16307060662497c58f125d3bde1718a6e9ce34f943924e19856e3f9a6e3c6070da61a3a670c1b72a0d33662b5915e99af17842ec864c99ab0e5ca5b4cd3a9720c1a668c1ff1045331e2ec868e876f07e41db4cc5829e1d0c9a4832f038f08c41ac40e781fe371c2e58e1881c303840e380e699870e940a0882e998333c467482551b2932fe1ac832c913f117444f43c38fd20f0a65dc397152132e630b8ce699671f5caed4cb1a74e4cf2651c7012ae90936126824f1e593286782914899135a04873496b991241348128469208125a64b589690059327e033834315ed326e237846d204532462fc821299133224235847725c5322695a84712541320e32f8450823b04746924c8188d6117c7384bf597ea2ea45f482d518d92fd6a118bf5177517962f285dd0c8d2a6e2348a9a8bef17dc8744c7580ce156457b4c6b8c4a5aea62cc6070c921a3a61fc3412a752cd659a833f190119262ef85d70c9130862f285dd0c9117ae2f585dd0d1d2e662f485db0d1d2da62ea840a964f177c2eb8646963b339ca81954a962b0ebc3f386a50fa52c2e305941295632c1c36d4aab89661ce2550c0d5012d026604c8842953b122c22747158c061c5410a4a9b87ba4c6c2358467208d2a5657487a68cfb195c33e4a8d8c063384b3a4a3781fe13fc264c6eb099127d6307952892a302b425d45c7808e02aa0bbc177023108b64a885c90b8e08b41464951842a23ac41d85cd109a0a32475d59904291ade3f486da8d57540c06586168d4f0ebc35687d2888f2c1c37041678c4a10120afc167093e30fc0af86a70d0e18442df81d5088e1bf428d87228d4f30fc0b3815f0b3e1da20afcc3f02ce057c0e6c5210ed1057e2db81cd0b66127c9dc8c7302ce1c343db81c90f6616fc75285bd03fe2c945b487e70fc62a6465c8cb719760b8c1a1838507761adc0af46878fc616842de44478b021efc2de43f58b4204ea1dbc395296d07361db81cd0fd61f8c3f385b50d0e0fd42238c9918d63274353859f151a3232353c1670e1a1edc0e487b30b6a127c7528b1d16be0d0c1c286b702be2fe2223c3b7039a1f8c3f387bf02ce127c475859f184216fc22381d52cc6160428d8a3687eb1a1c1db81cd0fc61f9c35587c302ce16d424f8cd119aa326c2578673155607fc9ec85bf0ad6167ca8583f519810ede0e687c102ce127c47583b70d4e30fa475c1cd0fc61aac0b38ca30e451ee60fe83c08ea718243234687839a1f8c3f386ab0f82059c24f8ca30e461a9c343895107fe191a353c51b0a421a9c2a046b782ce1c343dc81c90f661adc35e8752919307fc2df486b90d60d0c19b8b0a90d72c5419e8c588d571aac1db81cd0fce059c37e85d90bc21f0424f85410c8e075c2df886b0ed22542435c5e10bb2191c0b3852112a11aae0e6849f0f7e059c37e86ab0b0207542df46ab82ce1aac2908c3e87eb0fd474b83eb09e63632355c1cd02ce1e4c39344e3a9c200fc07e88c8839b52840e684e30b3e0eda271c1cd09c616d424f86ab1fa62a7a355c5b509c6073464680cf28ad073624f85c503b21aac0ed81cd2942138c0b384ad096223ac54a876913ee27d464889510d4618244354a95a942073447584ad09c616cc64748eb819e16cc2cf8ca10ab2327a0e6d4a10b66127c0e6859f1fa62ac42ac8a2a839b138c0b385b3093e17147e981d703b2076c55081cd11d52a4e2d985b518f60d0c5974a8d8aae2c7248fc17d0eda0dda3a9c3bb123e1d4a51bca371c9e11a47514a7d8b2a2e6453e4a3788ce11b472c494d8c121c8a355c6ab07fe126a3b4c61107c91c461ec860d1ded138e65184eb07ca30fa1face5909de140474b856b1d450736308860912a1059e24f8a93194610bc0b387690b7a17142cf81d90e22073454683e50932138cb6041cd8e22127c3b485c503b607640eb81670b7a167c7e981cd194623ac25689f713ea0fd2475c94f129a0fd61fa886b0f9a381c26c854090d71d943e984990e76111c2f7471182ce127c3b485bd0b3e) (ReplayFast.packedGroup 6 0x30a463b8a74a21b443453482e11719443616f82e3147d442eae58a1c95070b7c5415109ab9a2c02516ca2d15bd43b60da8ea4a107312cb169082951f0b7c16e8a8e97df2a045f78ba8a1d3175cab750e782ee045c99c50b188ba48da841d329059528b651682dd162d420650e8ad305c62b7a730c6fd09cd2f96b429687225217cc89346bf872a4fda35ec6bd0d7e532a35ed29d0d7a4ac2531ca6317ca398263bc2dd172d2a8e5518c77178d41f6625932898ef0b7463b4f4d85c20b8c5d64f4ba346596a7a3c4d10a5d3d0e3a18354850b1f941424f05a44e13c49174e43a16e140c8584bfb8a12141c86e495b92b62a3a003c2b70cae390c003828c97d711a422b9292950f2fec5f582d518ed297652e82d305a22a0a52ecbeb05ba2972530c52528b9025e03a8096824b179c092493392662a1c5304bef85c231b252dc2dd05a2296a543c2d305a22a1a530ca6105ba2fba702c0c10176113a6c8c6fd0e21338e35286509807300c1594185830a03ec09448a38d160ab20aac15501f231520e0c4f30381215e3ce96628ae31a8cb2e44c3817e0b3a1e7ce0507cd072e25181ca840b12bc9c241778e865742092c29726f1023e28b8f4680cb019423b918902ee455404781250ffa4422092c08f08ee11c403291e908ca479c41d884d1c3245c4a9a812482ef023c232847700ca479c238817723d1061e22887f51b2105de1928125883a4792047c06508ee11948f3847123d2061c8aa832523ca11e48f691ef09860f3c313907d0cde02348c48125011e006c045824310ae0b32047c47700ca47bc261907d030e455423291e708e247a419291e5231204940bb8205011d12de333857108a108160cb864f096e113a0bbc47700ca47bc261907d030e455423291e708e247a419291e52312049423c91ed0c4e082c01c83d9011a090c3fa856b23d6228c33f81770409228e8c4907d23c644242ff825f19c5049601c824904ea3d0c88491e300a60492192c48b0c2d023e03284772312061c8aa84c320fa00e48f7804d1e86023c12482752212478c092c1570249023e192806508ee061c8aa804d08ca479c23c91ed23de130c313907d04821fd42b591eb0c9a3c1488484ff011d1fd639b89c908990c960328477030e4554030846523ce11e48f6847123d247bc26183cf07b2007c192819708a10c9623b806508ca479c23c91ed08e247a48f784c3030e45541e79571064a122c7a691e4864b15cc2b88627265258b425d82cd0dae16ec17587d3064a07a21e7c20b07b202340ef81e300b2021483f856b02320816025802c830f019423b84c320fa00e423891e908f247b423291e7040a061c042848f20fe113c994856b0bbe45c478991eb2c4e01cc1e991e500aa1fd442a8f4a830f11dc032908123ca0154841818722e211948f3847923da19ac0458fb723d6120430f91892212092cace883b0fde14dc1fe418788ee11c403291e908ca479c841848d090242048f280550c3e0f3c10284c320fa00e48f7957108f247b403981870dae462470c885511461fd41fe80f71e2614d42b590e6830f11dc032908123ca47bc8c48e19056e213c98c81870492193a873c70109d1420e23b806521024794032847708ca479c994917100e601541e78205098641f401c91ef08f247b48c48e19056e215442787f526323c4c0c3856b0492065c225508180ca11dc8f7847123d255c423c91ed08ca479c2458e270036017c2268573209b16ec0f444c388ee01948f7847123d211948f384c3209a47942458e270036113283fc085091e1132826c47700ca3d3620f8f429e9738648c444c380ca11dc23c91ed09863b462d181349c3717842ec8646953b15c4b4f4857813a0aba2eec66b055d130e23b80651e8611dc032847923da14648f5852523e61bac275847123d211948f3841f23ca54d4245862522e2389c30b84050036455429a844d0aba130c466918910ae38622c4c41f23c9019623c846500ca2a742c4841f0bb916262c48ed107d2148c3059214953b10742eec06508e2119423c85dd153a13249058b4d21052a7683f8b4d23f117769018b4d21011326433848b115e0044009954f0811019623884650992004c54e8065115e182c8fd920d10ce4812032c47908ca11c403284c900262a742ee84eb007222bc3088e1b1e96219c90791ff221d3d2e27590e723fe442a70dc039242644322eec8af0bba14548fb920910ce48022eec5dd24152a767a68e1b00ca2a7428a84c9002613ac01c841d1e961bac7a8c9290ab2460a7a6c41f1ddd3d2e98a92109c37019454e8521083e3d4260dc611115d2a7623c841f1e991326032847108ca11e426485df1c36306c28a92032416413454e4c1b8992177c2328c1b1e96480487491f7209b413498f50e9883e386a7a5ce1b0992175c2ef806508ca11e47a588af0022107c87384090916480c2909206a1cf47e429091fc9e97386c0ac80ff09920194275803908ca1bac69590e7221a442c33590ed040e01cc7a550e78bae177c457910d209b0044823c48b0811306e70d806509d611c490480ff18353d2e1e980530a6e003c46684c69c37019423c84c90bae3d3428a85211e96003445744c980ca11e42648e1b1e9a14547a54e1b8992019470d851508f2119423890472402113c245841f23ed386e23c846508e213248239203089e)))) (q (q (ReplayFast.packedGroup 6 0x37c4f78181073616b4275847c81bf037c4c180e10b561212070c9dd01be260c3b8814323f627a45cc86730732023424f80df1306125c4f2858b0282266c1ec92cf0872277c36084b513d2252c4a987d7040a1df4070414381be260c24b89e513ba162c0fd877107ae0f642e187390f8627a45cc84950ce64b044ef92db09064b3a06fc77102862e6406f94d51295037e1ed83d90ee2050c5cc86c113be0fc4a4789d50282266c05c866f13ba165c0f68093094a066441288291176204c45a949f01be105423f414393ba05044cd83d707b20f6c0a1838313aa523c1f889df0d8227a445c857f12950fc64f289dd0b2e05044cd848108724e7446b88bf2c824cf20a1c9dd0302009c1ea801907b2050c4f483f12592535405543f18282266c36089df017227742cb8181004e0f5400c83d707b20f6c24f84b9129602ac0f6809301ba0fc421c89e5291e167c4ea89e103320f7c41490171026107c06f46c187ae0f6435184b30929050e0a0899b07ae0f6445c894b0286277c2bfc4b52c9d050e0a0899b0ce61a543eb859707b20f6ca2484a313ca523c4ea8cb3125a24ac4608907293e10743604141828605044da93d500ce0df42f685db0e4a0064015813110fa26044e689b112be1d643ea8163281e07ac4e6913514fa26f225fc2a328bd05060a08e09028212a63f181ff0b8216a4242c9e10aaa259a0e5c5a1090906560ca8966828716442548b990282050c24b89e513de12a44f4894113be0f541eb83d913ba19cc21c81cb2572104c94a44a9906605021ccc3d507b203744ee4143814e0edc1cc4141828612a40a093ab097d0e661ca839917320aca25fc5ed0056176c1ea801907b626244ab81310aae26142d48ab68283050c25484bf12be05044d683d707b6236461e89be8283257c43e8947128227344d88141074a07b42c38163070626ec2db80b10ff62094a6f89b8897f501c0a144a99bb6050a242c3d907b637720c9c3970565050e0a186a50951050e4a089df12960f641ed89dd02862754a4789e50872064c1f8809313060e44a6241939282277c254814313aa064c4ee83db07b2523c4f28439004e0f5400c83d701564fa42d5943703c627843e3854513c612fc1ef928e87e30f541eb83d9204e104480c419393ba0f6c1ec948f13ca10e44a584a503260e8c1f8902e8747009c00c91fb0155064e0468093130607ec83941439282277c2548143032627bc4a589dd094a221c1d189830fce0e6c9bd847c87e30f541eb83d901ba409c80c86d3082640ca1d1c9dd1296009c1ea801907ae0f640c0809301560374369896700d257720c9c143129625044ef89dd0952009c00c83d90eb247ec4c180ab03da024c2cb8383033240c4412843910ee35dc2bf89e48287252c4a089df13ba05ac4f789a1028505ae4a589dd004e0f5400c83d90b5a16842d48983015627944f0809308720f7c80c41438b0e0e8c4a089df016216dc1eb83d907b61d640b5898302c60e0c0cc882510ee234c3fd8193027a27946bb85850f8e15144f1814312cd05ae2c383a31282277c25280b10b6e0f5c1ed849713ca10e40c9816b11ae236c41788bf027a121429f83f08333024c0cc43f187e2278a3bec3d507ae4b0420a92ac895325044ee894b13be27a4013801907b20f6c4d0877d0b22260c05584a913ca1d842d0857c8953252c0498693095202c41eb83d907b610e40b28d430eaa259c09e81430a7e278a3bec9dd13be27a41ea83d913de2e643eb86731202125c3be89e508724a52480c9dd1296009c00c83d907b6260c055859701262e8481a89d50872253a3bec9e90ce61f5c4a589df095202c41ec849713ca1d5c21c858b28f24b3c45e85ab12022784283877c910f27744a5802700320f644438a29130602ac4f28093183d125e2d1849681c3242c40a80e0934307c44b349418d5e25024a7d48f13c925061eb83d901961272416c1dd03ae06fa3d7d24d085a3d7a23ec47d00560f5400c94db23f625044ab813300d21ebc4168f8109fa3b82416c4f909ea3b5a3d7c3d507b63b7c7d6850f1efd125e0b9857e88fb261490d81d502e205cc4eb8a0908fa125c3d794b713c21a2c41647af88fa16445cc849787aa0f6406e89f688fb029c90d808d02e2275c0ef894f27aa278424b849f08fa26844b744978f5e0f5c1ec88870e72125c5078a0b14020e04a4a447d82c207d40b889d70746077c3d78173141216cc046847d05c647ec50547af87ae0f6405780b10f5d20b63378a0f13ee2e642c5882d155628024d0c3d707b605040a189d111b2281a3d7ca010f5e268290dc02b003204dc0fd81be9fbf529cb5081bc9fab3f547ef46ab8d560b3290cc3852a11484ea8e9508a41f1fa41ce510da21a2eea905cc4b1c920b3a904c7970f161f4a903c3832af1480e2458dbe94b7296c5f482d31501480638084e696fb2df452251ff8dbe1b848fec625283547ee3f39452a3f30e44a1551f7892658aa8f9c36b055d39fe23b845f1cfd448e8f98fd7007a448a8f9c03b008640621b5c66906d60a828f6c4292ae147ae2b6876ea34711d422f8e7697532ea45c65171932a262c16c899097532e5c16c8b788cb7196c32e87d296fb2ea416b8b7ca2ab01f4af05149971a28fc16b8b78a2531754abf510d8d662fbc1718a4498ef443463b5081a1020b8416f8a2298ef) (ReplayFast.packedGroup 6 0x52ea2edc20d055a0aac337808d125d16be3b087a882e3083c106839102e116b610688a2861b0834704830d092b17ac156417d82fa12522bfc1ff257515964c8898b132a263c4be837f268d157e2af84ef09e642222afd0910a12489a2a5c1fb0b5606f22a3c2f906f514de0da852b81025262276c6cd0daa5b1225cc4ed0972108c7c544ed89723de420b8f7c8973107c218842b250112a628384f125451296281850109da4aa224bc38318591256107820d0eda0dea241d66f14fd062e4998a4281cf062c073447f9fda46a423b91c887e32a8c7a68a8314910f6e5f78a8f22190f668408a2c87af181c34743d5884248821e5cf0b1e22104c78443a3abbe38c4210915887371a5465886c4873309346504313885a45da104c63b252506563b183932819054e98290068283476444f91c482674b5481b929708ca4092059cce30db500ae462890f2ce9009e170815280430e0ca0f400f87ae0f6c010853f03ae003caf787c10b81003e0078021816626fa007c00f03020c4a00cd18f232611748ce400f801e0504af787c1004e006405593cd07ae0f6c29f88d903c61f342f6802b00420f54a6a8e5b032a4fa4183964513b215644ab813312d1065672d83d707b6236401085e3048e570c72d83d5032905061eb83db2bde1f3446c800f0042009c1ea85e30032050405582a328be091ca6a8e5b04f606564c695f2828357bc3e383d907b60f5c29f81dd0b0a003c2f6802b0bb60f541cb872526d614bc2d841059e0a141c277924a81bf0acc157838d054102de3ef82d90d8d003e00780b38a9a153c4bc400f801e00ac0108027003225a42ac89fe801f02cc2f685db07aa0f6c00780b71732037c4ab897712f616ac339896f0e464a9a06fc0df0ab2065206fcb990bda176c1ea83db09d6155c3918a190732285a05bc5910b52255c2aa8984801f26fc05980df05da04cc2aa8209137e037c17680b302661554af787c107ae0f6c29f81d70b8a04f41f88587016e04140f5849f074a0f2c1ea83d90872448c00788d7117e52f42ac8a191352285ca248385028104ce0c083d72bde1f341ec83db0a7e078c24e81dd0f8e16141f883a50e5e161c01583d5003225e44ba896d12ee1f6c349887f12c60ddc1be944912f616a43d0896f02664dc2059c3d7137e57bc3e683d907b614fc0f1849d03ba1f1c2c283f1074a075c09e87c111b2037c2c383130b8a535424f83a3073625bc4ba896d127e16a40f680b2873726fc1eb83db0a7e075c1d195ef0f82171424f94d501be0c4c1f883a503c604f43e688d90b0e07ac05b8105016608262d48559141904161eb83db0a7e07741ec95ef0f8e16142ac8a1281670f541ec8439224602ca05bc3d72bde1f341ec83db0a7e078c24e8559140502ce0b285b30796003c46b88db117e223c41794bd0162250c4aa89490905003e0b28209123a15943da810529f61d5446680b3016e003a189c3a3032a15644ab85ab12dd065650685ab1311037e18980df032a261c2d58a070bda176c2f485e30aaa25c21ccc673254d065606f81950a9e151c4b741958b56153c4ab40df81be153418989be81bf0c4c50880df12f2152c50640df873206542d4839b0282037c3f58201143227fc4d494b7279a285c45c8954873306541cc847f092a117c4dc449587aa0f5c1ed925d0a6e495a242c4af181d11fe1eb83db201e14dc809439b870a27321ccc3d707b20f6c931853724d50c4e0ca83d707b20f6c46c95ef0a7e1cbc3e087c70f9a04f40ee81d703c6161424e839907e20c4c438886d110a11fc4bc8a13140612144c481eb02ca34fc4d481412b1e0e6c50c448592f216ac2aa8a0c88ff0654af783d707b614fc0eb83d903ba1f1c2c2802b00320e6c23f84850b6204dc0dd44858b5615644ab447fabde1f041eb83db0a7e075c39788d9073204f41f8831310da221443881dd07b21f1c2c281e30f9a11fc1eb83d9093a00ac0108027003225a44fe89f103d605942418d3f13390e6e2d4839a88ff57bc3e083d707b614fc0eb85c5093e1cbc46c8399027a0fc4189886d110a21c4460888303c60f643e6849d03ba1f1c2c2858708fe25d44bd847d12d911fe1eb83d9093a0f6c2c281eb090611fc242958f27aa037a242ca05267a2852241c1412b1e2fe41bf93e913b511fe4d5899f134611f621c939c87e30f5c1ed88d912c215644e9439986620e621cdc39b074715542a98978873728342ac896e86e701d432c828e832b0dcc0db819486e70e8c1cd8372874717b42ed87a10e490e6e275802b07aa00641ed839b2afa4dc21cdc4eb0bda176c3bf4373a81e26f20b8c17106e50e661e289ce845f080c2ff8655294a4d42102c6050cf1072e90c9212832b00ac00c813082d700d42ff93630429050e29787a10a55040e30f822e81c31f1c3d340df81be27bc25480df13de038401380190b2202aa070c94b01be27bc0b580e10b5a050a070c14101c2254c1ea83d9020505ae06f89ef039627940a080e112a60f641ed816b1fda157c7f84103820627720b5c16b028203844a98ff282d7037c4f781cb13ca0504070895313d2266c4a580af0b0e16b42d489dd1306278425781ed02ca038c40893a90329050e4ee80931305038607080df13de1b040b589de81c3038406f89ef0d160e62070c0df13de009c00c80ab01c227842d783a281c3)) (q (ReplayFast.packedGroup 6 0x327eb6293e09487006c5214c5f83b6079c0764c57acf2091a626cc2d00fa05fa622c7c706ce0cba61ed40905d530b607580e903d1308639e87d2983f1f1c1b3832a981f0164122496da6ee25b25f9c50f09e92fbe27a851328212e863b385ee9733530439f85ee9703517c3e193f096a31dac2f74b07a016400c230900695d31d94b024ab1a89e500219ac33515612af6b2b90c0956f3f1c7e7845d1f912ac619e8c5695572aac2878511245d2aae914851324a12a8e2869092953714242858505255d2a5631484088e831d048598ee3082a42e23a0c741085a104c76c47419dae1084854473d8e821cf42f746678cce1f4a547d463150710d420e8eba94ff19842f74a7da89e1c2a521c02302a128b63c687990fa528a609587aa941f05745074a1781e6079cb334a138106033220dca130ea21d3c93e43138f8a1f4436d40c38186106c1898f1c8837104c20a8f248833106c7b984191ed9106e50b9267083649ca50bc419142d28669448f92883310642198f68942f10849324a15ad124022509d21f0e964872508d3292591283e0ad8ed4941b421c7a94a0b843633c4a5c83230cb617ba504c21b19e207a446982ea940f077c0ec81be940b06bc0d181e885fb0bf42f74a038f225b12500c10b005927fe5378a21023e28ca4fec8d70f4927de68d94e093df06344f788428afb1d942be49f18f821f3436f49ef80722074405936093d305fc0f449e7aa6e08424f2c39d2b11278e16982dd17ad0da6157836905652786301955893bf238c47e40d981b200ec9c8809693bb22fc29f40978076025a221c6550885276e16f82d517e5276616b8b8093af52e418145838eca160a4eac64d032e3e841d582a0830703fc0c6803903062064094499f80ea267a4e9c7d30f4a0eac1ce417982f205d401649d18c0e54a24e7c51b0ed10cd619a834318bd273648980ee81230244a7191c908aa46ca4e5c6070ad126c64d8826104c63eea4e0c363272526fe3f1949a937b14e42b6856f13771f4c4bd969893731814ada49b7822e1c2460849b5a98e051c27446ab8c561aaca8144f78a4a543a27ac9b509ea434428690ae89eb13d427b90b6936b433486b49b3810e07a24d8d10723be09a47a04581889e11343338580935f03ac49949ad83d205bc37147238e4605740ac90528e473bc40ad8ec88df71c8c4d686f90df61b3c36b87d2935b4ef439149ab866238e4136967c93531c049f649a383361b8a4d0c97b0811267ea1f803b2a452676279812693370e541ac4999849e08524cac52328b9040613a8100932300446224183913a23140c1498f8c0659fa4c6c02309d1262e64f8c2493130eac3f187630c51261e1f383e500224d62223d66d1202111c36f86430f0124363f0890c930b540c673498381fe13f4263496d92da052429f49818c120fea4bfc479236506660f68597033110360bb840c92bb019c2ac895c92fb1834b04497b80be38ea072c09301c925e6936846124f125deaa084510cce1eaa4bac0c9005925c605480a3117d25be3d086fd2b3e500a04cc0d5006a0264243496d8a7a339c39d830280030004004812692d31d843d349678b3e17040eb93f483e307c403493b528e5258e0248961821a147409b495f8dfa146ca0046298c525aaa007c00f15d1255e0078c4c824b003c0924955801e2a523b2c00f0ec91126007844892a7003c9ed494f801e2ac2223c00f088d252e007969a82df003c0b7412b801e04aa3c0c00f0f01252600795d68d2f003c34b401f801e007a4a3c00f1c0d25160078e4c9287003c5a84941801e533249fc00f1a1124ce0079382925b003c9f9491d801e4f4a480c00f160d236e007937891af003c9d248d3801e4c3a45fc00f262100b6007802c8bdf003c2f7467ba6a619ec94b8777252122ee01f88b98dda460a451c1e10fa516b62ec85ac8953140c254447d8b1611f205bc695016d072e1d881ca892b12548b84887893e2a6a126c24b049916963b085a4843b010c10e454782ea151a43fcced198121f601d89088bef18142fb48718fd24db2419c1f528dd20be0af8d7e9053057c6fa481382be391a408c15f1a0d1fee0af8e8a8f6b057c744477f82be37423bec15f1b551d560af8d4a8e5f057c74646c782be39ca360c15f1d0918760af8e8e8bb7003c15a85e9284d0e961d294be8b5b1784b0d456587ba4e6a241d66129e90ee61d88abc861b0cd4a4442598732437c87a82591dd905f68f880651ff105a60be859102d105f64bf848302fa17942ed85ad02fa0c340b487e3041e0834a0c85e9056a29fc156808d0cde18744c79171132226542b281630fbe127c1dc85872d251876105827a8bb716b41868169041e0834a0c820b04f6263c1bf89908b5b09240be820b0d8112562f482d105aa279a1dac58d07e50e063f1942c82fb16b40b44171911a0ed20b4c72f139612540be8171070229fc0be86c7014e05c410682ad0cde02342f489af128a26dc05782d703ea18740b4849f1db627020bec7d914fe02343aa897f03de176c4e0817d135e22dc4db4755870a25fa39cc7e726f51cbe24a89b28cf300f4a8d4495861a083433c84948d8f083424a46c19842454233cc7e91dfa120a32cc20b041a4e5a2f6c4e90a590e064d989cb070226ba2f5c7bf28a517a64cc85e3abd253941058c4b041a4e5c16481d90f86) (q (ReplayFast.packedGroup 6 0x540c120814d06c136aead983049937434477e9224953736ac54d4887a636221c64d92ad08e2407a1b2c31906ca07a2658d11129f644ea5f9c7910f0a30824d7c1dd135d2fbe0d7953c971348e40334b178f9a32c2576c5d528650cee033833b00ce2e2419e8acc868b459c1a28aed05a22c5a4d6c20b063a26b2288c7a1056513d65f784f50a222fca4cbc7e30e4d0d1616f899685ab0b545d44153a60a054c92e845b20050cee1a2833a957b0d049284ab7956e2af42328477215530fe157926b05652f7e0338b950aa22b325ddcfb70bce3c5a4f4d6530dfe043e089810f1dd20c0242cd3d506b118fe033863f10b1198e331845092ff0ea41de838d13d1199e3338fe912fe46ba333c66708e611d47fb4667a3b211dc7f9447f987e11fa16acbdf05be0b545eb46638cc6199a5dbcbb7177549f68749662a3f307dc8fc4bdf98520b445ef5027931e461a1a0c341159a409c5c6526b85260e72931c10b28a10b861708b97147e0b6c5bc42e1a4c60b4c1708bdea4c729d416a8a54a39f484c182433b86762bc28e1c59f02fd201e9c788069fdf14fc2a185150f82516222ccfef238611647fb51c388e2115c7f64fef9fde470c23291ce88b311648e4525da60a4002928d251245610449195251883a10a4910524d895612845e04d1b9a362e62610c3ad184149168418bb4987f30fca618ff6987f117461f511b8fb6121261fc4651fd12cd69e38c3f16692a1e543911a976b1cdc48f8e68811f150c29e8149011d0bbe17782f4970f2ed416c8b86a4871984b3152418cc20f5a0ddc1db037548e6b47919b0e96467a91bc92d059d45c63b19588a27b4fe44a14cc78bce331a812c5330a5e167c2744c658f9a0cba319c317297218ca5f8c5f904c63192573c2dd05a62fc45f6855115cd3f968c98fe508be463a4d7c1d70375036622c80d892df03a44d7439b89460e6a4abc51712dd252ea728956824b175c09246598cb2252a253c7df094d2f862cb8be08b5b179c2d6493f8bc624fa46dc5e311b51c1e38390249f9315ac28a85d708a2008c2ec84e68c7b086c7e4439b85b20e6a073c03f01cd129e31e84a6a1630e0c89e4be187062f8234bc20f0d2d18ce344895d0f0224043194ad986822b625bec2a51391296e52d8b7c847b4d2411e95ec9c87390c23490b09c8748f422a924485fb05d417e4dab8a0236aa54dca9b1c8544668b891189c6325747184dab8a0e36aa52eca5d246d169e29785330b4e13a291bcbad14920b5c5bf521f865657f44694e5b9cb6082c193521b855e484c150521986da0ab25f9c4f917e64aa28d5d1ab1fee51547f751aba43246ac23b91cea43311c423591b2a2b345648ca51179eb6098488b5171a2e2119c236922ca4270abc1b182b2a3e34ca41574ad997922eb41a18ad8a38b58dc48e4585a5fe09ea2c1c5850a2a160a0a1c3932726050a8c1d43d050145de20f9220a2e349149128473248145668ce8469231d434677e90d108de400289ac7010a8144be1c982a0a247117491c42fd82d20bf41bc5119a49e48a42349240a227444c23984751ab1444e75084771aa1443670084771a5d43860ba8c2ca1af3d5423b8f62a1a33bf491450cd82ea2472838c465225d3f0683884651f81304e0468313287a01da17ec29b05fa0dda24bc497182542beaa2827aa10f22fc2a04063814a028445f8c2d00c614fc08a891c9c632404718499f88ca267a840c96902fd41ce8398ebd08ba3b12839c47708be3e7a043c08705412fbea088bef283a13d281bc36f0555279669f89e49673072c59c5035aae2468c03b503182561f4a817d4911c4d409e1a1806697332e643e94f07843633c44e292f88733093487a8ef104aa4382126c399049a098412f8f06a04b0d9c18040898112113280cc7791f55404e1b38e20a01f5b14a8847ab8f921eaa804d547269d3fe67fc9009223e09947b9500984ce09c47794ff9a43a444c1348f529a131f1c6844ff19ee610747b44edf9fe210c476f4ff19eda107c9324fcfaa4a4d427d6d6351f593f2667894089f5b57fc4804f939cae540ca638404845f0f441174985930a05da7c5ccbf06ad060e27c81829e9b0de40ba89d706e9047608e80769e4b0eb4469802d03d2044c1974f1da49a09a488c4f11886a3cca4d5c9ab290d3c2e79d842123753c1623a846b1d0d201e40383610bdd0d06033834506822bd277ed691248211ac8034ee9875607a269dd0e31e6110ce01a8d3a884b490c2128433084e48aa212cf55084a3d82533d32714cd3b8622b90329dbf105c7b44edb917e234c7474cb9997205da747c6230e893a363f087a69d173bb421390f69d133bb487c841521ed2c860209050961317fc774433596420cd45848b0e866b0cd4aa64e8582b605747674e73abe2078c24c4e5b8e7a0caa726c1e30cfe0b3a723d3c1265538ee39e832e9c73312c4a841f983f24cd2718c66d0bdd381e6bf82769beb18043029615228d2d4630487892d511d9e1bd876716a1377630496c69ba314bc9b88afa9b572a6c86b4d7f8c4e0baa6bbd6c50e0214ba6a5c2c704ed350e31283609a7f0eac3e98ba1a6fe2e8268dc7cf03ca150a684c66d12a5341e6838f8508463ea2683c42b08624a7a676ccc11eaa108c7ad4cc1885610c49124cb18f8e19b439e476d8eda5432650c7e10db513b630684ed0e55) (ReplayFast.packedGroup 6 0x19c2ac874915ee2aec5728b01090a2882252d3f327aa1a1443084a4936b2fcc1a944a58c0e191c3118625150a1f8c13a93e3094a4f3442b93da894b0d4c1d68ce7136a482429484a52a414fce9f993d527ef2ffcaf94973ad1655144b98c20a7cb27249f253f383564fcc42c40c7ac92031c0658406a7e74f549f6c4bb2b5a312a430c3af12ba1a3434287e30976312c35780cb046a24fc46b8a030f522e642d08860a7cb476c30b85d52aa94eee9dd8f30a2a7441c8a9824f1e814f8e3f189bf0ec2076c7d053db83b61702792c01f1e492db65b68ac2a447069c91153d984aa092c77d53d3964e0f5a9e6c607278f1e143c896a8a78359cc299507d98420d4a6b6d07d1cd11bce4d891451ada3c0a206c9910de610329dec3a9069a0bac13d45db8bb60b22163c2c712854ed68ed9502a15f0d3485745a794ce169a9d4c26f04c63bd29d3c9dd16594d1e0ff80ed017a4d1a9d2cc4b098612ea4dac5e1052226d29bed37d25554e76ad78358a73743dc8d882691e614ae609792b89def310c77b8c26833f067c9c35391814602a4016538f862e55aa9c4d36b270b2f9c083810918594e0e1a9865118411376154816900c22474318805709ba003a9bfc057267255129bed28508423e029bcd2f9063a57828edc9c90c2e236c8ed82c8873f0e7c5e85363846209ea9b0d0e91c760d4a9acc27b06b14d1e8948242a5cf56f487e91cd04d23cda4bad1eb026e234c085832e8b1310ac2c441ab835625d42148ac5886a3df24bac1ab253a10ac7d348a38ab21534562449786320c6c97388a303d1072e0e584972a111ac635887d2818b03144ba531f8cb65a2c3e9531b80b2126a144c6f10c064d44a78898e82f705ec14453198c7a003a689d571085610a4689448f9b96123a988d3030a8106ae2188423085e3e0a0cfc1ab033e07a28f5c0132a311ac631e86b08e0b1e2c38291eaa61f12ac2568a4ea237188c9044bdba24a456c1278f7c91d718644754afd80ce2d2c5378bdb1886446c61745498a92155c57e52e783d20dc46d54bd191a60cba5e7c5f70c0617e495944a997a22f3a252c4a509514abe3e0930e895312a495784ef25cd4c3e3e387cd17313d3608a93e298a71efc2e048f198a60c0447884de98a70de47a681df11e2314a5b6cb6d16dd4c0e3e387cd0f9e2e62087c10f06054b6e31485eea517117c23b92d0a4eb06bc0d1915484e30994138913ea4d32e2c59b837f17194966a7395d925161084959524588d2115c92c4d4381aa5aca19bc067184e0cdc60449c7938e4b6c6a1522d91ae1e9a914c97b03d22684062802ca0071f8451449b3810626ca6a1c9c7200519b632a946c8483090413f866d1a85214e20284070bbe214a8ffd1ff1d8610a475c51ff885610d48104d438482350a3d7c4750f5d090613b824123b31b2c36987e723fe12e2514c95d1451459e7b2842b245d448e0959364891f123c0f4509986de459a803d25b24d2117493a4b5581164912555c1b52931295e52b8a6895472aac8448aa321310ee686b8eb4867b0ee45aa8abf067a2d6a52eca5d200e11d423b924ea00f402c2399006976747645d984732245488e096819b12f600b28ecd22d249e116c91e424184ee19b41208d42a2231c7c39085ee9a87350c91584351ea9350e2148ced88563d825d9d22908c2488a5d7c07d01552976916922908f24002353cbb314390906120860b0fce25740cb8cd70c9a505c480862307ca4cbc45786a700260abc15989d586d627524ecc9d9175d0906120866d87920d021b0d2bb23b1090667684b329aa0d8497183c9165a09041269111252e19b42a98a5c86c31f9c9bd836119da12cc1e494d51a864b8e98491769a874c0c8bb8e2710ce54f4ad8436199da335c0cb86cf0fce25743268361165a18943118d432b8214f468d81d70ada17021b0cced0d9e065c66b864d282e188c353862529aa4b8c1b046a78fce4e5c35382cf052607642e092bb0b3e1dba1b0c3c9049a442c94b8361176601a47aa530394b64a5a971c64d282e0f246a181e32656535412692e2a26b090412649539a8617bc4a99134929b5b144a6510ba216294289ec6a522790a7614e80aaa5c7452494b52db853617ba96ac48f019945de1b091771ea92ece56982d7159519b65d982d717090a76040829d0cd94b3e12f826b1df54ae60968942a55b182ca5a52a9ad46059a953d5250429390e721922d2d2a4892951c01d1e2d4a3e9479198a52f3cb494ac42b231d4a467ad8159211d4a3e2d193aca51304cc92ec74f00cd47662cf93dc9dd3183c77451c99d66003479c50638c223ba46ed4e859d0a418a8d7d19b086a3cb28cac45b2391459e334876ea2232944524ca490aae28725e4cbc90aaa154c5704bc997922bea5b6c55116d93de6a6a864e9caf185c72b4bc98ab22f22629d5b306050e6621a8f7884b3189424e4253a1fa3cdc1329194849b09641cc824d04a5035e06b8c5323291c7638e90890a1648ba868cfa10bdd42ae3059414a03f1cf41964e57aa96101472b862d0659400ea4b85ee9fef181ca0b47458fa618a43a24fe980360074b3d897a9e2f006c0bf92f89dfb1cf4194471d8a0e142484c4717ab660c1a2e5c71d0b961c5a1a5c87506952c7628c8b1c9dd314841f24b1da6724c2c29e853f0c5e54ba1b0c42b08223d5a120cb1d047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabca2293b10416535402581ff096a03b4332907312821f4c08c84d709aa16e42688860a68f0d4c25a8cb91659169e2998a05117e169a99bd279086a3dc284cd4b921321f4a98ccd5102b22ada989c5fb0be6477a981d0e716591e9e3e187c90f4d43969ec90e4a5bb02ec06f4f4b8bfe51acace48019e96200296dc7630fc61e9a967c62908154a4e21584291dfd47ce7ea82611aa141ce05d91f29aa341cc6a84eb99d724e6a719d5031c65381e70382808e8b1e143c887449beb37d49db4cf399e64cda945c20b00c200b2840d6232bf10a161429080a4cf19943e95237835653f425c51f9969253f4af951f588e60812817d02f0971344e6898c2d035515ce02b816704f502262b98088a3cf4a2c23292929deb3bd421a9126945b01cc157499fa3fe52b4aaf899f1459476e8ed9021209211cc82251dba3b64ac423a92eea3b711e423b92aa8e2717d438951bd9e7a107c8de51a7a426566c90d5117886a4c4a7f8cff1086a438e20f9266a10f2474076501d85360ab252ac1b517cd278e4f18a549ef726a4aea84e89e0b44cc1aa4d3b9a76438c77a824b1e113b1e06a901c9d734ea4adf4d519f0a3dec2328eb89a93008c268908692db339c4b649d78462312a233cf051aa2119c6a4498d931a1142252c4a513ad2afe763865f2a86113a2b8c65b25b5052e3e68177065e052c2b84a1b94362afa5e2cbc514d50cf60c6833ca02708e41a9425384a64b3c88b4d098d160e5c3cf80d09a0b4ee41ac4c4d8c7a091a534c91f03950bf601182fd0541287e51182d1143d278e4f1914894ab28fc53482d114a92f1e6828066978b309416b8bd8977b098c1378ec894270b145094bb990f250d409d8c8293471c7c3c287912631095e0f089a2800f095c0034bada9aa59924d3c7e3134d1c162f19236837f1efc0df465d8cba1c121c7c0a723f10a161c78284824b178c0924a01841e280253fc20d14fd2dfe0758c4c8d8707b43614b518f9a34222c1c7650b05282e3ca8b509413082c50449e7841e282a37dc6090df5268e0ea89a283e312c40f84977810225da4aac16912a908f611e954a837f1f24809412f8076279a096c12f025a00b20b6c1bf02da05cc274439b96fe2ee45e28bc7177a0e6c5d6517182b6057476e45af8fc616842d7512b8462552a496c92d0599438627d96749e4b3c9403350af8f824c0a837c3292b4d3e264d5941504990ca63a7875125c10c9e19483271e9b1f0499f4f2597ae0d0c5724d05968a0d0c55d4cfdab660bfa61ec63b1f4d10be21784311ee51c1e939874b24ed103e96e874b25b10f2e3839629187903461ac807301a2183c1f283cb164e2abc1eb43cb81a22c9c1eb80730c1e22bc0098a8507ca244c13a895d274a16a43f183cb081d17de7679077084241ba068c35901a209ea161c53d0a7e1f04acb40d1ab5e01cc10d891317fe019c2fb8559086a28845728b011fea10c406882c2909300cc4244bcfa8c201ca163c233058d2d5611989428f53250c123476d96a601ca2fbcf410e963cf22edc10d13b90e7e34b83770f8e0e7a2a4cbcf0bee44ac2fa91268937031424d453196aa0aaa27ac54900cd137637584ca894b0eac17f448f852a176a242d5410555103e8b887a887971a14346878d20f901ce0398b4918d601ccaf942f387564382039c073094a06ac039c07305e623fc20786070552317c1d1c78d0f325aa2179c07327a6103c704816900e6181c298864f0c8e189431182f30142029407580e91e4a0d4a179ca850c0e191c3118c5f2412030e3f1945880e7103c03982f3055207f41d494452762385c9ba82a51c120ec40678485268e44a493e91511342496433880c30c061bc410a883f10be0b9415b83a3079512169ba93b103fa0dce89493bc85e74f54039c35909ba0a9424782a9081e1214124827b25fe0d4c1848a8f018601cc33886f1019e49f492c8bcf042a20ec421884d01ea202c04a8181073a0d6c3b6837305e6563483f84f523ea10548f3448f86b2137420782a9091d33e601a806e95fb4f94aa244dd86b2103c26e80e901d60294050848522524e740b4827b141209ec05381692c8a0d4c0e58237219928b627a843512e710ac94944dd86b20d4c516849599ce29e2242c485081e0d4c673857f16591216342868d090a0a943c6879927ca25cc105827b092912161ac8afd090a103c155827b09ba4dfa57ec359054e28b6207848f84f603c430b44858d1a103c05f91db054e5632207c48f15fa181c2428b270c8e2a143128623081e28b41eb4b4999f210ac5a44ab596022ad45104cf99e62107c8d34afd891e2c9c6e3848f0c0e191c2428623150a26d63d1879927b628b2298c2752829123e24781aa89eb3e247ce84131ef5123eaf98cf905c212ec4da8cc72252121467e95f319f219bc13d8651043633c49ef8bff071a0ef41ca834d277a091c0ee81df1322127432f848f1e9a14c427a8afc99fb33f46824f9382ee3e4a682ccf905c257ca67eccf9215e4fda67cd3d1090926d624282a50d1a1a141cb878d0f3212ec4e4895d2be64e0c0c54973ad1625cc610827b06a1103eab889b5081e109c67e49b5aae233e46824485a7e61214252c6070c8e189425c4485a7e6193c24284a527e5218629493c109d112965938dc6890b218434293f327aa181c4ae866f150a26d42c884a51b1e) (ReplayFast.packedGroup 6 0x5274071482b836a4e22404d33906a9095e0748257185910669ea94d5083201cc20681fd07520efc1ca86e303be078c0608809013e40bc6894809872a0ea40fe86e30f62264406080bf075253540679073055e037c54a866b0c92267a20ccbc90a46376a206c8bd105620241d48045276207f4a228e1701da4dd4024801329aa033c15982af01be41cc1aa83bf071a39a42ef85e70c921064206899e917b20ac1d4804526ea004c031819321d2037a415d4d5009201ca404c0450092535405d47ab87521c9c03140bb80e602ea09bc017005204da3d4c3a9075a0ce23abc657051d02de16c945b016d162e73f8cdb1a89158e3018605245d0a661578c0305320e7225ed18f21ea46648cf850d0409126e69a84751c450ed66388bed18c631ec1da8b58812b00ec404809488fb47c423f44398f861eaa189d4d514a21f9c36d869129aa5344b4e8b15147a1b7452284b3148e126c52583130f52294c21c8a4d12ce292221cc7d5074e16dc24f84390b164cf43ab88bd118223bc46a873528e211f42b18a4102c228c425e88d903f626ea3d4d4d512ba2524524449ba9aa14d488540258c0e009432f86270bde021404580230036004c36986cb0da2511c3d4870118424dfc24d88e6900b189482347998dae193a3b6c59f099a259c2e087c72b8d1d6e3e9831b09bd1abe3808b9909d119eeaa2931b048d19c634580728ccb0ffc2a1465d885210ac3ad42d18cba15642a78c7f17960b44600465d8d4e2b9c50f437786ee3cf22a4d18b1e5609a4879454798f215162ac8afa86c30d8412344d78a66197429744d5a9322aaca29439f873e107421a8f9489a3445c26a8efe88330c7c93343a398961abc415439fa58a107c7dd438faa063e4a1bbc15920ed027e0d99388810f037c1a9406380c6535404f953f00e6021a05dc3950565021e043809f276251141bb81fd03d202ec9ba94d5164e037a1bbc09f010e0ddc9aa80bb03ee208ca6a82b3055e0e443cc4377813e018c04387b106a609d4a6a8cd1164e486c1b2409f810e027c07741198b521eb204fc06329aa1db404382b300c6027c09a839506a6021c9d8944503ee385c21b827b063e08e42a2409f810e4ec4a2281ff03d202f466880f109d60924a6a827b055e41cc33286172652027c10487e30b720462104c7d3063e588208cc549019e037450c867124b22a3c3788215040a210c41f937d101623e43bb80970cf60824652409fa88a1342043c063014e021c1bb8045100a09d404f960302320cbc3e08fd286ef018c04f8087014e09ec09a8045100a27140ff93d507963f4cb2c86170f7e0ddc0e58418813f021c0b48063008a03a4075938904ae07a404f88d302334f541a94109883e10d495b408780c606cc9c48087077e3f4a043c1b326ce4dac08482a3026a07fc7e996590f7e58ba031c08700c6135a043c0630566018c9ea8119287a07fc08c94d5164e386c031816904ea029403982ad06a6021c4e280f3274202f41cf9566810f028405288d3079607fc0748c2d010e0bcc1b6891d02ee15ccb1b4087810e36ac63284c280c70e3c08c94d500c6181c1d14063871e046403182af072653540ff8cd10fc603b405d90730542175cb54438f8232018c07794d511fe0e3c0fe937501da2c9c96e438f8232018c07788ff29aa0abc2a39355101e0e3c05d8799964e0a822a3c11900c603bc47f8275073a0d4c909836582ee29e2031c119079607fc3cc827505464f3c05380a1014a0234a6a85e52c720d941df8e09071a4ee46ed88bf0b622cb403189bd26e2151c6e848bf81d207fc297859f14ce26a445f8b7e86cb535408c82750bca07fc05380a1014a0d4c4698365073a240c95d89bf26062dfa2a3cc2f188e310c5a58c190ce61f5ca574365879607fc05080a511a60a8c13a8c450a8e24744a0963706ca05dc2b94799a87a0462383cc930ab22c6a1e5c1ff018212d4079411982320f2c077458596d222ba1e5c0a70796046448143cb87964f542c2870687971c1c08c827b25fe0c5c0fe93a307951c1e3cc811927aa019c4e28fd30f7e0ddc0e5842f0e0d1e6608c89c505461e641a6839d06f61efc7e9479982321e369dc83528d63183c039462f9dfe056482c4545ac4e150c5964373862e043a08cc11906e6135e0ff94d500e6244c991946110460aac009866105422e8c25fc763134d0dce08c84b503fe535415480732762208c13d94610a9612fca6a8e0906e512fe10594d500e6183c152835325fe08e418f8767073a1e643c686850d61046613d811900c218c46a643cb877e0f2a08cc119069a07f413d84bf27624dd407682b325f241cc1df9620897f04649ea80e902320d340fe827b071a33f426b8613097e07f405080a5014e09ec1058ddb0a8a007497c8f170b3e15bc9d3454581d2082c48e8247289e299c317853d165912fe151820b046612fca2f893f123a1f3453e44d7823207f41a6838d014a029c13d94a7115e175426b8247003a544c78b44d785460284052827b0416517c3e6948514f1135620f912c82eb46f420e8f1082330464053827b01d603a410583532c264d8c11b8c2d123a513c0ba84d5073a072c15680870bae59da26ac27b096a185c1a99613063e151495d8b2c897f1f2425f4119856616149a3944504f6046425a861709a33fbc53c411984f60d4c18f9363268e)) (q (ReplayFast.packedGroup 6 0x110a415c1e510550cfe0f9833e98cb00546a449a38416268a509c025200525be0f2896e9267079449947618fc61d8245fc7e7117d13663e684d88ccb1cfc332405980b2284a0dfc7cb037d1ac634486b085fb535417e492d848a178410585d5125a08fa631c3fb26c118ce18d8632935b0eb44d64c47875a4de24bfc39512fd31161248f8892eb01149114137826e25d2609c1e518252fce0f29388962705a4916427184e23c7255ec60d17e528a6a6a82b305fa0aaa3b0c7611625271e3228643138d0656322868b07560e4c0ca8a29203a287a370c6e1004a1b7a511c2790f1926feb4e895d0fc21e9438f894e8d87058c36149b3808a06cc5d7469780921474a1a43f5a9aa0a944e48950873707ac0f681ef14450bf633082fd0d1e1ac41eb8281054e03c40ff80ed017a44a42048ba3054a4f5455e42fd8cc207fc153882318be51144d982a101da4ec407882a507ea19bc2c8868d137e4aec3b1940307ca01cc17e813500950bf65f183e5017a4f540ff820d12821a5c68e82fd1c0e4dc44d3839a982b018c1a74a5194a209da267c4cf14fd29265248b9a980319845d6c3d705011d06358868e87eb0fd41068741054e317c3404741a4820fd63068661054e03bc62f8bad050226ac1fa92430f0a1e442c883e5038a04d43e98c010e82582c5664c0199a25a2a1facbad05020a9415393b1288a1834330868f054e1834330820d0e3e268c1fa8705817e1c125d6c60d0cc208340398bad2cc60f944d19358976b009430395f7004a181cb5283af2d764e94167862303b22ed25fac0250c9d2fb62a0853f0c5a10225f4c91300e52f2e01a803f1db92f26159912f055d2ed63f192090b852da6275937109cf54cc2b585e720fe139c758944e8c73109c5e590b68b1f53b49988638884f163c305842716d2107c773458f976a3b9a221c46500ea5674221865508ca25242c78f4a884f3b9c83d8be91fa203540188bc921ba1acc5f690b717ea419c82e8099084e105486190cb2a6a42f25fac4770bfa40225f6cee717da107c85e4beda0f62f2486e8be91fa23b9c82e80992186132421890ca97d32f2c85b80471dce4c545da4bcb88563b9a5e4cee7004a2ed621a90da96ff122cabb4b69a17a2d663128646968f4aec10080d096371b4c63549eb8cbe15ac7db89eb0046139c90085d90f2e1b54a944b0f88ca4b1a059c7e701652ba63038a850c8e446c8944ae7804a06aa55fc21b19e254f402c805d1409121639b848493cf4d244f3954a951f078c1958c0e84b357dc12c864694db11cc8ca4a3d81461ec2354c6a914791926a0a86491df9256ea9e948290635544aad895a83cb07943e281db0f9e17049f580670a8229b2403d56105411e364f194d517511a063068681278d1b464b684e48d971f9ca1c43c58fca0f12331c06305010f160fe83c4821f52e408746398076558a2b0c5df0baa2fcc57644d98f820c6c25244478dd618e2168cc25168e0dfc60a42c38fce17140ed81d728fa4ee44ae82c30d121a2c3419311215e201c7d882d10b62133c3c084470c621582168c4d90ada15c2161c0250fce50e49dc94d50dc21a84351840505860b440ba42c3804a257422386e10bc2338c351840502e900963698b1b0f1a009206bc83129bd0096161864315ce1b4c36886cb0c0e257434184470e0252e4b6280d70cf62cb49578ae9161e2a3c331802504ed19ee890852881af2d6406b82c31636190c36986cb0cf62afc13b467b8c8609dc02b93fb0cf52d6634180d71b961b2c3688ae70da60b0c4ae84472d8a52e43808b1b0c86181c957895315d2198caf881d7004a312c70340d795ce1b2c36886d30586257422387010d06181c5ac86070da60b0c321868b0d961b44a6a93b916364aa45b48913115e004413b824727de035ca3e85c514ae0764a2382a51dbd2da636982c30c861b2c95484b896b34abc547853c96372c6c1618ae70da61b44365860712ba1a0c223873d2972565c1954b1b92ba1b2c1618ae70da61b4430382750d06111c39e94b92b2e0cba587d2af0a7915867c582408587476436986d10b8a244c0eb93b915ce3fdc2b087c7058632fc1ab833901ad0b0e7fb86d329aa47f45b28fb105862c3c126910a961f1b4c6824ae78da61b440ed85c4951f18949548e7312a5269e4d5862704990fd63468169203e0aac4d38bb50e6e4ddc1fa49a799760d04346868b0c9e269c5478bf52d05269e45783e500260054ac494030ec6594c4d34a8f85aa3f92540c14f15f9063e282818f000929f632794170481294e15182cc868f055c1d9834694a3189cb5d4a4d8ad61cda524cb37070a2e32520cb99259d28f63af911c935f2bec0338343184d25c60b48971135d28c63d38ca087b30b1415640e18f8203820f0c3f10aaa0f620ddc1e10375287e3c987872d8a43424dec64b1d1926ee1ac8240935301a4522499f8bfe4a9a0f8ca8117d231bc63681f1161d259e2da85b3192d225644a83e0929300eca9c934091df1fa4a1744978b7614ca087c497021d1a063f086090f0a1a043658a0321a1239e9bb94cf22d92366625930891ab57ec0bb48bf89664cb245ed0e522992056aaf8d51083e10ac93f8465202d16fe2df85c10fce12ea39cc73909750eee2928dda867f0b7c19f83ba8db312cc36c41f1815e1a5416d81f081c7440444688151182) (q (ReplayFast.packedGroup 6 0xbc17985ff051e11740008015008a42cc9a8884110ea20ec4268f830dfe1a64b29835b06124f9c8ba836324be016c9158265068e46c202dc001051e1174026802f05e617fc0048457253a00549a8883b109a0d6c9f3917506da0c244238f832ae2304418c915d049e01440818229250e0ad48fb904c809b0a3c22e800100b64acc22b929d2ae20024037804d21664e1427b404d80de0bcc2ff828f08ba00047c1803526a2210c401805b2566115c94e8009009a17fc7c1803526a2210c40e815918aa03fc9528517013e033c75c877a809b0a3c22e80011f06016c9598457253a55c400482f30bfe13ac0ac84f3254a027c06780eb01d238b475c944f22ba33e4105804d1239027eab8934d1c7e16ec5d7853b083e4a1a037c2f30bfe0a3c22e80011f0600d49a8805b001206d485991b125663e0c421881d00de13ac0c0826102b213cc99992a501ee168c730406f830209c202dc28f08ba0004179805b21663e0c285806f03024f2c421881d04e101be147845d05e6000402d90b30a163e0c2ff89171086207403780cf1d7205643bd406f851e1174000805b05e6002422b929d21663e0c04f891710762134055807100fe45d43ab835b1086207438695710a5e4d7c07e91ef0b5a54ac297934d0b7640940378bae813f245c41d884d015601c403f91750eae0d6c421881d2ae217fc2dd8baf03824d7c95280fd23de1394a95806f8a76339a02dc28f08ba115c000929d00120bcc2ff9571036a4e14a878519254a1bac2758f83006a3ae410a884112224d6c04f925e80030a3c22b800925ee000497082f30bfe529c2918515218e25cc96b400180120bcc2ff800125ee2d34a5384270a2a4bac97b8fbb02b213cc07f94ff25ee26c2000c06f05e617fc004828f0caa016c0e98917107e23e406d80010ced036e285835f01b622ec18340db8ee61dd42858917108620740aa883b01ea00fc3a787470e1e036c117435f883e529c28a92bc81b73e4468a8d11060e186c30f88f310e60bd2000c2f3001201bc02d81d302ea142c48b8843103a210448885ff0ce61aec35a871b131e1ba4373800102b20c1a000c155007e000409380fb060e0984219841f01a6036c7358e67277d0c1e7d78f4f0a2a1b42138c1590009074e09c82f280b701bc1798047001217fc99794a70baa14540e980570816013400d805b00be25cc7498faf22c628140ac824f0156033c21941d38012529c28a932f0bb201bc02392f705e617fc147933902723a4c7d7815903a6033c331930b1c5a458a0e9c1590a16245c41d8843109a20749af800501ee03f40c0921101560c1c03f835b27ce45f209cc5ff12e501be17985ff001201bc0e9932f294e17642758515219e3b8c1388535267204e4375883b118a53ec263908501ee0c0a138d32f0baa361c63c41d3801201bc771800900de33da09cc03510360852037c04702710026147846105e6115c96c845d2556119482280471d3a17fc00483eb25e23ecc04f897927961de4420891118e225849724009851e117423092ab08ca4114a53828f08c21194822845d25560024a6e92f0801313ac147846121a62c3c147846121a60a3c23082f3007e01bc2ff85d3242a3ecc0e9800900a2014ca7f9165257e09249d7827083a70a3c23082f308ae11948228fb300de1174955804703a617fc1af803f1d363a7c32a82150866210c420881d1222001438d85cb03021ba43738749015601fc8bf899f1aba1a5416d931c86bf033c63691d680df0bcc147846508c241143bc8773122e210c40e81551032002c00480fb01fa2c3c0378fb283a709848eb406f922e210c401883b109a49e401f8e9b1d3e0a8c8bf8d5d0eae475c15c835f04c221ec03780db03a52c3e0ac8fb290334d7c7d942f385e60a3c230913e8ba703f437685d285e70a3c22e82f3224d18be0ee81d703c656cc18c93fd05fd0bce1478457226e3bfc14784651fba011c17981398a4607940da938502710bce147905908ca3f7497b8b0f0baa17648a28db50c5e142c20f912d294e145489d80ff05e64d7c40c8c79118a14d465842f3a5ee4514a53851522761bac07f850b1b6a00cc63c85352672131c466881f02460604181830127020bcc9a64c79808e1614202805f00b628141e5953c961f11949978fdc851f0a3c8198479259a19bc8f38b0f0a4601241f5944128ba4b4c2f891311f3a49b43bc93cb1082244463894f7259531c62789674961f19bc147903323ce11e496690bf226217fc58792cb0a2a3e740ac81cd25a6142c57d4b0f879e148496989738382245a147cf9d051e25ca3bdc00108650a3e58792c7051e42fc89894a70a3a4b2c29192cd0a4e4b4c7ce8e7b006a027c936821929e21dea147d131294e0a3c63892cd030231e4a6e92d298f313ac3bb89171086210440e8911000a15642e54c7183024bdc28a81b925a64b2c9368779088244c2147d1311f3a17fca5384eb02b20a3c06791c718db09845f5c433001227da147c15929ba4b4c02380ab00e201fc48b892922f220ec42192cb0cae213440e828f26be0d6c07e939324092c3e5f5849f161e31b4a534b41968228da637c515294d07064208911108600fc37581c1088d31b622b8beb08da4b3497b92d30a2a4b2c3758523217e13ac898803f1ea12c3e58784711dc12c3e587903c904f4e8441344438bfe) (ReplayFast.packedGroup 6 0x54fc734818919ba34042328d16831301dc0ac8d611a42362c04c8d7a823b00844898c1281b30ebc1d4807700420eac0f381db29aa317c1fb834503ca02842eb82a1013721fc03b8cf1075e53ac2ac87a9170a0adc78c4077a9f254046f14021a3da55c41d583af004201dc08e809b1aaa117c06c8e7a823b026c08e8077004255c41d583af1a5e117c06c8dee823b026c62f8021075e0ea4159802517fd036673482aa80ef008408e807701b2376404d8d55075e0eac7348e7b1c6e0ea443f8db52b0225240c082d081b3026c62f83af07520884159409b811a0d7a03bc11d0042370c1d783ab1cd237bcab8807703ca34bc01e80750312060404d880b108655c443f80d88313379c1d583a905a101de6f383ab07520b440dd808d00ed047608e828300422dd403b411d850600840f282aa8043008408e8189043908860128830843b0ebc03b808d18be0ea45e24189823a00841258077011a317cab8845f19e20eb41d783a9043a181c0c48221004a2594185849b2b0a387a0c4c08d03120872110c077011a0874ab8846b08ea088481a8c810f4623fa110c60704423854ac38e108443181c3e887c5075a12940118c8311ce1e8c1c1421daae20eac1d78a3b0b150476010824b023a01dcab8808d08d644346f986d3043904760108d692ae23654117883681b30a1c6ca4021849655c40f280d91a5e00f46ca887f0c0a0854421880b0042380415280251b860874ab4867903da047210ed57108ea117c6fc8def0f46274208ed5710846092c06c80211c020a946e181e51a5e55c46ca860510fe00f410a8843101619e40c080252b4637841be83ab07520e7408e835d00e61e7c25e4021aae2092c06c8d950c0a21fc0f28d2f007a085441f88f902360eac1d783a908ee00846e18e691bde2524a7783108043181401e82151086226449d8477107e23e4405883b109a55a4010867881b3079462f9571075e0ea406c8587043a2f1488986d308cd087606c858703ca317cad19571075a0ebc1d48965044211d48898073043908860f28c5f07520ebc418421d99e2088469940d990fe0794ab883ab075e08743598025055e0a0c734858b01b23564692966b2b1508760f28c5f075e0ea45ff40d990fe55c41d783a901b20a9408e8db11baa1814ab480250d3d04761d583a919c10366ab880d910fe07941d583af075237d408e81b7073a0abc3b88e69043a36e46d3831100ea23f4405818519d1087610284eb28b904763e583ab0fa21f143e783af0752274c6d8818112920abc7348e7681b321fc0f2957119e20eac1d78a61023a00f41b68db1043a181441d8843107e213444e880b11f20e241ed8ea11c3237547348e7701b2301474343db87560ea4152879f1baa0e740c086788713182488991a30f3e0e0e012952886db55c408e887f075a0ea423a836d040a36621b6c5012ae10d8e2808204849736d46fe8cf104360ebc1d4824b2a02288a08ec11d06bf079403b402183da11dc9a78fe72a2a19e433e85950fae0084a3f94d686bb33c418583ad075e0ea45e98c07016e30321a3d0bb031a40b2189cce30d6d0c1e7da843525dd048e0c68fb480db4d74091406b80d601b451242f7872e0d62179c6d70d9e3772178c7a1130109c63bc8270857f0c4c52742b988ca4d4a138c35d04e10a3e0d780810ad654cc273907f0bce169a138c38926dd099607f8cf2845f1424ab841d394b64cac1ed4189804a01ca0c2c031154105569268bb682432f2c82b80331df5040e5098645143e2c4a07dc09f20ee00946b48ae8813f10d4767406580b611e4032809f039a4afa04fc04d00b611c403284790992073496c406580b6013423c84710206019404f80fb169a4afa07dc4c9169a4b62032c471009a01947d384c91f21019607d8479009a142c0ac812109924afc95e856b0a2a0194896412188e211e402692d925ae15ac28a913700cb2f8c69580fd00c9040e97084c9258903ee27f80ff08e201340ac8d2b226e1324896409fa18e132485c405b9fba013404f903d08da411402d904301b73f2428a83ed002600545dd405b813e40f4236904500b6036c09c8fcc81b7027c81e846d169a411206bc5ff0dea233204fc04d099201be815841f1d850136147845d08ca0004810800905e617fc32a804d169a3f32026c04d00b70734825404d922e070441d88432086227440e85151d864d7c00580fd1ffa2f8c2ae84450902107c4c3902a8003013401782f3051e117400080452166016c959806f24be17fc9a8883f11f2195449a877910822444421881d1f06142c0ac800502aa06149ad85cb03121ba437387491f06395472885ff23623ae435a877b01a64efa037c04d005e0bcc2ff828f08ba000402290b326a2210c40e805b25663e0c72a8e5108c20df415191b11d7245d46ae82b90a164d7c0ac800502aa03ec3bd81ed01ad016e02680a5051e117417980090002013400a802f008a42cc7c185ff0caa4d4441d8843109a03d440e805b23de03f4037810302b204840c0809f22ea01e415f95e724bd027e7c185ff26a2210c40e91ef01fa040c15180db013d040e275815918a9036e92f91ef01fa3e0c06d92a502b2267206dcf831cc215bc0ac8121070656ec582409f96860bc495285171832047c579406fa3de0d6c17b93e70dee45d495285171cc20a8c48f405b809a)))) (q (q (ReplayFast.packedGroup 6 0x9ec8a443798fce244c40982a70efe13143be8043121220ec44e8d830d8e0de4abb44c5898a3ab44458d5f054e377c6de861d098a3ab44458d5f1c06244c72e8d1f04c210541438e6f10762dfc44e8d831d05222e4838e831a3e247c72e888b1a3e1314756861d2406122c00d8e27085a3aaa48fc9071d0618742648e6f083e347a483c4c51d5a16cc48f8e5d16a6518431c84eb1b7a31d42318ea71f623a6460b80e7118e38f445582a5120d247e22f8c74920f360c6ef44c5898a36f2445c4151cdd13162628e5d0856347a21ec45d08791c0e1308214898b347c01a85ff0e06357ca1e8eab04d2554c30e943d1d5616dc2d985b5113a23142108e6f09923a0ca538655087a1114275846100163a9c26285151d311c0e68f8703083e39ba381cd1f0c3a132474180991c0515be03e856f0cf2574c381456f8b4615bca9e867c8f571ddc281898e8ea73d8c7ad84711d691b96a6a891300e62942270c6e509c11ab6ab282ae8cbb1f9c36d43998cba0e62261c81518e90e661cc841f083a3e0a1ccc399250d129e349840687e32a1c1f882b50475111e03982b28763338c370437f8d26389a19fc4b30d46111a11dc3cb06fe08ec1d88afb0fbe0cfc4458907094e30e21d8d4d518850dfe5c981e58b2a08ec1d8837d03ca203c5a5837f18310fde06e8c74876308ec2ca83b107ee0d4c261821b0619130e05f84c31a960b221fbd4d507ee08c426186ad26c61d4c031430d95f6019c1868c088bd3536457d423b8476165657d855917f9151e3eb94a88477151c05f81fd0bd203b411d8b8105461ee211dc1fd017e03b405080a5101e38243d583550476234c48e85950b62376a47ed4d500c6193a3a3c0bf0c2e4f94261920b05261d1c57748f38ec613da478c33115b244ac19b47a98fc21ea2475c79f02d21a021a3c3472581235e11c823711ae08220c1d24f2492402c91e8183212d1c563a6871482473b940918ec491cf3cb487a919f006a180c5468215232e21049bb8911204d22eeb068ac88043008460a462f804218ba179c02105e50a3e010828e90ff00844d9471780421c5a43dc02113d521ce0108b688cc70084331468180421a02429c02115d120c60108a1e9037008452042578042095a031c02100c51abe01086ae8eb700843ad481980424b3a087c021021d0e8e01083a284130084104474580421d12401c02121311fe60108e068ae300842b847d380423dea3e8c02112e9067e010819e8f9f008447847cb80424c7a3e2c02112a51ea6010900e8ef700844a64775804249d23b9c02114091d9e01092288eaf00846d5474980424a8a3a3c0211fd11c6e0108a668e1f008455847038042328a319c0210c6513b601084ec8e0300845cc46fb8042282a37bc0211aed1bd60108ddc8dd3008464f46e7804235fa371c02118591b460108a948d77008450146b780424be235ac0210df51a7e01089a08d2700844bd4629804218a226fc02109bd19f601091548cb7008432d46798042480230fc0212411186e0108cd28bc7008471045d380425aa203ec02100f916b601087008b4f0084b6242eb80420baa2cac0211869162e0108fa08ad30084a5c45618042513a298c0210dc513fe010932689ef00843e941e9804207a2273d3f5099a5a32071c1f505c61a4c05880e3106512f64ed8b86893706ac2b484b8891f35c432044858f8e2e82237c01300460f1a1edc01307b511ae2fc88ea88cf0d0c5fc44478fce1b82219c6830d121a942f1829327d24e5c0ef82350bde34fc3818766884f56b416541e5817e178c0f243f7959e08c46a584c287570eac1ce43db8046123a1e3cb55129508ee0fe8c5104761f0c9e782a3078d0ebe3059416875b029c1ca8a28823f2bdc08f8c2e8757008434587e120621b6a1d4c01505f2487a081c0210c8600944ae87e11272040a1cdd1bf083e3cfa1c4c0210c8625744c086ff11ae1f8448081950eb50e0e239883686f31a8c370436d8916214a1afd5cf1dc50d76306820b0dfe29642f787850f2218f2185d63317ad027e04f907685a3141c2848638849700943ce93d2845f08bc20f84111ecd08be92b842b1ed1027612590a5045e426ca1e8fc51daa415404e90a705a2121c83542d185a210c485042d1845e426c41f88f91086202c41d889d013a429c82a803b0bfe107c84e84c9180a427a166c84d108e001a117c42b1da9079e3fc883a813b3b540f3822f013a4282125c4351da908be2188ed4813b244c3078ed520d641541308fc501aa4f5404e8a290556291411794d310622ed49f68280845f3b5436984b3214a09ec21086172139087632f83cb1c0a55dcac6409d9daa079c307891305560274a698025086a429204ec1e712260aac330860f115e00547e283e502d208bc851846f08c60874850909f2222268c38f809d0a621584181422f83ce088630785a907c908760f389131f8a118c84f85af0909079e215909a83cb0a4c16682c904661f24a6290cd06f1076e17192fc83a74ffcad841bb87264b6a0c4c00122850476a1e82b281b317fc2fc91dc813721044888446804333c410d80212a0209da03bc39b146a286a010c3af00ee0ea406c818b00420eac08e868326462d4c00982a1075e0ea403b887f01361a9a08ec0d900ee33c410d83a903ce074c1d7818b023a21fc353802107561f443e286db055e) (ReplayFast.packedGroup 6 0x2d343648e450446179c8f58fb68d9316dc6d089f311621a6e422943e83cf13ac283850b0b6e35d49ff80db1ac62acc6be8fe103ce1ef227dc4fb0a0e11ea27dc4eb169a142c27d46378b6e16d453d461588ca11dc72245c98842398a27dc3cf1b01112e28184c4832301d42db85b308c62e9c0c8443f80aa346402a844b1cb213ec21f841f1cd913ee02a84c50a16140c6c68b4d1d4510fe02a844b1cb213247408d1900ea01542258e59098a16dc2d984351d52182c30a843f115a1fcc4708c4f1d2e13ec2e48d8c8c2b015421a8ea90c1600c426285b308c60f941f48ea31b1a14540ac82651d2d17260c893171d4513ee28e94b4889701541bcc42b1a310b7623c8598844b350c6f5421d9b5236cc06d8dae832316cc2318c22831f225c0c6915681f716cc6818d0f08c645ba02ac4c5044a03ec02a8379031e197c2649323002636fc641801728c2183c2da821d0c6e12cc2cf95291bb616bc5be8a5e831f0154262822516a6518427581911a46349c66f8d47122e20ec421889d118a20746c18c4f1a5a353c15285151a72354c0ac818e8323015426280fb28c213ac5a981911a0635f416e8da88323015426280fb28c24c8c63a84630322003468585151a1d064606a8c7508c62d4ca3084eb089613ec28a8d85032236ca27dcd81032236ba225c0750b6e16cc62788cd118e207c42288ab1b0611142e4844b1ac609849a0444b9bd2245c6ce82a51b250de63aa860f28c20fa4275882f10221df416ec0d50323180c130815f82b22faa02ac22500aa057c3fd8c750b1e0094429415f80aa10a440940b588be30dc453869a80ab0de40c880b500aa10a4712405586f2015407d8c7508be11d40c8815f098a13ec74f8e7d1b6e197c16e883b118a313c74a856b0896122c2088e6a89f710a41bcc4c5016a38740c895731ca9064607d86d30c0e015405a84c506f22a1432386250c4631d43478853197616444da819108ea104473241919c3a393c714874f076606445ad437981f6015405a84c50cbe19841bc8e1d1c8a37346c188b1108a0b746d0437998ea197c02a845f08222c6c72f405586f21b4c635822506f21b4c69e8d410c0e16dc2da864f0c8e092430a86271a5201541fe84fb114918de857944a89f721141438d2686f3089427d40b582be03ec11284c50d6201cc63a868306f2163c36686d30daa02d427dc4fb1a7902d64ae86b30c6e02d472a4641886a33ea05ac5f51b4200ec13188e9107620f446287f1189e392c2d685ef0c2a02d231bcc7508ea18762148e9e8b1f1d543da847510250de603983791026143621480250ff50de6039822506f234f4369822509f710a46ab437981f601cc369822518ea13141bc845f09f60e2e2148e7c86f3368403986d31caa17d4359837882bf131411280fb0a0e057c2868da10a0e204c03986d31caa17d43598d3d06f316dc2d9837904c620ec41e84fb113a1fc47228075088a173405a415f81f6131411285070a1a31d469e84eb1c3a057c71483b30716024c51483c90e9e2a221c5c4c50a0e0e2c6d0447b89e2392a1c5c4c5044a03ec2838e1d09d634f4286815f1c520b7442088811f7e0e2a0afc81318ea161c337815f0f6e1ecc1be82a50f4636846e6803b04be0b7441d889d1b06391423d865f10f622d46e38e4b1256395437587830e291436262850722e50b76301825f268103ee16e822501f6131226bc60303810de643e8dad1a79099e42288e481f716cc69888291b2e0de407d8dfb08c611d46f88deb0cbe1324307946107d233bc6f684eb1ad6245c0c6884311c610842ce8dff0ee2371a07dc82901f637ac698837908be37c426b850d0da637fc359883d0fe2180c27d8de50e9a099c32083df0c6d143641484bb091610446f644fb8cbe25742db85b50d6201cc33888ff0d9a1b5427d8701096630ea27dd6b11539135e07d8dad1bd50de6301803b06f237ec07d8deb1b5a20a441d8843113a226461b83e11be213ac27d887b1bed03ee301860f07d23ec407d89731bed0de61bc8deb0c1e51841f484eb1ad627bc48b43798a1a20da16ec225098a0bf40678d311b8a365c16e8df105bf197c702958c85bb16dc2c78d8308be118c4588deb1bf62114364891701f5089626282a7044a20a46e28d9719de00d4484883b113a360c6f88b7f1bda244c20a8dea844b0b74153822512260b7c3bf877d102636b441d889d1b061b1c32f95772a822724489807305524f542d78bad03150b7e4898073055212ec9ea89c9031609b65288280844b0de416f866318ea029c15482dd054e02342db85b303921ecc25a891300e609b45df8b3b044a16bc5d288b717850b7e15482dd0b6e16cca1e80730f720f2c26b8c73196e0b7c3728bbe89af0b7415485af0dca31621bcc2a70efe1df44088261006a084441d889d1b061b1c1e5957685bb0a9c26283790da60b746e28dff1226365c6f58043121220ec44e8d831be22dfc2098dec85bb0de448986d50d9a53544ae84c50b6e16cc2da84b305521a24341868b27aa187454c8caf18e61c0416b82dd272a2fdc5df8ca908de10cc26a84d68c3b1a2c341868905520de42598c750daa0a9c04685b703921ecc2da822513da18745b38c69116e32d230ed3d509661b5436986cd12ba1c043b2861d1116404c140488b86b209b45c8461d8da61b34a6a91510596)) (q (ReplayFast.packedGroup 6 0x14e00580531a460f3c1f58d3c80ab197c4758dc680a710fc02984eb0eaa002c2db85210a36354c6a78c17118e22ac02a8d470dde356c66f84351aae23ac576958280ab045c3aa4053887e00ae3b4800b83ce002c029802b27fe355c21a8cde8057079c02980551ab6002c13384c509d600ac6a785151aa609c46a381178992350420f8cde8057079c029802b1a4613142d98b411a4d00ae0f3805500a6356c00584c50056353c375811709d6148c6278d53118a1ddc48787132a7e355a08bd6a10015014e00580471862002c02383e70016014c28a8117086a002c0298515022e107467f800b00a614541338055098a13246878d0304e2346208bc267001650f402a84c51d523a7c1388e7d099239ac20f8d1480a7014c005943d098a16cc08b84351b123a54019815904c9045e68584c5189e231448784c50dd6014c005943d1a2a089c6724053801650f402a84c500a6045c1fe8ea91b6e13c462788cd108a4f2a1fec00b287a014c21a8117898a1bac00580551a2a3464278874b189e23144878b4d1122343a029c00b12c6099c005943d00aa13146858e971d2a108473184c9169a5a8473a8e9109d609c2015c96300171314005802b00a645ca015c02b00a710ac08b402b8056002c0f38055098a16cc69e8e591c9e1ddc1388e4500a620ec46e859d030214ac34d8d7480a7079c69e84c500aa39640058e4f04e239143bb802b0b660ff42ce81810a5635d4029843712290ff626280551cb2045c47288450895014e26287ef04ce015472c800b1c9e09c47228777022e16dc2d98d7500a63904245853319521d8465640538b6e16d402983fd0b9e4d5a08bc11719f510de422869a84e311845c74117898a141c0058d0f00aa34642628117008633aa015c00b005633ec02a8270805700ac13381e7085634f46ba80eb01d2011421b853088974f2c6d041178c02045a147c47318e909c60948c74822f11cc44a85988057046c00582670b6e2a6c2998117005504a668784731a31045e25a8559195500ae2db84b51645002e13384c50a06045c6ba850b001633ec0ac85b70b6612d4592859f1645002e2818da10056099c225953d098a140c08b8d7500aa39642db85b3122e20ec421889d103a33ec9af800b086a107c72a8e41100a391432a8444822f045c9f5844a822f112c28181171aea20ac1334117898a140c23d8e4b189e233440f80ff26be33ea015c503098a015472c85fb089616cc0da81b91aea38a42858779022e392c0158a36822f140c262844b037238a40da8d7500aa39640c0850b025237341388e0b0152028c0538169034606bc133828f022e39140168d83157e1a4c4548dc11c82218c31b41298ef216dc2d98da1007e0864220883b10862104725889d103a2444526812926b639140058d0c8d37245c6d046978856104468a8cff09161894044869e8a07099c281842b1a0610a468a841119fe17262458805011216ec34945038856015468c84fb88ba31d2225c1e7087f0f3c69e443d887a229c49343cf8856337a133c4c5079e142c41781e70eaa0f3c13384c509e24fac36043cf84ce079c3aa84c5079e204c21f86c1189e233442294a70a4620bc48b877c887f099c0f38755079e31bc40943cf88562042133c4c500aa1cbc3da844b04ce204c239859905bb238444b89b90ef9099e0f38755265e182c111c7fb086a20420f3c1e7098a015439782230f6a1df428182dc8447079c26280550e5e1df411188130a0e00f42fd847707c21a6c44d422384ce1b0406d86c70efa16dc4f988b1108a203423282670d8200ec48b9531044620ba133c4f1189e2334422887d0ef908762db85b3190e10442458e6283cf10fc0f3821788ee31d20f3c2170d2e13ec0f3843f098a08744b182671ac6361416ec2dd11ca211443e4267898a10fc0f384fb0d2e085c10e896304ce0f3c2648e65083e343a1e7c1e7087e015426285b50eee11e416e88e511c2211447d89172b26364c39b87610d91099e6d48e791afa0b741338916843b036c28a93ff1cfa10d468142178d2e13ec0f3843f098a085c73a8c4f119a231c42288df05ba39e45a68d7d122e36a210bc69709f6079c21f84c50992087410b83cf09921cfc38a43cfa7fe0f3c74a85c91a151cfea2587c10ed91c5602a876103ce10fc04684c523e216d425984b50e2a1cfc5458aad0ce62aa239fc7bb039207443d985b50e7e32746468c990eee167c0138e911b663bacace473f81262ddc3398b728e2b168c0fd8c531d5d085e2db85b30b6a085c4b38caf096612d46658aa70ce6024c667859116e1085e39b84c90b6e16cc10b8b250b66132438a808d096612d439f8b4d0a7e07745948b1f1456152c0498ac68e7f1eec2d981c903a21ecc7488db3189e2ccc51588cd004e510a38ac479163d085e10b8dd30e2a564c4ef82dc842f1bac62788cd108a14fc29e81d70f821cfc2e08b4d0e9a358c6bc803b042e567431b8d6f049252c46b2474d989e233442289171b4a107c67547159d222d346c081591a15087645288a1108a1fcc4708c4f05ba08747488917169a3602364cc95099a327234bc4c51b4210fc0f384fb1c8a31d434b8e4b08f2393c0468a4d00aa0aba34bc03b01ae313a27dc43f08ca31d2111c1810d2d079e26284eb0896079c28389fb2d42393a0f3c4eb087e131427d850703ce) (q (ReplayFast.packedGroup 6 0x3964124895d0b4e17bc329899f0ee20bca01ec0030016015401e94dd1ae900f602a8003147a002c01e83eb10262fcc001403d80fe000c00581b3036a05a43e8803c80ff009c0f3800a80ab009c001800b01f61bf402a80450a3e501409d81d100fa01fc29d8e2b036650d20e8c003008a002c28f895d021a55b4016407f8006002c28f86fd280a011401385b7010201fc160807d0a764fac7078e651b9e397c22d8936827707eca1a40fb80aa10ac214809703a203ec09d41d1a9aa009c0058d1519fe07163048b58837b4dfc765928a8277010c01380031a2a204467f862502762014681843d1a3205ee01296ba8277006c4ae949900be0074022819b034e1d9a07dc4ef1a15025e2158cea811f0094029c8eb27a500ae01a8998804f104404b80098016184499780038012009c01585bb000610a434b402b8056000c029805588563392029c0530006085c001805501f6187400580270012197c0739453011e000c02985b30b6a11d40c68b5d16c201d45af40558012009c001800b00aa0de2047c02b0276000a004c02b0006023c004813b8a1214046c2400980a6023c09d817b186e2274449802b000626e40048d6282f7023c09d802b0006014c2d98e791afa05ec0c6859b11c2225c4dc8da8811f014c001808f18e905ee01580030a1235f2047c47708be002c740824b071500ae015800b011e149463a813b8006014c22f84751cf1023e01580270006014c005808f08be11dc23a8e811cf21e7421486b51cf9023e0478ed1005604d42f5947a811f16cc138403d932e514c09a402b811e00f40158c7480eb1db43e08074816b14f47a6853e807b023c013800b0c1a197c073803d0a3e02d44ae813b267e4c4209dd4d5004e014c2db85b50966514c0de40b58016009c32f80e70c1a000c1ee85b30b6a598c039879f0f0a05ec2e98169091a122c55e8701016a333492893d710d502d609d81d5257500f600580270cbe039c306808f016a1bf4a02915f007a15dc2bc81690e021234480962d2862004c2c88bb881cf18343c886d50d1d02d6013800b011e039c24680b481cf197c306817b09da1a3a05ac65f004e002c30684b32cc61f8c3c281c509ed023e013800b0a4a3364047848d091612cc05a80e703231e7432f9662816b014c0018477004e16e4005870709de087473185a1016a1dec74a40e78016009c047848d0b72169c292951101f5023e00585250322039c994808f0df2542c53082b08323009c0c7c089153a16ec2dc86930da103ee00184291d51039e00185b70b6a329c1ef8c848057000c029847708ea3a8a013c0530006009c10b872e804f002c013882f061e00aa01ec51f0dfa25f2015c00307ba163c63a402780a6000c01e85b300561cbc23b80270f6a143c0c78d9e816b104c00140278006142400580270d82145c029800300561cbc23b85fd0b6602d4363856b191d00ae00580270d821bf401585172a1500ae029800307ba16cc2c787b50a1e063416e859a804f014c001800b09fa305c3f9889712761cbc30680270f3a31d422f86c70a1a54a2013c00309fa305c46388df07ba014c2d9858f18461ed2004cdb3032236a2001c0030446009c005906307d61844004805300060f9429084eb139e00ac073933901f610d46878ce5067a33d207dce9f1b120cf4712402b804e002c83183eb0c220024029800307ca148427589cf0b6616d4a2981731ca61f042a0802b199a2a4c712400980a6009c001800b0c2222bc00983e50a4213ac4e783eb01f61644a2981731ca647eca1d87c10a8249f4874802b12ce11440048ea881f7088c00590630c220f9429084eb139e0facb1280e78b6a00ac68a8e9f1b12107c1fc8e6b06da39f2015c435083a339467f836d01f5000e0058027000600ac2ee800b004e1844001802b07ca273c29093150026005c0738451299e0abc22786a308a235b431382b318ba44442d384d3241d039e01393150026002c30883e50a42273c001802b0c8e2c9c3138451299e35b4157402ba62a009400b868113e9000e005802700a6039c01586c71be2000c74086d30f3e045e5938ba28007002c1f58d7d039a39e40c684791a060354001880b1086121c6d4402b80160fac01581cd03a23612015c00b0b6e073401584eb0a3606447488c17118e22ac4f98d831d460a946eb40e78016009c30883eb00a607341f289cf09d6045c0e885b31afa38bc6d480e71ce9045e2d98db31b0a38d40738e90804f002c3208e550c12009c727881300a6089463a84791cb21b4c08b422580a6009c7278e4503a3118c63a40758f7e139a013c053001616dc2d980271cb218343ce82251c8a01d40e88cc710ae01cc3298e1d088a22b4467824b1caa1d44395800b0b6a13ac292855b02b635d20e8c813004e074472c422580161e74409860d2a52074636982668393182436b858b0c99009e029802719f6072421a8e548393204c0e48e4501122a742dd85b9083e162c34f8e40839316dc0188224804f014c01388130916390404bc41f19f5009e72286151b4216dc4f9889d11ee22c4422880d0f7607240e887b30bfe567404b802726a509c66478555163d099e3208e54837b2d9c6428093152d05ce2d1817303f606f2132c44907d9089e23c8c7483cf0fac72041178cbe54a442b87850f3e1e440b4858b1b221c440bd848d0d75) (ReplayFast.packedGroup 6 0x13dc2f38edb0ee6032439c856f0a7e2cb20c1c0a901460edc01285910c8a4cbc13a94d512ba00b41a988d321ce318c06e8e3b024a22fc3ba40dda4c62cb2042d4d501ba4d34a9e8645265e4f540b58009001602146718645004a190c4ae81830b621d943f388bf09ee102426c8a69045d060e01282ad19c61914321895d02461b5c17986f70a5e17bc14d8669039613dc117853929f90216012800b19c602142d4824a81bb5354a9e8645265e05ac67180250c8609244ae86b30546074c0ea84b9295a557c0ae86d70bfe556441f88f903061dc409586770ca617bc68d80dc830719149978009295a05ac0ae803f09721b5ca6a934d19c6190c4ae839d05e634fc26c818283ab00240b58645265e5354a9e82a303a6338c3f4834d071a0ef466a86f509be52b40ae803f0305074e01288bf1c4d060e0128645265e05ac0058ce30c86092425c94ad0dae05740e981830b123d120e9c95d09d64dc443985b10b5a1d94718415d82ba10ac20f90a88307138c0c181591f2a10447c3418391721564271416b8016535452a86430c8a002401282b319c6002c13a83e914c206dc0b582af03064ca42dd8815056606dc713869f003600749c383692385060e01288be82d70abc4f8864b121a24849648a1105322934625816a81130db4402848b002200740a680890b761d9a004c00902471f9c1d840b5a6fe12e2004c0b50c8a4cbc0128277117e002206ec6f71659024627b81e7012102d60058025117e0abc99482b3016a4ffcaf3928903a502d600587e7076216ec01282af12320acc67186450c8625742d585a9073a1214149829b06d230843fc400b99c61914012864329aa257406e9315287a0fa49ff8013002a048c13b82af05661f9c45f8b6528a617046ed86172652127c0ea858304e2448c1c9851b001602d4111818315d63c9416b83b50a9a153c58c42718c8a190c4ae82f3073a19ec242829b0d5d048e6ed802501ba50f415982af04ea048c138802501ba50f41579315005e4ffc32283e90a5a0e2429684eb004a190c124895d068e4444335829d242e45047da90d506cb0564271429d86f241c47ed4123804a0374a1e82af27fe19141f4829d0a5a048c1a3c2f316c9048e06e93ff0c8a0fa42969315005e0044a1e80250c8609244ae8591222219ac2be812306f211e42308fd682470d4c99c94fd06ca22ec091841f068d0d962ac854d11461634597429d804a0374a1e82b3055e09d4138c9c1042f0d941a94183960e060c23c821681bb03741388ce30c8a092c14e83ab1ce10a766718645004a190c12494d512ba1f8409585911426444438f83b12a7a0a74151802f1c622014aaf837929590376012838b01ba0abc1d2c8bf26510e2e1c583a5075753548fd8be6874b14cc596802529aa1f9c45f94531bb654f41a98e2719cd0e2e1208025117e00245b24271804a09c41574061804a1f0c36786a300c10de64ae86b30ee24444329899e86e74ca4156433d806a58f2187cfab0eee3ea20b5cc5d0cd6486c3854091a426186a030c3b10dbe587c0484009861e185c03086452d7a009432182490d66557ca5691770bfe00240ae803f2ab2056c421881d02d61c6428291f509c600147bf8f452bda194c19e934a82d73e042088f8e82bb3b5c2088ed8801317fc215815d083e00d48549285042a1414004884309c64a0c40e91e5000a57b4329816b067b165c4cf430f8c2e0c3ca6a833d19ce1b5c6718061165a1bdc9bd85a9269a0bcc812433d8c8a5af41e4861706374fbc8bb430f8c2e009463a91f110290b76ad88c7480c3018495682dd0c8a5af40128b2d079222fc15982af0c2e0c6c9949177102a0cd2030c2dd0c8a5af401282b3055e2464187895d00ae185c03086a30636551495c8297052642bc1d5431ba67227049a4430f917e0fa417cd32909850b7616e94d52932008c9b582dd836a47ea158c04519ce091c76585db005909c601286430c12199c44380dd19c61b5c2d38c5c84cf297463a42559d1643f2125c7a90e4d08961308255209d02f60a18675017a1824107d2ff26b102f60ff814329aa1bfc1078271017a1e743c8878505fa092c3e7862f063615c411285c30dc628a2112c317041e044c8e293b0817b050c37f80bd0eae27a418c921903d102f637f8271028619d4a6a820f017a099c48e82ad06a64bfc1ac8225164e09ea138c705017e0dca133c1431451092e10789470182043a112c02305f20a820f3c31b064609da0a1c1430726547a0a1c22502861c84596414383ce1bfc39483930e62050a112d33907264e4a111c5810d51087623184791f3d085e7af841f2461079e37f8393060a005460d41d18c7a090a001c0031985071600183a48277000ca744129800623b2081c7950f1213da07dc0fb164243da07dc043007e41b2042c7a701c2021204bca01243d02160818a3080ff01fc35b827a80ff56e4b0981e9010a4b5202ad6a7050100f65f68406804f1dcca9e400b8c12169c2f7400982ae03fc27c94fe8007000c04b80088007009c03f80551a2a18940058609102200f400485090082000c323864d2b0653541248d19040a10f40948d03100a2fbc34b407f88520022013c02719fe01562158009804e000c005800929ba3902004c00919f600246d084351caa00f4312800b0c1200cc40981c52b06193435986d70d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x188c3f184f703262f241ac865927490eae08b860b28520f921d2c60b0737189419d438b8c1648d208bc6d3022e182c4578017071625141f286d300a6004ca1e800f0c4e188c9d289b5097e56221c5c6d31c350326305833b0c4a032201ec49300790e260f483d90cf90dee02692ee86f313dc15bc3670bc509461288fbd228e4bcc8f0918522d200d402882b708d50da63f386d886c71f8c3ce85bc86af24bc60e433b8c9a0c8e00486468157011c05589131805063602b82768257395c00f406d901620740c6847900d90376184835680b31f9c06e802502560374a6a832301960164a9f82408647002499583af004a002419188bf0c2e45da191c0ad068104aea6a9447055e0ab40ec81e310fd037606e800929aa0c8c1b182410c4e0cec0ef81d9019601646078a8f266a4d243e3837b004a2cb4ae2812a86770024012936d06460d8c35293e906764cd41a088bf25c50cee004824106d24684985833b22ed0da624b8b2c86c71824191800914f90c8e00486a51616182c1d7864d059e093431181e30a862f7a06ec0090d4a03742528015003a2cc498a824081bb0024352895d032e0374167824103c6182c80f40dd801200943529417075e0c84191860909ee03741498c1f055903768d080dd0bc50d7e55c8a1d15c62f8456843478e92091214ec2630bf2123a14ccb010ce62c12113cfcb215a11dc86441bd8d72013204cc227053a422404c81cd0c7102661af909720a641a414e90891da606f4a1e80991f8506f61af9097044e0d1c847829d2112425414c8fc318de06f21afc227068e423c1af86d310a50d7e769843521290a762158ed2844f0d7c7e1909320a641a4113909504c60a74844847506c50a761af8fc3044e42548498c7508c60da4846422786be3f0c8498347211e089c84b86d3053a4c8c63a801308c6423432f89f508a24f8cb5d429d853a3b4a113c35f1f86089c84943699da60d1c84784c90842422a1afc35f2112424c1a3908f06d23b4c63a845b211a2dfc20a908a86d3424c1af9089051e425a1afd09306be4234489909708c231d21afc347211e1324845943d083a42521a3c4311da506f638690971da618e4210908b20a627e482982030992423432a94a709d6424437583d3008e17cc46288390c324184a4680570a6a131c07b81bc85e70f6c84142f1abda396a14cc29921290a762159088853331d4232847708e24234844908f0992107484541c98012072204cc099083e423484584c918ea11c48474271812631d212fd2c918e9092e5de835e8447284463a411d804a04720fcc33104460a04198800903f20d02111c3b70681085e305824083cf00243458ca12c6a26fa0eacac10ab22d8a0e9d1b3113e46a20d8c0d51c59069612f94e082ff002413d416b925a45420a6d4d52c9607fc25a86210f8653540b5817f014e06540a68617034642043a385c08347018c13b4195a9aa1b949e1414d82fe028405280e902d607fc25a86210f9a53540d185e50c9e386cb1c948504ee0ad4119819509fe05320d1c16b11f906560ff819504761c6c812419589d61c3c9b8417f83fe12d4a6a88232c7105aea6a964c829b535448e88232c7d04ae156839d0d5a514a092ce491c4e1b6a091c123085610a47dc4123a56210d47c240a9a5263bd2037ca8300dd02460488ebf082e3aea048c431083e40a2042c4351d6501869f792508013002463a40278812589c0a6802680170acc1578391036e39a41fb4009804a1914048932f117e53543f3800b26f654f471380091691002ea6a8091004a1f9c322932f00c21b7c45f80850b7600243218b2d001625740d181b9036a1ab44b880a901461a7c3b987c513ba0164092856e8123002401288bf08fa009445f80850012191498a83e927fe148428a80110026167c713844d239202447e0841f21f2470409c91b8810b1f9c0048645004a53545b294530966021433393150022389c1cd81231e76107c8dd412388f20326759841f1fd5024620f91be810b4cbc005d53d1c4e2d22004c025010a0abc1d280250122190c0049315002222fc2044009801202440128085055e05ac67186450c8625749648ab71faa4c646a886d7001616b42f7866909ee14e445f8404801710ac0b58ce304923c4c4fb84eb04964dc2004c00904ea024446c8025010a0acc157816b0016092417889c101922adc7ea93191aa204cc9b88df512522fac2158ec68193009498a93ff0022004c00a94fd234e578c8e74091804a021415783a50fce024415a8025010a0acc1578009102a4c54009836b19c619144ae80c905360e3483e40c98122009404288150762127c9ff800b0b0e22fc2cf80670ab22bcc57f83f315f10246012800904ea338ca6a8091124238e463e4091801209d4671895d01221f8409581950eb6085a048c025117e009404282af265220549ff8025001202141579329102a4c5400a8013056609d467180c91c9a0dac3f38091042d03260128085055e4ca440a9315002a004c00580c9024653540d2962b0b3e07a41b4817e824716ec09141a5804a021415782b3019249aa0c1ca7317aa28ba064c025010a0abc004827505660e446b6800b034a06c432188bf0b561a7c9ff8814810b00240058085014602a401286ad035e06e40d18645265e338ca6a895d0306007434983c709721b5c4e394ab2ace) (ReplayFast.packedGroup 6 0x12402293ef02f616a413342a78976088a05ec27500c605441a98aed017a531a14dc009097509665fd90b50a164ad2110c29b06e9084609d8358840b221c63a41e58fce0b0c2de41dda9aa01cc08a40ed926603b2059c0090165076e09d87b883832b2ca4f8ad682ab1f0cb0040c1893e535407980c102a904eea6c94d5160238240e0834d27aa4eac9868af706fa2c1403386730fae2bcc55d8af10b2e1cd49038cb30506249409d86910d2a517c57241c1a9aa193c70487eb06aa2c1431f8acd15ee4544339831f294606be32d874082e72b7c2ac8bcc82b7106c033409b813627820a8c6090675050e37f81430e5505260ad94fe828f2cf479b8435239a182c20f839b236d04be0218d9e823b45c49484115a9aa04543d183c502d21e74342868d10a6047430f834127de57243288b88823b1cf49f741158f2e1e2c08a8607022d045608a82210849045608a822124a104563c587a30f3a1e5c31489550b5204542dd85910d161e5c3c5861f0f9612443a384ba822b1cec596411182e65aea05fc12f002a4c541e78627003a2cc412480bf0222091c15a809901ee158caac8843103a04544fb87ff030245dc0a3811d106e05647aa4147a6be3d6a08ec62700ae0c947a3823b269a560c98c4115a45e491c1028b1115fa0c9491f845f08ba40341539254822302fc00e8b310492026407b811121ea467c3018e8529fd044605f801d166209243138247002a4c5415a809902223bc47aa85632ab2081441f84ab10be12b41744111893e330205fc6270676044409780bf003a2cc40048627048e026402e86070c165a04551811509d600741e481db0ee606e40d780cb0711044609780bf09d6007459880090c4e091c04c81050c0e182cb4082af058a15841e481fb03b502fe00e8b310c4e091c0888609017e051c08e855e828f1bf449f411d89d60054b0b4111803a189c1238cd103fe02fc2b0943d1911017610581dd03ae078c33f805d006204bc08e815116621b9c15a814701da0eac0f2943d022232220a3c11d025e00c433f8147002a04440a480671882585c644414780ba0544598824903ba075c373811d028e04bc33f80310132078c10d820b03824e441c582111696384c77b830d070a239a108c09903b70c8c285919e838301740a88b3103ba075c37381470062189cb5d82c682a3053c08e8b2c828f01741e0413d80120f4a08ec259028e08c4018867f03ae04f410d811d1de205443918af082a3019c04c8735062a21b4442815900122c041e492bb15ea2c14419958f1442203c55d411d827a086c105867f00ba00c427581470462019c1758735062a21b448d88850492026401f82111086207400481d70c6a0f2408e814925760eac2ac800514422c0458281db15e9047601f821102a203dc08889f7023a1f6ca3a81590c0607047ae42eb80122bc460682eb0aa2302a175c3c9180e075c0a483ab1d0a0b8c532414780120924097867f0062026402e81e303ae0774313820b05d60c240a781470642421c1ec8f2d230e43d4424919e87b30f2453143d380b2520a1e0c009290619fc02c412f8c120416313833a8063017401894830cfe016433f805d020e00c40978627020a01149e182cd855e0a7e63a95b12d2e54d48bb41058416041c02e802d0cfe00c431382450642520c14a829f0c0e0414157429f8416189c3248244825f520c305804900b257e44a141058416011401693910f6100c6018953f0cfe0b348b34031aa7e017433f8031029e0256a7e91768063017408381510a6a19fca9f820b006200b40228249030a1c340048627012a5ab4082812f0c8e386cb5d85f1053e10ac77890d704090a7e3868105222a084c41d88c50e5a53ec8f1412fa44e10ac7ae40958cfe45da018d53f00ba19fc0f181d7006224cc8bb8a8100ad00c6a9f83c10012092433f8627025e061401896bb21ad00c633f82492a7e06141e080710012078c0eb862701aa00c42159115012a084420f81811076488443c88c500ae5ab42758535029e489c9bf94fb15fa478c14f8e1b0e2d04be09781859d6a10ac800412f80e20f3c3788603025e08440c0884310f2202c44c84eb030a0f847aa43cf9de210ac88a43c18cfe189c7969295076b182c19d42c78c4e0abc19d82c70c16012a1d5c91d10450e2e9cc83c10f86294a191c9ff1c260b8c88442cd8c4e1824191425980ba520c33f80590c9d000600090d88083010401f947683d70b3441d419383d607b451040758b3e01d2035c06b13522b520c1c5df0bae0cea08ec5511891045e2c5833a816f032436b8009016e045c30588af002650f402c811d13aa0aba0b9cb7b0c9d03261c580b7822e182c457801307ca0fa4a1e849f0c6a064c19d96bd0bbe178431083b5274a1c9447e84bb079e0df40b980df019228cc5a28b3f169e07d405b40c9876a182ca1e811703260cec2ef85e10c425af49d2872511fa22bc00983cf2436037c1f483e5097605cc1be849f0c6a0d4c03b817717fe0eac0648093030505ce19d85df02e6152c22881df04b10f3ea1e811705650ed608b943d0566182c19d86d70b160024a6a86232d7a045c4578015002650f40df82af06d6312c723895106a10ebe2b38b02875730cc61280b717b1064e08b860b287a064c19d86210c46040c1594193822e182c4578013287a0eac19d96bd0bbe)) (q (ReplayFast.packedGroup 6 0x165cac783850875031612e826f04c63c02051c06308320d62022cbe7003f01140d3819b036a06cc0b490ed04da029c00f86b704ea17043e180a32c2608c411c89ad00fa311c096849305622cb2051c35303664f5200fc1b327aa06d48fd826d21da007c064827a803f06d48fd81a70b82028c13681b302d2011403982ad026e312c13d81831c360a8497d82c10216280439687d1018a007a09bc1b523f601cc0d385c10f7e06cc1b9947b036a069c2e087c10b22028c13681b302d201141a9813717a21f444b6827b05222604294426d836a0332133ccc506a5097e3a8806684af0ab40d982ae844b1a2c5e740e38946038a110c76b0441088e01a8702840b010c19e402380460ea20fbc1f308cd00a60148c6483c31f9414241c78b5a1f4a0dbc6bb0e8906a63048830833b089482f4197808a095a0c9c7bf0dc1063e824805b23b5062e50e8093157105f656f863b15c1053e3f5813b27e1047630b817481e3037c13d84bb29a649f489489c918ae034206fd4d524fa198a066cddb06b1032e3cf8904817b12c408e40898916063a043c6730a8d005e04380bd0306005c022808900260d6406f864e810f02f40c18017008a02240058049002a004c00882750012386c8e78b3d23f22d240bb8e270926482c0434089802e0124039800b004a57ca00bc01701e209dc02280cb002a004c90982ff239e08c4066401781e20a0413b8627008a032c0058049002e0f240a7823102fa199c23f91ab01122d220bec04900160cd494b414f81e20a0400882770c4e091c9a4800b009247e2078c0f1017904ce1e982408197012405e80bb017a181c0189234817b012400595f280ff43dc776842d220500c60048280805f0b3c18e81e8801700c4065800b005e05fc1ac402f80fe002c05e80310da6032c9ce8031005e005c00580bd0d061ac439e807f0daa1b34024867129aa032c0228013029e08e469f9589073a06740d484b3188d02f600580bd026602cc0a7c0490022053a099c031017a00bc06581c6817b002c0bf80cb06b200c2005c0cb006201240228073088e28b400580bd187e04cc625817d0c9e1bec03182a682fb4e740184133819600c405e81c7005d02f60188049008a01cc065802f002a004c008810f017a04cc0a7d4832a060e62099c031005e004c02280cb009201cc0058015021e02f403f8275026a046c1cc9339064a14641fb411b80ae0e6205ec17714c651141ac80bd04f5043e8e780cd8bce486a065c031005e0d3420680cd05c200c40228049019a111c1de83bf00e600bc206807f002a004c25d83a30196312c18e811b03d10336018802f069a011400980cd05660abc1c6810f032e037e05680de823725fc2bd857507ed043e3f486db11de5942066c031005e1fa4206834d00fe012400980110da61b341cc84b3040202b4066810f071d01fe024803100fe2b9c039407f808a00c40178049002600441598205036e4ee415782b300fe484c149811b035648dc13a81768237261491b407f80fe08141ce82a104461e3c3cd83a280630f2401840f180920044327813d048100c60188049008a005408d80f119ae02ec8e740f1809204cc12080f1006238cc09980f10d9504ce02280f101de00c463b411b81e200bc0248011269248da078c0f1006200bc02480450682046c72b848b05b9046e024917681e300c40178049008a004c0088341017603c42ea8689001631d409a9251142a480c2059305163a552a078c049006202ec1a0802f008a046c005813524a2395c078814f2a960ffc26793b481e3031c078818a823702ec1a082410daa1b349288e5700ae0ffc4f340bb8c0e29f203fc66b04bd00c6140800904ee189cb5d8045005e004c024827704620f2415782810012060c90d934900ae2ffc1e582f8805f01140088031005e09dc1e482810c4e0024123826702f6002c61f402f8062012400883530fd64f549d5940727720e3409a802f00e60fd4366817f048e5684104402f86a64eac09a83bb002a4f541c682ff00fe0124022802f02360abc14184eb1bb6161c2cf873718ea3f546a88133085605f445c82890ab22aec5798193216101fe2068352806300c41aa83c880630d3c19c8049006201141664031869e00c4024801100fe0902018c049002200c403fcb3126160e62018c0310316012403f93e5059626941cc407f8062062c0248073049a002c14982a524d208bc4e5964480630d3c19c8049008a0b34005804922ee04d402280ef002235340ff85d50bbe4aec347400b8092011400b8013002204b405d807f00624ec440781f7001601cc3fc83f10aaa0d1203fc045009202ec136807f03c102ee05d86be84db0eb4136407f802e004c008812d0092011400a82c7069a111c516807328ba0e440ce81a900160fdc102807f0462275c14b845323a24a3419793451c990b1e0248045050209dc31382312d76002a136c1e100920114407826d001507860f0880f05a9078600b8013002204b40f04031802e004c008812d03c20124022803105d606dc163820485d71644024804505660aac2238c008063164402295b700620acc15586611b8d00c60098049008a06dc163800b07ee420cadb804500920b1c00582af0352067401842c7809209b6039826c80630b140f493ef00610b0e0c5828104ee189c12342678b2204d414082770c4e) (q (ReplayFast.packedGroup 6 0x1b4c0dd84ba835306a43d78a148377122c8bb41a982a6326c0d781a904820c9492841af94ba0b7c0a941a99eaa48ac25d848b07a9065e00b828083230264279850b249505c616892a10a1642b20b5c2d529aa278a0b4c20526a1057614c8af6820f0fec87481068267056404c40e581ca05c2098c5ff1f9d0466304833b0232005c57681310fc607ca098c183023205a4304833b0c422bb40d487e31bb6030c2de829b06b10466304816b0675041e77e93ee81e307d40f78a388197120c9d64095a60e3ea2045cf7d02ae42b2040cc75011e3d8c04580b71eaa11cc22e8f5f01023d62045cf5b1ec61d4c23684691ebe4bdc7aa4081811602dc3048c7521ae3ad404084b7039248d2045c6d3032100be313833b00ba09d417b802e80bb00bc30586070bae022c0658009012a08c407882a318ea27249cf8bb31c8601740a6945e81e3181c157860b01160a7a075d1f318e9037ea6a953d0265022e04580df04620256303809481bf00bc1cb8340811700bc1cb93ee80bb1e6c3c78abf09762724626402f81be181c2eb802f04ea2a4415982ad2ace08c49f78607005e0acc04582750bae037c15695670462019c1198a91001209243b8855300ba046477b88e680bb082c4b780bf123900be0458607055a175c06f82b32ace0b1460180e10bb2189c2c8802f1522017407580a50eae487c1a387e312d1017630387ad01c217643138abf269a0914182832b06820172017c60705661eb415685910bae037cab382c5056a300c3d38627041619fc0788245020e04c49a685bb0f4e00bc0f083588263181c159860b01d624742b0871b26e208ea083c19717cd03c69fc8abf0cea0082045c6070115037e30381ba812b032404a82750c9d02563f18cbb011602dc04a80d1aa8a0c6a04ac0c90c9e32ec04580b70b2208dc04a849500ae5a6447991a0812b032432782370e86015c8fc809505960a2409a8f25178e4f244d7815d05b23832045c627076a12e4068861726424f9404587610fe9034625c8057019609d4aa280d107264682068c2b3055a060c0dd95668197193c064c0cb0012032442d9503282e182c25c40cb8192002401280d10d4205444de82f70195034601280c91915032e01280c90fc2192c10b81168193002406480cb287a090406580590b220024a6a895a8197060c369800901960164068948300362f22068c0b70482032e00480c985ee07da056c393074101d66648b2a80e7024c064403d885e0b7200bc0ad007a01cc00b83b729aa01d439c895906a502b601e861701a100f60d7807300125ac200bc1af00e61ac4341803d002e0024b5887e707d225744c88131020e04349888407073100f601e807583ca01ca01ec07500e61b3436a80cb0d061a2c35894d512ba06bc004803d0dd202b4b58834d0e7a32e406f891326460344009823913c9037eb0e84970a5e167c0e340d180e605fc0d740ad80ea01cc36686d5019606bc1a993d50402376c1c6817f0b3e1d241b0820880eb01cc34186b1035e00f403a80ad06a501d64ae873d0462391a01ec0730d9a1b544ae81af001215a43c080750866314411a932b09be4e4c0f1803d0c6501d603986cd0daa01d41a9930d09bd01d603981af00125ac436a86cd01961a0c358895d0e7a30843198573005201d448982e080eb1ac403994d512ba1a0c36686d5184215a434580cb035e1ba400496b10c6615cc03a876f06e21cf401481bf0f02100c18c834d092e19f4b228a572be647fc138830b05ae2d12065c0cb0bd201cc34584ed0d9a1b54a30895d035e00249b885ad0f022a6c2d8856d0c520e62065c07328c206bc00487e7076259a2039c6b1019606bc5f48a2900e64ee406881d301bd01ce03980b701bf06bc0658be900e628a4a3093d5055609ec06889a329a5032e0d78073019602dc07880630f3e037a078c073035e02dc45780111a1203c2065c0732772273406580d0835f084419081af044a09a45a341af835e09a619080731dd203320d7c1af06422f3a0efd05104d241da0d7c3590fd60c84108895d0d622fa403993b9035e4c8c4fa8cc7225250c425d87c71e86004400a8819093a077c2c184e9001b193c31f83af1f5e0034761432186aa0d6410094b7071a02b48998a78863f2fd4175431d85ea152218ac13513fe0262187c30f1f490c360a0939f0ccd0be603a85af07ae4ffc54d87070c9e23c413a91188107020c045849c85d7079436e42e18f7e06fc81b85e285bb3db421a9272859b077ca59423daa064c2c02b823d26710b2e5ff8b4883a70024029414183a60502163cb51162e3a3a0e9ca6d03a50ac600582c083ef002442c41f385660ab40c181172d7a1d8c62595668383519c0334161941e283205cd4930f71000e0a7849f29aa0bf49f283ef03822b7c5d88b8303e612d40ff8e5717822e7c05c949f1186223c00181610d3e44a403385911312264c0fb41c18cde0fbc17e93e529b2127ca6a8acb068a2b4c34a86c51216230425a81c0854f18940bd42918c4605ea144c7c12c310a16044917680b7016c824426d9b763282043c1ed0126021a12ed007248a49bc22a92608367013497441a780ce1564566419b8336164c5c9819b0b1a069ca6c807515b6153403341a7a9b22b720cdc0670ab22ae2071c34301c505ae57686230c42040a09bc24902d504b6339929e8193) (ReplayFast.packedGroup 6 0xc77d860507ba033c01a801705fa524c7ad82531e423db40a383b3042620fc42f8d9b05ca3c3415a80cb0c4e0652065c2811c65017e00b8110806b000c7d580a5014e141c0508efb00863ea402f814718ea15940828fa302123b749b38f4901ae0e1ca7d855d0a6a032c22880570306454401a410989ae245a082c003014231d404a85650ad60f2c226405f9f523eac30280431eda017c10c8841122243847d1810509d6144ca1a8edc820b18140218219108224448708fa3107e23e41888f9710862264097935b0b963e942e88fb70262060c61e40e989ae5562068c00301dd03160018146818702241cc40bb8232018a045c4651f3500b606294a2800700b49d881ff096a000c1bf80b72b1a02ec0c18e0529aa130c06183d68007000c05d82808007535432780030176022c0a784b501a20ce472b817481a3535416a40038116053ca6a8c750212000c5d480e8800731d4084802d0176041492880d1000610d41dc410d886a107c0329252821300b405d8105096a043421a841f021248ca086cf61083a3d5c084c61704b5034605d802d01a2041605b81848187045406140e9816e46bc05dc21100c6046401681ff096a03a408281cd01760e62082c0630232030c57690e9080a005cac68e0500de31d4082846308f204247cf4105860e0dec23284351f3503a610880630232053c25a8353041e32e205dd3b1094d028e026959481173344016c14f005a0d640458913005a02ec016808b1356000c04589130731022e25a814f005a5354327808b014a028422785d7115e028c1a080d199da48aa051d50529aa00b432789ab02e5022ea6a802d0c9e07fc04594a729ba31d44d592bb02e6070433984a90099022ea6a802d0c9e053c25a808b18ea028c19c8b351cae06f450c40a3805a022ca6a864f014648f47ac923b04de00aa051c02d011631d4a6a864f2a2e013422e86b9035e3d52045d4d50c9e57ca016c02d00c6046413d84b50c2e00b403194dd00f304641cc402d850209dc372814d230603a40ff814f00f2022c15681830c4e029405081512ace0ad41e382330e3600b411d408b814e0e7406187a1005d01e607481ff04ee189c25a814d2306581c05280a1029e520450481790256520406840218042002c022c3eb008a54fc04540459a0a54fc13d80451a0a01e2022c079002e0fac0318045056501e61f5807900cd0086005804b0042019c05183eb00f301e483740a387d601e40518147002e1b749dc939d17fd01e6305810480a317d4a798c908043012c010800a80571ae40b94021aa7e00848b084351e190086010802b2a7e10d40a380358dba09ecb2a817280570faca9f802a80430faca9f80210057005c0454021aa7e4b7c1f592e1226e0084151903d2b3a2104488802b241a1eac4ca92d8805744dc97092df028e40f401d959d108224444b192d709e21bac015883f11f220ec423810b0562484c29182ff081e0c24221933b258e17341158e68805722e4448920d25b2148c1584021828e54fc89b82af22f6095c862827b25c2180c0458fa700a200d4015822d107601e442392c704524da418484190041022e83780668097012c00588bd25ce0124b0b824925ce148c04540dd84c2051a045cb652155017e7d490191ed9012e02582490016051c9738253117a005c08c808b00be098476e8fab122e20ec26b80f51f4626dc7a480dd05e902e628a830f0b95022e12488712155017e12492e704a6048445e90571df6046489c815906a20c2418b805e8097012c0a3826104924b9c12988bd1dba04648778fab06120c5c48b82ef1e91012e1249057009644dc12988bd1df6048408c90ef22720c2418b815900bf4dcc887404b8c6a4b9a013d4ab09ed002e00581bb0c9e04ec0dd8625038e0cec30388bf2611002e0dd800b244a09d40e3813b0c4a312cb1382cf27ca0a4c204805f0096456c7be8051056a09240a3801702324ecc89282231076211c114830910822444950929f01722bbca9591e90f564a6c04581b1004e406a045c159215a14640cf404b838e06ec005922504ea04ec6258166801704ec198818d038e07744e48295264204ec0dd8f7d028e0cc413b91250352088c41d88c50c4a14d40a892a100164a2c07b804b021604348f492990dda132c2ae87f480970cc413b81c703ba272414a813b00164a2c07b81bb224a18940a88249215a022c0b889f6801704ec0dd8625038e07744e4829702a24a8414a9321066209dc8928009028e002c02590ad01160a8c228892925323edc61582f883bb04ec198861704ed071e0dd81c70172051c9dc800917fd071ea6c81470276540c5ed80b927721a9a0ddcac5253906a62ff8603035102e605c81bb00c606fe08c81aa837702e414082770c4e0544912925d254104ee7be841f250104b64e293a10ff102e60a380ef18ea029c8928f7d04c2066c94d94d502e602e47bc86bd05520774524925a817344940a381bb1efa098463a813b29aa05cc70480b9025a2e6a0ddc13b27e21f043dc9225284238240fe94d5292603bc4e293a304ee4a7c05086b70ff2025c045815c835f09bc0b941a9a542074c94f41a38346046413b40ed816e05ec0129461155e44a2016c20d005a03b42b09370830b06140d48025035e054a0d4c153035206beb4b8285260106a6429815394ba326c0a981af0352)))) (q (q (ReplayFast.packedGroup 6 0x52428d80ff1edd014602180910be6013c7b380511d6e031479786b91de61ff441f88f90572026a027c043009d014602180c5018e3dd40658f7118ea01447b3845d01863daa028c0c501963dc40638f750086024479786b91de6098c00180ab25ee06d47bb809d0a161d2c01f829d0b9e0142065c0c71eea010c06280cb1ece31d4230809b81363daa065c0c7051e3dd2063c043002e3fe40068091050254140b94043818a010c00682b3287a3d9c6018f7503063bcc0018c7508e611747b88f6b096e54cc555938d03923dbc04e855d16823dda021c0c50006193c05b8f6700863d4c00b82751eea3cbc25d93d518ea312c1ef847308ba0ab4a908f711ed6167c39b40439de603143278249016e3d9c021833101ae3ddc14388431132031c31282a706763dd406288672b4a3daa063c0c5016e08ba062c0c51ece108c7b640c59eda031c0628f7501de00f2062cf6d018a031ea1e842f1ed9031675b847118e902f606482eb017a16ec66a800d0b225354a9e80c50b52529c3f0942f2d3a07444dd40c5817a16a4a53859129aa54f400683690fc202cc0929610817b003405e84391942031c062800d017a1eb430494dd14f9031e00680bd0f5a10e408c8ca0818b003405e84390012328205ec0bd00121f8400694d50b22079c650953d17ce597c3518ce3018a049406540c5801a02f40048ca10d46587c15180c7008e0312065c00d00120c340ea811f0bed031e05e8009001a09b205ec39706b2535400685912a7a0a8c05e8241008e4da40629365287a5a72062c7e112ba003426086111f5a1c7c4a782c7020502f63f0800d018a1e2405e81d0818b00349b2802f2d3902f6a17811900b102d600694d0814b12ac9e4409b89923fc2048c091013654b47b984c921c50246048921d002e49ec0268c74812354b4048927b014a02747b9815700660cc488f8ff902b618440e6963b265e49e442190150a0a01b2048c3310122056c0e69278814b0cc4a9683eb02b5026e2179272807b003401e40918122244c80a4091801a005c7fc8c75034e118c13e926d13ea51844d1815a809f0f74b22404b809e03e43f640318a2a549a012cebf085600860108fcb004a056475f4025804a410480d80310e9640f41d28090806300c481f80211f960094820804b1fb22784421881d0a16315407e8ffb1082244446884d72072406c2e587772076145427285350ab500c60108fcb004a41040258fd913c2135c81c8843103a142c62a80fd1ff61c2407b884110ea005c802874f06920c2418140259fb200847e58025203600847e5809b09d61da2012d01b0c22012c07f80fd004a00c481c8ffb099a050c75f901102b210d481e8119200a051c1d981a515f621042a9834a81373afc025815913ed00c607f80fd20723fec28d8be2804b03dc07f895f207100460498bc6801b003425981e4801b0034a6a801700620044489946118ea009403782eb1356019c39c8559031500460068ae70da60e62006c00d002e0094140400d863e1b5436686830d12005c11e868b01362574120891326462d4ca30800d0556004400980150ad229fc40d862d06de200cac4861b14ee031a04dc02505d6009404d80a5002e015c13c40a58daa1b344ae80170d161a2434182a5276a09044578b53001a004400a82b71035026e05e8025016a029499c809a817b1b54366895d002e1a2c3448683215e08f4380954b048251845a9800d00520d9c30d40b5802e009413c40a5804a14ec31880170d12026c34182f08137005c13c82a515f902563e48192807b31d400b80ed050226ac987400d801a005c01e86d3135600c40d3403d83ca003604a80170136183c4578fb1007a244c02980b70502003204dc03d002e014c04a80b71bb60a0463b8b88812b00f402f801713560a0451f8b97017a2b3201ec003002e5ae404a9461174616aca4982210306072c01e409580062322029c09500a600943cf868305d6039c36686e8812b014c774891303861a2c00b83c3004a3ba400b8c75012a26ac524819b266d014e0298017012a26ac0d34095802e074c1404045833231d201ac00301de000c0528003008a00d421a9136808b00d400180dd006a000c0228095013501160228003014b50f4005842b00690116a6a8173006a000c02281472926029406780b50173000c0d540b587ba4cbc1f3802101690116a6a8045017205cc32780031002244c97640b9808a31d405080a5006a000c04a800b050e105441d9265118a4bb405d86e5034618940c682ad04ba4a2c29a866b08a203dc0a8855d09b649dc26e9270808b011401a80950006026e215800a812b5374a1e8662808b03140018035014a53540678173012a026c997943d07ce011405ac5f1299213ac0af409b855a029c00181db18ea53540b9809b16720a4c25e86731a0d026ea6a81db18ea000c00583df0afe0fc204ac00329aa244c04a868d0935025662c81aa806b034400180350016012c0108913294e4cbca6e943d09d617c476e81211df63eac7d382150e96026c4208fa3122202e201acc75006a000c04a825302324b9a04ac0031df60a1c41f885f0196025401a83dd29aa033c0a381bf016a595406bc609246902d61ee817305d20f7c13b82b500ea145c05a40cb806a000ca6a80172926014c7ad82530f723db40a3828107662e3201ac00301de) (q (ReplayFast.packedGroup 6 0x132002c0012be603cc00080070546031c1be808d002e046413a8b49049237d407d80f9042a210c44c881d107622744268625081212048c68b3d093e201401891a9236645ac83691b522963cc49dd8d5d27ce53b423082bd17d61b0c002403188563cfc4938f34805b05149c74001805a0e5c05e80010546590c4e493e5004612e2016c033000e005c15193b900ce00c401640338002001c15180c7006600f4004923700462724b21403d823609ea019c00705460e74019817f06a605dc17d96431392236c16485d52c4e339a019c01704ea02ccadc964280630024189402d804627242ac80fe8003001c07982a3018e0df40a18047005a00c41de83bf072e0e341a6807d1486000431a80330ca209ecaa282470412175409593dc806718d41a6814300e2034463a8249011a0ad44e4846f07b61a4410d803d00650006003814301a231d412480f30546005c01f82b507b609d4000804d031246049688923278a538201fc02d01a231d40798017287a00040268fb902b203fa018d43d006100f600b803d007e17e4aac883b109a010449184351f3d010600b84351e4d00fe21a8f00807b31d4198803d11ea00fc22b8041051a008c878404188ae17cc35c8855109e21343fb885d11ee0b9c174867701e224c444688c1008202c47ff8421091101060788b6b088a0594039403f886a3be201ec5f30d720cc401f955917e220ec41f80f1109a217c174803d1fc610d478f403d8be6556441d803f0d720f4422b8655133e24c43ec8889111a21bc460803d1ffe208465e8c61039e51a201ec03f0406108402580d3091232f4a348c608067034400b8001006617cc01e8041086a3b32020c657051a213441d8212807b10d476440339dca416c8609065289a1ef2018d39d2c8600b600380170165001e003849506a9001e0038017018e389c45f864e800f005c63a802d019a03cc003839901a2011c6b994a7265e0e7c28a85f10062445c21a841d1db203a47c64031809a4b0c7dc4007802e31d4016803d019a03cc00380310002431c26480c2806303cc00380cd018e10d42148ed7294e011c2c285151011001e1518017006200b406693e52a0631d40198be5008202a40d58123042a0224026883b086a10a442688471e36001c784403398ea03440238d73294e4cbc28a85f1006601ec0c4807f8e96019a03dd55909ae01ec21a81b280f73c8c7cc893d1e1d00ce128804d086a3ca47818f1503d65562016c031019a03cc151915104961aac268839904c2098c0238d731f76454400b802d18ea031c0688143009a01ec1378263026e0c2418b8d671ddd00c603f95f3002e00cc03f80d90062033407980471ae6529c28a809f2ab2025c7a084d71e71025e21a91df09ae474a03fd43d169200c401980f301f6033406080c7029a046400b807f1e7e3cc47a0955708d21174093814680ff005c08c8b09042a20ec4628d8f29fa14d408c842b00fe14e48c68b3d06ca1e64b4c8379231101fe8d691d51b4500ce019943d01f100ce7768435220500c606680f500620524883403181e603d482882a3018e00c4019814300fd00ce881915100f604dc18483171ace43ca018c0f501e6414415190eb019a031c07e8031287a00ca018ceed0062025a019d0f7079a1c34776814f21be005c88285fb0cae081c82890ff0dd600cc42a8835043e248c87d82f30a5e1652019d0f71dda00cc46588991306249c29a8e8904aa0db487d40fd8c6a005c88286570b0e0cc410d948302022cc413982b521e60c2442582f5110621a443288cb10a2248c146828b21f60ccc0388187146e15ac87f40f5819a03cc15180c1018e052407e814302a203d4767819d02ae077a0a8c6f302ae454a07ac07b122e20ec07a81510062055c26b914f049e3ce20abc04729062cc489e90aa82a3454409b8309062e0c7207ec0c701e603340a480fc829f067469d851322a503f600b918d01fa3cfc7988837167a2d2422e812781123cd207ed18d029a005c58481691086207407d842b02b23ae469d8127020203f48c4414d9d9e10ac836414982324bdcaf940f99dda025e21590f6807b03e425084ad117e025a001c003007903c600180f0820f257408341438006171a09dc003062904c600182c28157000c055412f80060eba096c00306bd04ae4ae82648243257446b4077800601da08fc003057d045600185be8223000c0f8410980061352082c95d13f9040e4ae8efc81ff000c55a40f980064c3a07bc0031ded03ce0018be681df25743b3406b800601aa076c95d0e01039e00189fe81bb000c29b400f92ba003a06bc00318ed03460019368819f25740b740cb80062baa063c0032a7903164ae89468183000c9a640bb8006289a05cc00314dd029e0018a708143000c510409d8006292a04dc003147d025e0018a468123000c552406380062a7a028c00314e900d60018a6a804712ec001c003006a02ec031802301a100d610880028047537405c400380a2008c31881ff0006285a011c0d101220f24028820b03fe00d400194d512063f4c3e087c329ea508405380a1025a03cc7838941012e008c0e5839d02c231d457c84a31601024602881ff0006209c4d381ff018200d2028c24d03fe00d413b80c0809f003432e4043808602440278f6700a23dd400b860f28c23d4c7fc8ef307d213ac2fc809d02b6) (ReplayFast.packedGroup 6 0x5c00691031fea477c83b83770272245c285802d23a6210c01080db23ad00b6026866d238d007e5c4804707ce22bc00f80010bae176405585ab140e20b40fd937b0a5a04540f4816d0f86033c20082cc8057003423c84711386475c0a384c91e15009e003800c803b00741cb800906b2069c62289ab0072093200ed3d506b20d0402140198012590a006cf3f086a477421591b3086202dc0a34009804e013c19f87e7005a00c4015800906aa05d400c800d001218ac092814b00360074087402d804e00b405a8b1480630174013cc75006e0064004800d004e02dc018809500a61162013c02b0232003400c82af05060acc63a803700121acc6a8847f1faa37d401380eb04460ad4149899b019220fc096885f00d20ba2015cc75006e00ac0208019001a56c405b810d000500ae12f804b008200dc00c8009001a1acc01580b7009a016c8ee826b01aa047a015c01900120034051802b08fd012e00c8037001a01046a880b704be56a2020c037003200240068c7505d601640138458806b010401a92be806f0cfc9948019001a0aba00cc01900024f54004835880330024028805f003207e406f40198096014402f801909d600343598003231e467401b90f5027e20dc1c19193232245642e491988097012c02fc0512be6017600480b5005a014e58a802680a30024028943d008e019c60d92388033014c00c80472a4e13045c440198032090402980c7027a57ca00cc1f900a6000c00681f9233a463c004833f00d60064239928e80a70024028c0270d4a013c025c0090055010e0978002806710d4001400980125ac4019811d04f5010621a841d1f1d00ee0e694dd008100d620f8fb280230044065402b80b2009a001c0351de2000c7ad802b1eaa02dc4d5802b1eaa00ec75a8047183601447b0807f1ec900ee0288f610bfe000c7ad803b2b3a20ec421883f113a202c47c8043009501460018f5b005602dc7aa404380563d5400180431eb5012e6028f588087132420e8f56800731d40158f5500063d8c24f846d08ae1d4c7af8f5925ee036c06880dd1eca3d740c081b90132010c3bc84411de100ae0158035800e3d8a015c02b1ebe3bc41c1802b0a023d7a015c0350056037427d8f58806b0f74025402b87ba3bc47aa8099005600d47af850f070500d67788f55006a3d94aab845d08d23d647ad832522ed00d67aa803518ea11742348f5901863d6a015cef1005600d47b28f550132144caab838308ba11a47af8f59050a3d6a015c2411ec23cb48a8827f0055012e33783b918e900f63278e85007a466a022c0451d823af42308ec4808b087404583068083013402d837b08c64b4201fc0670ab22bd201ed55d02f900e6304805c806b0464040401f803e03ca019c00d016500c600689f0805b0034b4e4021807201b200ac2310241002e01094a70015003e065813a800f001c006805e800f001c00b8014800f00f400383eb00a5001e00786850c1a005c4758363001a008c003879d0f2217040eb8e5b00c21e143c8860d092203b40db400f801a49f2003c00f000e0c0c2f080172ca605ec00ac3c90065001e0168113003a003c0068015032e001c122823f1a6e44a200ac10b002e0054991803d26ee023c05f926326e20cda016c02d002a4c8c00b9177054e09f412d81a6805b00f4007801704ee0ce2007c02d006200d4100800f0067003400b82810065003e37f93e106ba177c0074035807a00d430686ff27c24aec394403d802e0f2201ac017005a0a0400680170067035c5c44031802e552c016827d04b62f7a016c00d002e05ec14881830c4e0cb40eb83d710a64692013c02727aa05aa013c03316f200c40168033004e05ac1cb8b9a806300cc3c68395166d00b6019816b071a2e2a013c35b0066009c566802d0a9e2e52013c1630eb200d40f6803300ce1f5416d8173001a02bc16b8ad3117e2eac34e81c5173a009c4128044804f019c3ea887700624c9439982ed130a009a01ac09b006705ac1c6806700660b4c050802d0aa2029a019c16b00ce2b942a88bdd071a44cc1aa913480631d641d3887702520aec40b402d9e0a0f22013c9d90139001e17f8301003a3722002c005000216442d480c10b421f8c3d38679294e030497a93710bd1001600287930f0e1644063881925ee01e2002c0050ec6046400080170b22031c0608c5b000e09ec01680270fc60822013c27b18b610e4b1889572671001e0008858800b000400b8591018e030434c8005000e009c60182ad0542177c1a8824302ed009e0028591018e046400080170fc6300c156827b295659441044007800a16440608699018e046400080170fca001c1a68c03055a201c13d4007802e3d0c60182ad02aa009a002c59101821a64a0382668003000400b8005000e02cc4cd4007800e00c40029643006200cc3e182a3084d00ceb23800080630e54000400580620014af940318002007c00281b9023241d40d680170a663a9408a87070282122c5a44005a87a0012003c99b0001001600081b9003e011c0d081ad1fbe4cbca6e852d0baa05d434985850a7214ec01480ee80030df4046801701820a8c079800700020014068943d265e537413d85d9182205d430b8afd27ca0c241a6806720f20da4019803d006a04440188c28807b12b463a40358fba15649a18ae4806700d402880318c76))) (q (ReplayFast.packedGroup 5 0x2c0028003000e003c0a98bb3003a00041c08976801f00242d48005000e02b4b3887e30b82075c0058cbb0e424fbc02193491cb6015c0c18398800700240058cbb1316000c0358721006100160058cbb00121c842d480050b22149c997800f15ee262c0998002801f001c05b8023001e122c01d84350089003e003806f006a004423c803324a5002e00481190e3e1c840028023018a1f8ca03835906a6005413d4009800e16442d4800f0fc617040ec81d70f4a1d743af87ad072e36ec58685a50ee200240178025005604142a184010052184c1f189430032007c00b9505004100262c885a9001e1f8c2e081d70f4a1d743af87ad072e02b458685a51896002c2a188d5080216a43f185c103b200142c88009008e04240a1849680130d4c9f787b104ee00b4004400b9b76218400582af1792004c00d8585010500ae02b849d08a226343d8852c804b175433286310cf6263424e400f80460012005c0c101e617b2002caaf000a1da463a8aaf001600dc00287e30b8a07640eb859118ce161c9dc8007001e03843d392db184e1f7c012854100922db4171809316ae3062012c03701b612640338afb0172038c61c400f955e002c01b84ab0055002e55780050fc617140eb859118ce1a1c9dc800700161f343d3800f0a8213d2007c37d0b0e13842a183a500ee019c01f8557004e028455d84af05c60ca4072400b955e00143f186870016408c33c400b955e164409a93b909ea4ce49f78353032100162c8800727722abc633803d18ea00940468135000a003c0208037135e12bc001842b001501060b880410e39009609a802512d609640b885070a1611c47e3403d807a319a000c0010061009601b84ab026a009404880e70c76089c9ff90c6804b00dc255802501262b0c5b780690c764e2c9ff8fa68093024405d855100c500ae1cb802b028d011e3d687a51b760abc167836a8087040c19381070b5222ca01ec03d25ee1e4c3c381ab0c12045a01ec79d0a210026004803c8083002405240398012057201bc00900e900c60048054805b0024098402b801203da013c0091601008e004802280430024619401f804e0084015801f006200b400f808480630084015801f005a10d4238814708ca00c479a84c91e6500c6010802b003e1074016401fa5ee007a016c02b00ca107c79e402b816e051c238943d08623aca010c021016e051c238846d287a3fca010c021008e306c00f402180423fcc236814708c23fb42648feb0cde063c2108eb2804319bc0154017a2060084024801f1fea477c5c48017001a4c4ca1f802d1082244463891d30a3a036c16091d70f56462a010c01f1712) (q (ReplayFast.packedGroup 2 0x1514001803f2a2631d40008673000600fc03387d5000a4f549d5837d071a00240f6808701260d5a004c0670ab22aea000c00100cd000e0018066800300042ac8b0480071564002800705c6000a003c0670ab2009a002d4d90141000e000800700720032000c00100ce15642a98afa8003002439085a90fc6) (ReplayFast.packedGroup 0 0x391cb00ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35280 : (runProg 6 (evenMask 217) (s35280,get4 s35280 0) p35280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z6972,(R u1 Z3 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4624,Z7606,(R u112 (R u79 Z794 79) 112)⟩,⟨Z1809,(R Z5497 u124 124),Z1809,Z1809⟩,⟨(R u49 Z2549 49),(R Z6394 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3602,Z7099,(R u65 Z227 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4850 u102 102),Z7734,(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1977,(R Z5750 u124 124),Z1977,Z1977⟩,⟨Z2781,Z6623,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z421 1),Z3823,(R (R Z7211 u82 82) u88 88),(R u1 Z421 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z4976 u26 26) u76 76) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2147 44),(R Z5998 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2952 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z671,(R (R Z4136 u26 26) u90 90),Z7486,Z671⟩,⟨Z1504,Z5216,Z1504,Z1504⟩,⟨(R Z2344 u111 111),Z6147,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3200,(R Z6844 u68 68),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,Z6998,(R u65 Z27 65)⟩,⟨Z934,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7643,Z934⟩,⟨(R u36 Z1828 36),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2621 113),Z6470,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3647,Z7121,(R u86 Z276 86)⟩,⟨Z1075,Z4884,Z7753,Z1075⟩,⟨(R u36 Z2031 36),(R (R Z5809 u102 102) u124 124),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2837 127),Z6694,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3866,(R Z7248 u82 82),(R Z480 u26 26)⟩,⟨Z1381,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1381,Z1381⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨Z3008,(R Z6786 u68 68),Z3008,Z3008⟩⟩,⟨⟨Z705,Z4344,(R Z7515 u88 88),Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5245 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u112 Z2377 112),(R Z6195 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3222,(R Z6862 u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7021,(R u1 Z44 1)⟩,⟨Z965,Z4771,Z7669,Z965⟩,⟨Z1894,(R (R Z5566 u26 26) u90 90),Z1894,Z1894⟩,⟨Z2669,Z6535,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z335 79),Z3686,Z7150,(R u79 Z335 79)⟩,⟨Z1153,(R (R Z4912 u76 76) u102 102),Z7792,Z1153⟩,⟨Z2089,(R Z5841 u124 124),Z2089,Z2089⟩,⟨Z2880,(R Z6727 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z518 15),Z3980,(R Z7288 u82 82),(R u15 Z518 15)⟩,⟨Z1412,(R (R Z5102 u26 26) u90 90),Z1412,Z1412⟩,⟨(R (R Z2238 u108 108) u111 111),Z6067,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3062 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z721,(R (R Z4402 u26 26) u90 90),(R Z7538 u88 88),Z721⟩,⟨(R Z1653 u88 88),Z5289,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6255,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 Z3249 127),(R Z6887 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,Z7056,(R u65 Z130 65)⟩,⟨Z982,Z4810,Z7695,Z982⟩,⟨Z1932,Z5629,Z1932,Z1932⟩,⟨(R u113 Z2733 113),Z6574,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z376,Z3746,(R Z7176 u82 82),Z376⟩,⟨Z1201,(R (R Z4935 u76 76) u124 124),Z7831,Z1201⟩,⟨Z2130,(R Z5957 u68 68),Z2130,Z2130⟩,⟨(R Z2910 u88 88),(R Z6744 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z618,(R Z4072 u76 76),Z7380,Z618⟩,⟨Z1471,(R Z5160 u102 102),Z1471,Z1471⟩,⟨Z2312,(R Z6102 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z6826 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4528,(R Z7566 u88 88),(R u79 Z749 79)⟩,⟨Z1737,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2531 113),(R Z6350 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z6916 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z6979,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4656,Z7612,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R (R Z5514 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2569 113),Z6410,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3616,Z7108,(R u65 Z238 65)⟩,⟨(R Z1044 u22 22),(R Z4857 u124 124),Z7739,(R Z1044 u22 22)⟩,⟨Z2002,(R (R Z5794 u102 102) u124 124),Z2002,Z2002⟩,⟨(R u86 Z2792 86),Z6639,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R Z7217 u82 82),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z4982 u76 76) u102 102),Z1341,Z1341⟩,⟨(R u44 Z2151 44),(R Z6006 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2958 113),(R Z6769 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z683,(R Z4184 u124 124),(R Z7491 u88 88),Z683⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5222 u26 26) u90 90),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2354,Z6159,Z2354,Z2354⟩,⟨Z3210,(R Z6848 u68 68),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,Z7002,(R u65 Z31 65)⟩,⟨Z938,(R Z4745 u76 76),Z7648,Z938⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5539 u26 26) u90 90),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2632 113),Z6495,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3663,Z7128,(R u86 Z290 86)⟩,⟨(R u86 Z1122 86),Z4891,Z7758,(R u86 Z1122 86)⟩,⟨Z2040,Z5818,Z2040,Z2040⟩,⟨(R u127 Z2847 127),Z6703,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3875,(R Z7255 u82 82),(R Z484 u26 26)⟩,⟨Z1389,(R Z5037 u76 76),Z1389,Z1389⟩,⟨(R Z2183 u108 108),Z6039,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6792 u68 68),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z709,(R Z4364 u124 124),(R Z7523 u88 88),Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5259 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u112 Z2386 112),(R Z6203 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3226,(R Z6867 u68 68),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7034,(R u65 Z70 65)⟩,⟨Z970,Z4777,Z7676,Z970⟩,⟨Z1917,(R (R Z5574 u26 26) u90 90),Z1917,Z1917⟩,⟨(R Z2695 u124 124),Z6546,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z3703,Z7156,(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R (R Z4919 u76 76) u124 124),Z7801,(R Z1176 u88 88)⟩,⟨Z2108,(R Z5850 u124 124),Z2108,Z2108⟩,⟨Z2885,(R (R Z6731 u68 68) u82 82),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z551 79),Z4000,(R Z7308 u88 88),(R u79 Z551 79)⟩,⟨(R Z1418 u26 26),(R (R Z5107 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u44 Z2245 44),Z6074,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3083 44),(R Z6811 u68 68),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4416 u26 26) u90 90) u124 124),(R Z7544 u88 88),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),(R Z5296 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2510 49),Z6306,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6893,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3560,(R Z7083 u88 88),(R u36 Z159 36)⟩,⟨Z986,(R (R Z4815 u26 26) u90 90),Z7705,Z986⟩,⟨Z1936,Z5681,Z1936,Z1936⟩,⟨(R u113 Z2744 113),Z6590,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z383,Z3763,(R Z7186 u82 82),Z383⟩,⟨(R Z1205 u22 22),(R Z4959 u76 76),Z7840,(R Z1205 u22 22)⟩,⟨Z2135,(R (R Z5962 u68 68) u82 82),Z2135,Z2135⟩,⟨(R u49 Z2917 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4086 u76 76) u102 102),Z7397,(R u15 Z633 15)⟩,⟨Z1481,Z5167,Z1481,Z1481⟩,⟨Z2319,(R Z6114 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z6830 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4544,Z7590,(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5455 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),(R Z6362 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),(R Z6949 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,Z6985,(R u65 Z19 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4688 u124 124),Z7620,(R (R Z885 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5520 u26 26) u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2575 113),Z6422,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z260,Z3620,Z7112,Z260⟩,⟨Z1049,(R (R Z4874 u102 102) u124 124),Z7744,Z1049⟩,⟨Z2009,(R Z5799 u102 102),Z2009,Z2009⟩,⟨Z2806,Z6659,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R Z7224 u82 82),(R u65 Z447 65)⟩,⟨Z1355,(R Z5005 u76 76),Z1355,Z1355⟩,⟨Z2155,(R Z6017 u68 68),Z2155,Z2155⟩,⟨Z2977,(R Z6776 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z691,Z4210,(R Z7503 u88 88),Z691⟩,⟨(R u86 Z1534 86),(R (R Z5227 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2365,(R Z6174 u82 82),Z2365,Z2365⟩,⟨Z3214,(R Z6853 u68 68),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,Z7012,(R u1 Z36 1)⟩,⟨Z948,Z4751,Z7656,Z948⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2636 113),Z6510,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3670,Z7133,(R u15 Z309 15)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4896 u124 124),Z7766,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u36 Z2049 36),Z5825,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2855,(R (R Z6714 u68 68) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3880,(R Z7269 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R (R Z5045 u76 76) u124 124),Z1394,Z1394⟩,⟨Z2187,(R Z6047 u88 88),Z2187,Z2187⟩,⟨(R u63 Z3023 63),(R (R Z6796 u68 68) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z713,(R (R Z4376 u26 26) u90 90),(R Z7528 u88 88),Z713⟩,⟨Z1606,Z5265,Z1606,Z1606⟩,⟨(R Z2399 u102 102),(R Z6218 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3234 63),(R Z6873 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R (R Z7039 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z974,(R Z4782 u124 124),Z7684,Z974⟩,⟨(R Z1922 u102 102),(R (R (R Z5584 u26 26) u90 90) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6557,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z354,Z3730,Z7162,Z354⟩,⟨Z1187,(R Z4925 u76 76),Z7815,Z1187⟩,⟨Z2113,(R Z5860 u124 124),Z2113,Z2113⟩,⟨Z2896,(R Z6735 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R Z562 u76 76),Z4030,(R Z7317 u88 88),(R Z562 u76 76)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R (R Z5113 u26 26) u90 90) u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u44 Z2252 44),Z6086,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3091 44),(R Z6817 u68 68),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z739 15),Z4444,(R Z7551 u88 88),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5312 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6323,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z6900,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z194,Z3578,(R Z7087 u88 88),Z194⟩,⟨Z990,(R (R Z4820 u26 26) u90 90),Z7712,Z990⟩,⟨Z1940,Z5726,Z1940,Z1940⟩,⟨Z2761,Z6602,Z2761,Z2761⟩⟩,⟨⟨(R Z403 u88 88),Z3773,(R Z7195 u82 82),(R Z403 u88 88)⟩,⟨(R Z1256 u26 26),(R (R (R Z4966 u26 26) u76 76) u90 90),Z7850,(R Z1256 u26 26)⟩,⟨(R u44 Z2139 44),(R Z5978 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2927 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4098 u76 76),Z7413,(R u79 Z647 79)⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨Z2329,Z6126,Z2329,Z2329⟩,⟨Z3177,(R Z6835 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z763 15),(R Z4592 u102 102),Z7595,(R u15 Z763 15)⟩,⟨(R u36 Z1770 36),(R Z5462 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2541,(R Z6371 u88 88),Z2541,Z2541⟩,⟨Z3320,(R Z6953 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6993,(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4732 u124 124),Z7629,(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z1824 36),(R (R Z5525 u26 26) u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2598 49),Z6450,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3639,Z7117,(R Z271 u22 22)⟩,⟨(R u86 Z1057 86),Z4878,Z7748,(R u86 Z1057 86)⟩,⟨(R Z2027 u111 111),(R Z5804 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z2821 63),Z6671,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z455,Z3855,(R Z7234 u82 82),Z455⟩,⟨Z1370,(R (R Z5010 u76 76) u124 124),Z1370,Z1370⟩,⟨Z2169,(R Z6023 u68 68),Z2169,Z2169⟩,⟨(R Z2989 u26 26),(R Z6781 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z695,(R (R Z4314 u26 26) u90 90),(R Z7508 u88 88),Z695⟩,⟨Z1542,(R (R (R Z5233 u26 26) u90 90) u124 124),Z1542,Z1542⟩,⟨(R Z2369 u48 48),(R Z6186 u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3218,(R Z6857 u68 68),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7016,(R u1 Z40 1)⟩,⟨Z952,Z4765,Z7663,Z952⟩,⟨Z1873,(R (R Z5559 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u36 Z2657 36),Z6526,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3679,Z7142,(R u15 Z320 15)⟩,⟨Z1132,(R Z4904 u76 76),Z7774,Z1132⟩,⟨(R u112 Z2076 112),(R Z5830 u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2872,(R Z6721 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R Z510 u90 90),Z3885,(R Z7277 u82 82),(R Z510 u90 90)⟩,⟨Z1402,Z5062,Z1402,Z1402⟩,⟨Z2229,Z6059,Z2229,Z2229⟩,⟨Z3042,(R (R Z6800 u68 68) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z717,(R (R (R Z4388 u26 26) u90 90) u102 102),(R Z7533 u88 88),Z717⟩,⟨Z1630,(R Z5278 u102 102),Z1630,Z1630⟩,⟨(R u112 Z2494 112),(R Z6226 u82 82),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3242 63),(R Z6881 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R Z7050 u82 82),(R u65 Z126 65)⟩,⟨Z978,Z4802,Z7689,Z978⟩,⟨Z1928,Z5603,Z1928,Z1928⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z369,Z3739,Z7170,Z369⟩,⟨Z1191,(R Z4930 u76 76),Z7827,Z1191⟩,⟨Z2121,Z5867,Z2121,Z2121⟩,⟨Z2906,(R Z6739 u68 68),Z2906,Z2906⟩⟩,⟨⟨(R u44 Z580 44),(R Z4062 u76 76),Z7353,(R u44 Z580 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5142,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6094,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3128 63),(R Z6821 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4508 u124 124),(R Z7562 u88 88),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6338,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z6910 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3591,(R Z7093 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4825 u26 26) u90 90),Z7727,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1944,(R Z5736 u124 124),Z1944,Z1944⟩,⟨(R Z2776 u22 22),Z6615,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R (R Z7206 u82 82) u88 88),(R u1 Z408 1)⟩,⟨Z1273,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1273,Z1273⟩,⟨Z2143,(R Z5990 u68 68),Z2143,Z2143⟩,⟨(R u113 Z2940 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4116 u76 76) u124 124),Z7465,(R u79 Z658 79)⟩,⟨Z1497,(R (R Z5208 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2339,Z6135,Z2339,Z2339⟩,⟨Z3195,(R Z6839 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z787 79),(R Z4597 u102 102),Z7601,(R u79 Z787 79)⟩,⟨(R u36 Z1774 36),Z5488,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2545 49),(R Z6386 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,Z6961,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z6974,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4644 u124 124),Z7608,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1811,(R Z5506 u124 124),Z1811,Z1811⟩,⟨(R u49 Z2550 49),(R Z6399 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7100,(R u65 Z232 65)⟩,⟨Z1023,Z4852,Z7735,Z1023⟩,⟨Z1978,(R Z5789 u102 102),Z1978,Z1978⟩,⟨(R u86 Z2783 86),Z6627,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z424 1),Z3826,(R (R Z7212 u82 82) u88 88),(R u1 Z424 1)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2148 44),(R Z5999 u68 68),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2953 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z676,Z4148,Z7487,Z676⟩,⟨Z1510,Z5219,Z1510,Z1510⟩,⟨(R Z2345 u111 111),Z6154,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3201,(R Z6845 u68 68),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z6999,(R u65 Z28 65)⟩,⟨Z935,(R Z4740 u76 76),Z7644,Z935⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5531 u26 26) u90 90),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2622 113),Z6478,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3649,Z7124,(R u86 Z281 86)⟩,⟨(R u86 Z1110 86),Z4886,Z7755,(R u86 Z1110 86)⟩,⟨Z2033,(R Z5810 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2840 127),Z6695,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z481,Z3868,(R Z7249 u82 82),Z481⟩,⟨Z1382,(R Z5029 u76 76),Z1382,Z1382⟩,⟨Z2180,Z6031,Z2180,Z2180⟩,⟨(R Z3012 u124 124),(R Z6787 u68 68),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z706,Z4352,(R Z7519 u88 88),Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5247,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u112 Z2378 112),(R Z6198 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3223,(R Z6863 u68 68),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7024,(R u1 Z45 1)⟩,⟨Z966,Z4773,Z7670,Z966⟩,⟨Z1896,(R (R Z5569 u26 26) u90 90),Z1896,Z1896⟩,⟨Z2680,Z6538,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z340 79),Z3688,Z7151,(R u79 Z340 79)⟩,⟨Z1154,(R Z4914 u76 76),Z7794,Z1154⟩,⟨Z2104,Z5842,Z2104,Z2104⟩,⟨Z2882,(R Z6728 u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z519 15),Z3992,(R Z7290 u82 82),(R u15 Z519 15)⟩,⟨Z1413,(R (R Z5103 u26 26) u90 90),Z1413,Z1413⟩,⟨(R (R Z2240 u108 108) u111 111),Z6069,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3063 127),(R Z6808 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z722,(R (R (R Z4413 u26 26) u90 90) u124 124),(R Z7539 u88 88),Z722⟩,⟨(R Z1654 u88 88),Z5291,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6294 u88 88),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3250 127),Z6889,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3555,Z7070,(R Z139 u68 68)⟩,⟨Z983,(R Z4811 u124 124),Z7697,Z983⟩,⟨Z1933,Z5657,Z1933,Z1933⟩,⟨(R u113 Z2738 113),Z6579,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z377,Z3747,(R Z7178 u82 82),Z377⟩,⟨Z1202,(R Z4936 u76 76),Z7832,Z1202⟩,⟨Z2131,(R Z5958 u68 68),Z2131,Z2131⟩,⟨(R Z2911 u88 88),(R Z6745 u68 68),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4076 u76 76),Z7385,(R u15 Z621 15)⟩,⟨Z1478,(R (R Z5163 u102 102) u124 124),Z1478,Z1478⟩,⟨Z2316,(R Z6103 u82 82),Z2316,Z2316⟩,⟨(R u127 Z3154 127),(R Z6827 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4532,Z7568,(R u79 Z751 79)⟩,⟨Z1758,(R (R Z5430 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u113 Z2532 113),(R Z6354 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6931,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z6980,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4664,Z7614,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z5515 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2570 113),Z6411,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,Z7109,(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),(R Z4870 u102 102),Z7740,(R Z1045 u22 22)⟩,⟨Z2004,(R Z5795 u102 102),Z2004,Z2004⟩,⟨(R u86 Z2794 86),Z6643,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R Z7218 u82 82),(R u65 Z440 65)⟩,⟨Z1343,(R Z4986 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2152 44),(R Z6007 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2961,(R Z6770 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z688,Z4194,(R Z7498 u88 88),Z688⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5223 u26 26) u90 90),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2356,Z6162,Z2356,Z2356⟩,⟨Z3211,(R Z6849 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7006,(R u65 Z32 65)⟩,⟨Z939,(R Z4746 u76 76),Z7649,Z939⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2633 113),Z6499,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3665,Z7129,(R Z295 u102 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4892 u124 124),Z7763,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u36 Z2042 36),(R Z5821 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2849 127),Z6707,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3877,(R Z7256 u82 82),(R Z485 u26 26)⟩,⟨Z1390,(R Z5039 u76 76),Z1390,Z1390⟩,⟨(R Z2184 u108 108),Z6042,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3016 u90 90),(R (R Z6793 u68 68) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z710,Z4368,(R Z7524 u88 88),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5260,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u112 Z2387 112),(R Z6207 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3227,(R Z6868 u68 68),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3514,Z7035,(R (R Z87 u68 68) u82 82)⟩,⟨Z971,Z4778,Z7677,Z971⟩,⟨(R Z1918 u102 102),(R (R (R Z5575 u26 26) u90 90) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2696 u100 100),Z6547,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3704,Z7157,(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R Z4922 u76 76),Z7805,(R Z1177 u88 88)⟩,⟨Z2109,Z5854,Z2109,Z2109⟩,⟨Z2886,(R Z6732 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z555 79),Z4008,(R Z7310 u88 88),(R u79 Z555 79)⟩,⟨(R Z1420 u26 26),(R (R Z5108 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u44 Z2246 44),Z6075,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u44 Z3085 44),(R Z6812 u68 68),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4418 u26 26) u90 90),(R Z7545 u88 88),(R u15 Z732 15)⟩,⟨Z1659,(R Z5301 u124 124),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6310,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6894,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3561,(R Z7084 u88 88),(R u36 Z160 36)⟩,⟨Z987,(R (R (R Z4817 u26 26) u90 90) u102 102),Z7706,Z987⟩,⟨Z1937,(R Z5719 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2745 113),Z6591,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z394,Z3765,(R (R Z7188 u82 82) u88 88),Z394⟩,⟨(R Z1206 u22 22),(R Z4960 u76 76),Z7841,(R Z1206 u22 22)⟩,⟨Z2136,(R (R Z5963 u68 68) u82 82),Z2136,Z2136⟩,⟨(R u49 Z2920 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4088 u76 76) u102 102),(R Z7401 u88 88),(R u15 Z634 15)⟩,⟨Z1482,Z5169,Z1482,Z1482⟩,⟨Z2326,(R Z6115 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6831 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4546 u124 124),Z7591,(R u15 Z759 15)⟩,⟨(R Z1762 u100 100),Z5457,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2536 113),(R Z6363 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6950 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z6986,(R u65 Z20 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4704 u124 124),Z7622,(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z1821 36),(R (R Z5521 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2593 u82 82),Z6426,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z262,Z3632,Z7114,Z262⟩,⟨(R u86 Z1051 86),(R Z4875 u102 102),Z7745,(R u86 Z1051 86)⟩,⟨Z2010,(R (R Z5800 u102 102) u124 124),Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z6662,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R Z7227 u82 82),(R u65 Z449 65)⟩,⟨Z1364,(R Z5006 u76 76),Z1364,Z1364⟩,⟨Z2156,(R Z6018 u68 68),Z2156,Z2156⟩,⟨Z2986,(R Z6777 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z692,Z4212,(R Z7504 u88 88),Z692⟩,⟨(R u86 Z1535 86),(R (R Z5228 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2366,(R Z6175 u82 82),Z2366,Z2366⟩,⟨Z3215,(R Z6854 u68 68),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,Z7013,(R u1 Z37 1)⟩,⟨Z949,(R (R Z4754 u26 26) u90 90),Z7657,Z949⟩,⟨(R u36 Z1837 36),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2645,Z6518,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z315 15),Z3672,Z7134,(R u15 Z315 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4897,Z7767,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u112 Z2064 112),(R Z5826 u124 124),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2859,(R (R Z6717 u68 68) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z507 u76 76),Z3881,(R Z7270 u82 82),(R Z507 u76 76)⟩,⟨Z1399,(R Z5048 u76 76),Z1399,Z1399⟩,⟨(R Z2188 u108 108),Z6050,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6797 u68 68) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z714,(R (R Z4378 u26 26) u90 90),(R Z7529 u88 88),Z714⟩,⟨Z1617,(R Z5266 u124 124),Z1617,Z1617⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6878 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,(R Z7041 u82 82),(R u1 Z92 1)⟩,⟨Z975,Z4783,Z7685,Z975⟩,⟨Z1923,(R (R Z5585 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2700,Z6558,Z2700,Z2700⟩⟩,⟨⟨Z359,Z3733,Z7167,Z359⟩,⟨Z1188,(R Z4926 u76 76),Z7816,Z1188⟩,⟨Z2115,Z5861,Z2115,Z2115⟩,⟨Z2897,(R Z6736 u68 68),Z2897,Z2897⟩⟩,⟨⟨Z568,Z4040,(R Z7319 u88 88),Z568⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5114 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6087,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3093,(R Z6818 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z741 15),(R Z4464 u124 124),(R Z7554 u88 88),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6327,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6905 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3579,(R Z7088 u88 88),(R u1 Z200 1)⟩,⟨Z992,(R (R Z4821 u26 26) u90 90),Z7715,Z992⟩,⟨Z1941,Z5727,Z1941,Z1941⟩,⟨Z2767,Z6603,Z2767,Z2767⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3774,(R (R Z7202 u82 82) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R Z1257 u26 26),(R (R (R Z4967 u26 26) u76 76) u90 90),Z7852,(R Z1257 u26 26)⟩,⟨(R u44 Z2140 44),(R Z5982 u68 68),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2929 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4100 u76 76),Z7444,(R u79 Z648 79)⟩,⟨Z1494,Z5180,Z1494,Z1494⟩,⟨Z2330,Z6130,Z2330,Z2330⟩,⟨Z3182,(R Z6836 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z764 15),(R Z4593 u102 102),Z7596,(R u15 Z764 15)⟩,⟨(R u36 Z1771 36),Z5463,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2542 49),(R Z6374 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6955 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6994,(R u65 Z24 65)⟩,⟨Z917,(R Z4733 u76 76),Z7631,Z917⟩,⟨(R u36 Z1825 36),(R (R Z5526 u26 26) u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2606 49),Z6454,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3641,Z7118,(R Z272 u22 22)⟩,⟨(R u86 Z1058 86),(R Z4881 u124 124),Z7750,(R u86 Z1058 86)⟩,⟨(R Z2028 u111 111),(R (R Z5805 u102 102) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z2824 63),Z6689,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z459,Z3858,(R Z7235 u82 82),Z459⟩,⟨Z1371,(R (R Z5022 u76 76) u102 102),Z1371,Z1371⟩,⟨Z2170,(R Z6025 u68 68),Z2170,Z2170⟩,⟨(R Z2990 u26 26),(R Z6783 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z702,Z4328,(R Z7509 u88 88),Z702⟩,⟨(R u86 Z1546 86),(R (R Z5234 u26 26) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2370 u48 48),(R Z6190 u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3219,(R Z6859 u68 68),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7018,(R u1 Z41 1)⟩,⟨Z960,(R Z4766 u124 124),Z7664,Z960⟩,⟨Z1885,(R (R Z5560 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u36 Z2664 36),Z6530,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3680,Z7143,(R u79 Z328 79)⟩,⟨Z1133,(R (R (R Z4907 u26 26) u76 76) u90 90),Z7779,Z1133⟩,⟨(R (R Z2079 u100 100) u102 102),Z5831,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2874,(R Z6722 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3886,(R Z7280 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1403,Z5065,Z1403,Z1403⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z718,(R (R Z4392 u26 26) u90 90),(R Z7535 u88 88),Z718⟩,⟨Z1631,(R Z5282 u102 102),Z1631,Z1631⟩,⟨(R u112 Z2495 112),(R Z6230 u82 82),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u63 Z3244 63),(R Z6882 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R Z7051 u82 82),(R u65 Z127 65)⟩,⟨Z979,(R Z4804 u102 102),Z7690,Z979⟩,⟨Z1929,Z5605,Z1929,Z1929⟩,⟨(R u113 Z2727 113),Z6566,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z370,Z3741,Z7171,Z370⟩,⟨Z1192,(R Z4931 u76 76),Z7828,Z1192⟩,⟨Z2122,Z5915,Z2122,Z2122⟩,⟨(R Z2907 u88 88),(R Z6740 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4064 u76 76),Z7355,(R u44 Z581 44)⟩,⟨Z1447,(R Z5146 u124 124),Z1447,Z1447⟩,⟨(R (R u44 Z2265 44) u48 48),Z6095,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u63 Z3140 63),(R Z6822 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4512,(R Z7563 u88 88),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5424 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6342,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z6913 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3595,(R Z7094 u88 88),(R u65 Z221 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4827,Z7730,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1945,Z5738,Z1945,Z1945⟩,⟨(R Z2777 u22 22),Z6618,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3814,(R (R Z7207 u82 82) u88 88),(R u1 Z411 1)⟩,⟨Z1274,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1274,Z1274⟩,⟨Z2144,(R Z5991 u68 68),Z2144,Z2144⟩,⟨(R u113 Z2943 113),(R (R Z6757 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4120 u76 76),Z7471,(R u79 Z659 79)⟩,⟨Z1499,Z5211,Z1499,Z1499⟩,⟨Z2341,Z6138,Z2341,Z2341⟩,⟨Z3196,(R Z6840 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4602 u102 102),Z7602,(R u112 (R u79 Z788 79) 112)⟩,⟨Z1785,Z5491,Z1785,Z1785⟩,⟨(R u49 Z2546 49),(R Z6387 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3342,Z6964,Z3342,Z3342⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z6975,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4648,Z7609,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z5509 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2551 49),Z6402,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7104,(R u65 Z233 65)⟩,⟨Z1037,Z4853,Z7737,Z1037⟩,⟨Z1999,(R Z5790 u102 102),Z1999,Z1999⟩,⟨(R u86 Z2788 86),Z6631,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z426 1),Z3827,(R (R Z7213 u82 82) u88 88),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2149 44),(R Z6002 u68 68),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2955 113),(R (R Z6765 u68 68) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z677,Z4164,Z7488,Z677⟩,⟨Z1516,(R Z5220 u124 124),Z1516,Z1516⟩,⟨(R Z2347 u111 111),Z6155,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3208,(R Z6846 u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z7000,(R u65 Z29 65)⟩,⟨Z936,(R (R Z4742 u76 76) u102 102),Z7645,Z936⟩,⟨(R u36 Z1830 36),(R (R (R Z5533 u26 26) u90 90) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2623 113),Z6483,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3651,Z7125,(R u86 Z285 86)⟩,⟨(R u86 Z1111 86),(R Z4887 u124 124),Z7756,(R u86 Z1111 86)⟩,⟨Z2034,(R (R Z5816 u102 102) u124 124),Z2034,Z2034⟩,⟨(R u127 Z2841 127),Z6698,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3873,(R Z7250 u82 82),(R Z482 u26 26)⟩,⟨Z1387,(R Z5031 u76 76),Z1387,Z1387⟩,⟨Z2181,(R Z6034 u82 82),Z2181,Z2181⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6790 u68 68),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z707,Z4360,(R Z7520 u88 88),Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5250,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2380,(R Z6199 u82 82),Z2380,Z2380⟩,⟨Z3224,(R Z6865 u68 68),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z7031,(R u65 Z66 65)⟩,⟨Z967,(R Z4775 u102 102),Z7671,Z967⟩,⟨Z1897,(R (R (R Z5570 u26 26) u90 90) u124 124),Z1897,Z1897⟩,⟨Z2686,Z6539,Z2686,Z2686⟩⟩,⟨⟨(R u79 Z341 79),Z3697,Z7154,(R u79 Z341 79)⟩,⟨Z1167,(R Z4915 u76 76),Z7795,Z1167⟩,⟨Z2105,Z5844,Z2105,Z2105⟩,⟨Z2883,(R Z6729 u68 68),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z3994 u26 26) u90 90),(R Z7291 u82 82),(R u15 Z530 15)⟩,⟨Z1414,(R (R Z5104 u26 26) u90 90),Z1414,Z1414⟩,⟨(R Z2241 u111 111),Z6070,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3068 u124 124),(R Z6809 u68 68),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z723,(R (R (R Z4414 u26 26) u90 90) u124 124),(R Z7542 u88 88),Z723⟩,⟨Z1655,Z5293,Z1655,Z1655⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6295 u88 88),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u127 Z3252 127),Z6890,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3557,Z7080,(R u36 Z150 36)⟩,⟨Z984,(R (R Z4813 u26 26) u90 90),Z7698,Z984⟩,⟨Z1934,(R (R Z5678 u102 102) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2739 113),Z6587,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z378,Z3749,(R Z7181 u82 82),Z378⟩,⟨(R Z1203 u22 22),(R (R (R Z4952 u26 26) u76 76) u90 90),Z7837,(R Z1203 u22 22)⟩,⟨Z2133,(R Z5959 u68 68),Z2133,Z2133⟩,⟨Z2912,(R Z6746 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z622 15),(R Z4078 u76 76),Z7392,(R u15 Z622 15)⟩,⟨Z1479,(R Z5164 u102 102),Z1479,Z1479⟩,⟨Z2317,Z6107,Z2317,Z2317⟩,⟨(R u127 Z3162 127),(R Z6828 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4536,Z7588,(R u79 Z752 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5432,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),(R Z6355 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z6947 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z6981,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4668 u124 124),Z7615,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R (R Z5518 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u113 Z2572 113),Z6414,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z247,Z3618,Z7110,Z247⟩,⟨(R Z1046 u22 22),(R Z4871 u102 102),Z7741,(R Z1046 u22 22)⟩,⟨Z2006,(R Z5796 u102 102),Z2006,Z2006⟩,⟨(R u86 Z2797 86),Z6647,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3832,(R Z7219 u82 82),(R u65 Z441 65)⟩,⟨Z1344,(R (R Z4989 u76 76) u124 124),Z1344,Z1344⟩,⟨Z2153,(R Z6014 u68 68),Z2153,Z2153⟩,⟨Z2965,(R Z6772 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z689,Z4196,(R Z7499 u88 88),Z689⟩,⟨(R u86 Z1528 86),(R (R Z5224 u26 26) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2357,Z6163,Z2357,Z2357⟩,⟨Z3212,(R Z6850 u68 68),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7007,(R u65 Z34 65)⟩,⟨Z940,(R Z4748 u76 76),Z7650,Z940⟩,⟨(R u36 Z1834 36),(R (R Z5541 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2634 113),Z6502,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z300,Z3666,Z7130,Z300⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4893,Z7764,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2043 36),Z5822,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2850 127),Z6711,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z492,Z3878,(R Z7262 u82 82),Z492⟩,⟨Z1392,(R (R Z5040 u76 76) u124 124),Z1392,Z1392⟩,⟨(R Z2185 u108 108),Z6043,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z6794 u68 68) u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z711,(R (R Z4372 u26 26) u90 90),(R Z7525 u88 88),Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5261,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u112 Z2390 112),(R Z6210 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3228,(R Z6870 u68 68),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z7036,Z88⟩,⟨Z972,Z4779,Z7682,Z972⟩,⟨(R Z1919 u102 102),(R (R (R Z5579 u26 26) u90 90) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6554,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z349,Z3706,Z7159,Z349⟩,⟨(R Z1179 u88 88),(R (R (R Z4923 u26 26) u76 76) u90 90),Z7812,(R Z1179 u88 88)⟩,⟨Z2110,(R Z5855 u124 124),Z2110,Z2110⟩,⟨Z2888,(R Z6733 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z556 79),Z4022,(R Z7313 u88 88),(R u79 Z556 79)⟩,⟨Z1425,(R (R Z5110 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6078,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3086,(R Z6814 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4420 u26 26) u90 90),(R Z7549 u88 88),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5310 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6311,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z6898,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3572,(R Z7085 u88 88),(R u36 Z161 36)⟩,⟨Z988,(R (R Z4818 u26 26) u90 90),Z7709,Z988⟩,⟨Z1938,(R Z5722 u102 102),Z1938,Z1938⟩,⟨Z2750,Z6595,Z2750,Z2750⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3769,(R Z7189 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨Z1235,(R Z4963 u76 76),Z7842,Z1235⟩,⟨(R u44 Z2137 44),(R (R Z5974 u68 68) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2921 49),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4092 u76 76),(R Z7404 u88 88),(R u79 Z645 79)⟩,⟨Z1490,Z5172,Z1490,Z1490⟩,⟨Z2327,Z6118,Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z6832 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4548 u124 124),Z7593,(R u15 Z760 15)⟩,⟨(R Z1763 u102 102),Z5458,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2537 113),(R Z6367 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z6951 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,Z6989,(R u65 Z21 65)⟩,⟨(R Z887 u22 22),Z4708,Z7627,(R Z887 u22 22)⟩,⟨(R u36 Z1822 36),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2594,Z6434,Z2594,Z2594⟩⟩,⟨⟨(R Z268 u22 22),Z3635,Z7115,(R Z268 u22 22)⟩,⟨(R u86 Z1052 86),Z4876,Z7746,(R u86 Z1052 86)⟩,⟨(R Z2024 u111 111),(R Z5801 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z2815 63),Z6663,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3849,(R Z7228 u82 82),(R u65 Z450 65)⟩,⟨Z1366,(R Z5007 u76 76),Z1366,Z1366⟩,⟨Z2167,(R Z6019 u68 68),Z2167,Z2167⟩,⟨(R Z2987 u26 26),(R Z6778 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z693,Z4242,(R Z7505 u88 88),Z693⟩,⟨(R u86 Z1540 86),(R (R Z5229 u26 26) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2367,(R (R Z6178 u82 82) u88 88),Z2367,Z2367⟩,⟨Z3216,(R Z6855 u68 68),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z7014,(R u1 Z38 1)⟩,⟨Z950,Z4757,Z7659,Z950⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R (R (R Z5557 u26 26) u90 90) u102 102) u124 124),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2647,Z6519,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z317 15),Z3675,Z7135,(R u15 Z317 15)⟩,⟨Z1129,(R Z4901 u124 124),Z7768,Z1129⟩,⟨(R u112 Z2065 112),Z5827,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2863,(R Z6719 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3882,(R Z7271 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1400,(R (R Z5054 u76 76) u124 124),Z1400,Z1400⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R (R Z6798 u68 68) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z715,(R (R Z4380 u26 26) u90 90),(R Z7530 u88 88),Z715⟩,⟨Z1627,Z5267,Z1627,Z1627⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6879 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R Z7042 u82 82),(R u1 Z104 1)⟩,⟨Z976,(R (R Z4799 u26 26) u90 90),Z7687,Z976⟩,⟨Z1925,(R (R (R Z5586 u26 26) u90 90) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2706 49),Z6559,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z365,Z3735,Z7168,Z365⟩,⟨Z1189,(R (R Z4928 u76 76) u102 102),Z7817,Z1189⟩,⟨Z2116,(R Z5862 u124 124),Z2116,Z2116⟩,⟨Z2899,(R Z6737 u68 68),Z2899,Z2899⟩⟩,⟨⟨(R u44 Z569 44),(R Z4044 u124 124),Z7322,(R u44 Z569 44)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5116,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6090,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3126 63),(R Z6819 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4472,(R Z7556 u88 88),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5419 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6334,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6907 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3585,(R Z7091 u88 88),(R u1 Z201 1)⟩,⟨Z1005,(R (R Z4823 u26 26) u90 90),Z7716,Z1005⟩,⟨Z1942,Z5732,Z1942,Z1942⟩,⟨Z2770,Z6607,Z2770,Z2770⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3794,(R (R Z7203 u82 82) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z1259 u26 26),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2141,(R Z5983 u68 68),Z2141,Z2141⟩,⟨(R u49 Z2930 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4104 u76 76),Z7450,(R u79 Z656 79)⟩,⟨Z1495,(R Z5181 u124 124),Z1495,Z1495⟩,⟨Z2331,Z6131,Z2331,Z2331⟩,⟨Z3188,(R Z6837 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z766 15),(R Z4594 u102 102),Z7597,(R u15 Z766 15)⟩,⟨(R u36 Z1772 36),(R Z5478 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2543 49),(R Z6375 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z6956 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z6995,(R u65 Z25 65)⟩,⟨Z922,(R Z4734 u76 76),Z7640,Z922⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5527 u26 26) u90 90),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2609 49),Z6455,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3642,Z7119,(R Z273 u22 22)⟩,⟨(R u86 Z1059 86),Z4882,Z7751,(R u86 Z1059 86)⟩,⟨(R Z2029 u111 111),(R Z5806 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z2826 63),Z6690,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z460,Z3861,(R Z7237 u82 82),Z460⟩,⟨Z1375,(R (R Z5023 u76 76) u102 102),Z1375,Z1375⟩,⟨Z2171,(R Z6026 u68 68),Z2171,Z2171⟩,⟨(R Z2991 u26 26),(R Z6784 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z703,(R Z4336 u102 102),(R Z7510 u88 88),Z703⟩,⟨(R Z1549 u90 90),Z5236,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2371 u48 48),(R Z6191 u82 82),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3220,(R Z6860 u68 68),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,Z7019,(R u1 Z42 1)⟩,⟨Z961,Z4769,Z7665,Z961⟩,⟨Z1892,(R (R (R Z5564 u26 26) u90 90) u124 124),Z1892,Z1892⟩,⟨(R u36 Z2666 36),Z6531,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3682,Z7144,(R u79 Z331 79)⟩,⟨Z1141,(R Z4908 u76 76),Z7784,Z1141⟩,⟨Z2083,(R Z5835 u124 124),Z2083,Z2083⟩,⟨Z2875,(R Z6723 u68 68),Z2875,Z2875⟩⟩,⟨⟨Z512,(R Z3974 u76 76),(R Z7282 u82 82),Z512⟩,⟨Z1404,Z5070,Z1404,Z1404⟩,⟨(R (R Z2236 u108 108) u111 111),Z6063,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3057 127),(R (R Z6803 u68 68) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z719,(R (R Z4396 u26 26) u90 90),(R Z7536 u88 88),Z719⟩,⟨Z1644,Z5285,Z1644,Z1644⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z6231 u82 82),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u63 Z3247 63),(R Z6883 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R Z7052 u82 82),(R u65 Z128 65)⟩,⟨Z980,Z4806,Z7691,Z980⟩,⟨Z1930,(R Z5606 u124 124),Z1930,Z1930⟩,⟨(R u113 Z2731 113),Z6567,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z372,Z3742,Z7172,Z372⟩,⟨Z1199,(R Z4932 u76 76),Z7829,Z1199⟩,⟨Z2125,(R Z5954 u68 68),Z2125,Z2125⟩,⟨(R Z2908 u88 88),(R Z6741 u68 68),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7359,(R u44 Z585 44)⟩,⟨Z1452,(R Z5158 u102 102),Z1452,Z1452⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6823 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4520 u102 102),(R Z7564 u88 88),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z5425 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6346,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z6914 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3596,Z7097,(R u65 Z225 65)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4835,Z7731,(R (R Z1020 u68 68) u82 82)⟩,⟨Z1946,Z5740,Z1946,Z1946⟩,⟨(R Z2778 u22 22),Z6619,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R (R Z7208 u82 82) u88 88),(R u1 Z414 1)⟩,⟨Z1280,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1280,Z1280⟩,⟨Z2145,(R Z5994 u68 68),Z2145,Z2145⟩,⟨(R u113 Z2946 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4122,Z7476,(R u79 Z660 79)⟩,⟨Z1500,(R Z5213 u102 102),Z1500,Z1500⟩,⟨(R Z2342 u111 111),Z6139,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3198,(R Z6841 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z792 79),(R Z4604 u102 102),Z7604,(R u79 Z792 79)⟩,⟨Z1791,(R Z5492 u124 124),Z1791,Z1791⟩,⟨(R u49 Z2547 49),(R Z6390 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3343,Z6968,Z3343,Z3343⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z6978,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4652,Z7611,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5510 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2568 113),Z6406,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,Z7107,(R u65 Z237 65)⟩,⟨Z1038,Z4856,Z7738,Z1038⟩,⟨Z2001,(R Z5791 u102 102),Z2001,Z2001⟩,⟨Z2790,Z6638,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z434 65),Z3829,(R (R Z7214 u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1287,(R Z4980 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2150 44),(R Z6003 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2956 113),(R Z6767 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z682,Z4168,(R Z7489 u88 88),Z682⟩,⟨(R (R Z1522 u22 22) u26 26),Z5221,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2348,Z6158,Z2348,Z2348⟩,⟨Z3209,(R Z6847 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,Z7001,(R u65 Z30 65)⟩,⟨Z937,(R Z4744 u76 76),Z7646,Z937⟩,⟨(R u36 Z1831 36),(R (R Z5535 u26 26) u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2624 113),Z6494,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3661,Z7126,(R u86 Z287 86)⟩,⟨(R u86 Z1112 86),Z4889,Z7757,(R u86 Z1112 86)⟩,⟨(R u36 Z2036 36),Z5817,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),Z6699,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3874,(R Z7254 u82 82),(R Z483 u26 26)⟩,⟨Z1388,(R Z5036 u76 76),Z1388,Z1388⟩,⟨Z2182,(R Z6035 u82 82),Z2182,Z2182⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6791 u68 68),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z708,(R Z4362 u124 124),(R Z7522 u88 88),Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5255,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2381,(R Z6202 u82 82),Z2381,Z2381⟩,⟨Z3225,(R Z6866 u68 68),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7032,(R u65 Z68 65)⟩,⟨Z969,Z4776,Z7672,Z969⟩,⟨Z1911,(R (R Z5571 u26 26) u90 90),Z1911,Z1911⟩,⟨(R (R Z2694 u100 100) u124 124),Z6543,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z3701,Z7155,(R u79 Z343 79)⟩,⟨Z1168,(R Z4916 u76 76),Z7800,Z1168⟩,⟨Z2107,(R Z5845 u124 124),Z2107,Z2107⟩,⟨Z2884,(R Z6730 u68 68),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3996 u26 26) u90 90),(R Z7292 u82 82),(R u79 Z550 79)⟩,⟨(R Z1415 u26 26),(R (R (R Z5106 u26 26) u90 90) u102 102),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6071,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u44 Z3074 44),(R Z6810 u68 68),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4415 u26 26) u90 90) u124 124),(R Z7543 u88 88),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),Z5295,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2509 49),Z6298,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6891,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z7081,Z158⟩,⟨Z985,(R (R Z4814 u26 26) u90 90),Z7702,Z985⟩,⟨Z1935,(R Z5679 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2743 113),Z6589,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z379,Z3756,(R Z7185 u82 82),Z379⟩,⟨(R Z1204 u22 22),(R Z4955 u76 76),Z7839,(R Z1204 u22 22)⟩,⟨Z2134,(R (R Z5961 u68 68) u82 82),Z2134,Z2134⟩,⟨(R u49 Z2914 49),(R Z6747 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4080 u76 76),Z7395,(R u15 Z631 15)⟩,⟨Z1480,Z5166,Z1480,Z1480⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z6829 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4542,Z7589,(R u79 Z754 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5440,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),(R Z6358 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6948 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,Z6983,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4672,Z7617,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1819 36),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2573 113),Z6415,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z256,Z3619,Z7111,Z256⟩,⟨(R Z1048 u22 22),(R Z4873 u102 102),Z7742,(R Z1048 u22 22)⟩,⟨Z2007,(R Z5797 u102 102),Z2007,Z2007⟩,⟨(R Z2800 u102 102),Z6651,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R Z7220 u82 82),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z5003 u76 76) u102 102),Z1350,Z1350⟩,⟨Z2154,(R Z6015 u68 68),Z2154,Z2154⟩,⟨Z2966,(R Z6773 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z690,Z4206,(R Z7502 u88 88),Z690⟩,⟨Z1530,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1530,Z1530⟩,⟨Z2358,Z6166,Z2358,Z2358⟩,⟨Z3213,(R Z6852 u68 68),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7009,Z35⟩,⟨Z941,(R (R Z4749 u76 76) u124 124),Z7651,Z941⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2635 113),Z6503,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3668,Z7131,(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4895,Z7765,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2046,Z5823,Z2046,Z2046⟩,⟨(R u127 Z2852 127),(R Z6713 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z503,Z3879,(R Z7268 u82 82),Z503⟩,⟨Z1393,(R Z5042 u76 76),Z1393,Z1393⟩,⟨(R Z2186 u108 108),(R Z6046 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3018,(R (R Z6795 u68 68) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z712,(R (R Z4374 u26 26) u90 90),(R Z7527 u88 88),Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5262,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2393,(R Z6211 u82 82),Z2393,Z2393⟩,⟨Z3229,(R Z6871 u68 68),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R Z7037 u82 82),(R u1 Z90 1)⟩,⟨Z973,Z4781,Z7683,Z973⟩,⟨(R Z1920 u102 102),(R (R Z5580 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6555,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z353,Z3729,Z7160,Z353⟩,⟨(R Z1180 u88 88),(R Z4924 u76 76),Z7813,(R Z1180 u88 88)⟩,⟨Z2112,Z5856,Z2112,Z2112⟩,⟨Z2891,(R (R Z6734 u68 68) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z557 79),Z4024,(R Z7314 u88 88),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5112 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6079,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u44 Z3087 44),(R Z6815 u68 68),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z735 15),Z4428,(R Z7550 u88 88),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5311,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z6315,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z6899,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z162,Z3575,(R Z7086 u88 88),Z162⟩,⟨Z989,(R (R Z4819 u26 26) u90 90),Z7710,Z989⟩,⟨Z1939,(R (R Z5723 u102 102) u124 124),Z1939,Z1939⟩,⟨Z2753,Z6599,Z2753,Z2753⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3771,(R Z7194 u82 82),(R (R Z402 u68 68) u88 88)⟩,⟨Z1248,(R (R Z4964 u76 76) u124 124),Z7849,Z1248⟩,⟨(R u44 Z2138 44),(R (R Z5975 u68 68) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2926 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4096 u76 76),(R Z7410 u88 88),(R u79 Z646 79)⟩,⟨Z1491,(R Z5176 u124 124),Z1491,Z1491⟩,⟨Z2328,Z6123,Z2328,Z2328⟩,⟨Z3175,(R Z6833 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z761 15),Z4552,Z7594,(R u15 Z761 15)⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨(R u113 Z2540 113),(R Z6370 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z6952 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z6992,(R u65 Z22 65)⟩,⟨(R Z888 u26 26),(R Z4724 u124 124),Z7628,(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5524 u26 26) u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2597 49),Z6442,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3637,Z7116,(R Z270 u22 22)⟩,⟨(R u86 Z1053 86),Z4877,Z7747,(R u86 Z1053 86)⟩,⟨(R Z2025 u111 111),(R Z5802 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z2820 63),Z6667,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R Z7231 u82 82),(R u65 Z452 65)⟩,⟨Z1369,(R Z5009 u76 76),Z1369,Z1369⟩,⟨Z2168,(R Z6022 u68 68),Z2168,Z2168⟩,⟨(R Z2988 u26 26),(R (R Z6779 u68 68) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z694,Z4244,(R Z7506 u88 88),Z694⟩,⟨(R u86 Z1541 86),(R (R Z5232 u26 26) u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2368,(R (R Z6179 u82 82) u88 88),Z2368,Z2368⟩,⟨Z3217,(R Z6856 u68 68),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z7015,(R u1 Z39 1)⟩,⟨Z951,Z4762,Z7660,Z951⟩,⟨Z1871,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1871,Z1871⟩,⟨(R u36 Z2655 36),Z6522,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3677,Z7136,(R u15 Z318 15)⟩,⟨Z1130,(R Z4903 u124 124),Z7773,Z1130⟩,⟨Z2066,Z5829,Z2066,Z2066⟩,⟨Z2871,(R Z6720 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3884,(R Z7275 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1401,(R (R Z5059 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u44 Z2191 44),Z6058,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3035 63),(R (R Z6799 u68 68) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z716,(R (R (R Z4386 u26 26) u90 90) u102 102),(R Z7532 u88 88),Z716⟩,⟨Z1629,(R Z5277 u102 102),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6880 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z113,Z3525,(R Z7046 u82 82),Z113⟩,⟨Z977,Z4800,Z7688,Z977⟩,⟨Z1927,(R Z5599 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2707 49),Z6562,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z366,Z3738,Z7169,Z366⟩,⟨Z1190,(R Z4929 u76 76),Z7820,Z1190⟩,⟨Z2119,(R Z5866 u124 124),Z2119,Z2119⟩,⟨Z2902,(R Z6738 u68 68),Z2902,Z2902⟩⟩,⟨⟨Z579,(R Z4052 u76 76),Z7340,Z579⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5125 u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u44 Z2258 44),Z6091,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3127 63),(R Z6820 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4488,(R Z7561 u88 88),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5420 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6335,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6909 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3589,(R Z7092 u88 88),(R u1 Z211 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z4824 u26 26) u90 90) u124 124),Z7717,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1943,Z5735,Z1943,Z1943⟩,⟨(R Z2775 u22 22),Z6614,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z406,Z3810,(R (R Z7205 u82 82) u88 88),Z406⟩,⟨(R Z1260 u26 26),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2142,(R Z5986 u68 68),Z2142,Z2142⟩,⟨(R u49 Z2932 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4112 u76 76),Z7458,(R u79 Z657 79)⟩,⟨Z1496,Z5182,Z1496,Z1496⟩,⟨Z2338,Z6134,Z2338,Z2338⟩,⟨Z3194,(R Z6838 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z786 79),(R Z4596 u102 102),Z7599,(R u79 Z786 79)⟩,⟨(R u36 Z1773 36),Z5483,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2544 49),(R Z6379 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R Z6957 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,Z6997,(R u65 Z26 65)⟩,⟨Z924,(R Z4736 u76 76),Z7642,Z924⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5529 u26 26) u90 90),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2610 49),Z6462,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z3644,Z7120,Z275⟩,⟨Z1063,Z4883,Z7752,Z1063⟩,⟨Z2030,(R Z5808 u102 102),Z2030,Z2030⟩,⟨(R u127 Z2834 127),Z6691,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z472,Z3864,(R Z7245 u82 82),Z472⟩,⟨Z1376,(R (R Z5024 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2172,(R Z6027 u68 68),Z2172,Z2172⟩,⟨Z2997,(R Z6785 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z704,Z4340,(R Z7511 u88 88),Z704⟩,⟨Z1553,Z5244,Z1553,Z1553⟩,⟨(R u112 Z2375 112),(R Z6194 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3221,(R Z6861 u68 68),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7020,(R u1 Z43 1)⟩,⟨Z964,(R (R Z4770 u26 26) u90 90),Z7666,Z964⟩,⟨Z1893,(R (R Z5565 u26 26) u90 90),Z1893,Z1893⟩,⟨(R u36 Z2667 36),Z6534,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3684,Z7149,(R u79 Z334 79)⟩,⟨Z1142,(R Z4910 u76 76),Z7791,Z1142⟩,⟨Z2084,Z5840,Z2084,Z2084⟩,⟨Z2878,(R Z6724 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z517 15),(R Z3976 u76 76),(R Z7287 u82 82),(R u15 Z517 15)⟩,⟨Z1411,(R (R Z5088 u26 26) u90 90),Z1411,Z1411⟩,⟨(R (R Z2237 u108 108) u111 111),Z6066,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z6804 u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z720,(R (R Z4400 u26 26) u90 90),(R Z7537 u88 88),Z720⟩,⟨Z1645,Z5287,Z1645,Z1645⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z6246,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u127 Z3248 127),(R Z6884 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R Z7054 u88 88),(R u65 Z129 65)⟩,⟨Z981,Z4807,Z7694,Z981⟩,⟨Z1931,(R (R Z5623 u102 102) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2732 113),Z6571,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z375,Z3745,(R (R Z7174 u82 82) u88 88),Z375⟩,⟨Z1200,(R Z4934 u76 76),Z7830,Z1200⟩,⟨Z2128,(R Z5955 u68 68),Z2128,Z2128⟩,⟨(R Z2909 u88 88),(R Z6742 u68 68),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z586,(R (R (R Z4068 u26 26) u76 76) u90 90),Z7367,Z586⟩,⟨Z1470,(R Z5159 u102 102),Z1470,Z1470⟩,⟨Z2300,Z6099,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6825 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4524,(R Z7565 u88 88),(R u79 Z748 79)⟩,⟨(R u36 Z1723 36),(R (R Z5428 u26 26) u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2530 113),Z6347,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z6915 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3598,Z7098,(R u65 Z226 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4847 u124 124),Z7733,(R (R Z1021 u68 68) u88 88)⟩,⟨Z1950,(R Z5741 u124 124),Z1950,Z1950⟩,⟨(R Z2779 u22 22),Z6622,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3817,(R (R Z7209 u82 82) u88 88),(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2146,(R Z5995 u68 68),Z2146,Z2146⟩,⟨(R u113 Z2947 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z669,(R (R Z4134 u26 26) u90 90),Z7483,Z669⟩,⟨Z1503,Z5215,Z1503,Z1503⟩,⟨(R Z2343 u111 111),Z6143,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3199,(R Z6842 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4616 u102 102) u124 124),Z7605,(R u112 (R u79 Z793 79) 112)⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨(R u49 Z2548 49),(R Z6391 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3345,Z6970,Z3345,Z3345⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35280 ok35280)
