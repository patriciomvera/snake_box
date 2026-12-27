import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 9002956972751445442630) (lf 57349)) (node (lf 6509830173) (lf 14362001443) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664705568800) (lf 16912449620) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 118756651761676) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9740061028098951421958) (lf 3391835) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 25841543503883) (lf 6715389541134645952528) (lf 25841543503883) (lf 25841543503883)) (node (lf 100949364644900102929465358) (lf 860290892853379092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 9002956945263654748180) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728584) (lf 756694357259911184) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1089973376620322978) (lf 95667980976156) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215052822) (lf 13959422032) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 134151559610406) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 13087604776) (lf 1269787) (lf 1269787)) (node (lf 1515702) (lf 123156845821996) (lf 1515702) (lf 1515702)) (node (lf 15101272273) (lf 1099008066416705644) (lf 15101272273) (lf 15101272273)) (node (lf 2023663) (lf 118760812511306) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3506479) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 963883583041880142) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1080977167783460942) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 801722100888141844) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 3228009) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 85766202163224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513262256791076880) (lf 105014769303588) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303419314385) (lf 13556596772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 1134996725959720976) (lf 5570207763) (lf 5570207763)) (node (lf 7852204069) (lf 10469965852) (lf 7852204069) (lf 7852204069)) (node (lf 66526963769431) (lf 882810542271004722) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 129753781469226) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 1008900885470511148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 927837185984954414) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 909801896485879816) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 134155988795496) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 138549404860500) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 1004400582565707784) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722712109) (lf 111060607123476) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 86321394720907) (lf 3309941) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884139) (lf 100063611633688) (lf 130304812884139) (lf 130304812884139)) (node (lf 63227757764691) (lf 129757338239012) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846332147) (lf 909828284765110308) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704425491) (lf 119859854393368) (lf 5704425491) (lf 5704425491)) (node (lf 101717107957927) (lf 100066832859176) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694811) (lf 1099000917242314812) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025498824900668) (lf 134152364916786) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10537312397) (lf 1008913531129298998) (lf 10537312397) (lf 10537312397)) (node (lf 68723570860061) (lf 100063611879478) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 7969876246530466807864) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 1135030264486920288) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712325) (lf 1004400582834143244) (lf 1712325) (lf 1712325)) (node (lf 16175177901) (lf 7231970434992514236436) (lf 16175177901) (lf 16175177901))) (node (node (lf 5301723143) (lf 3383707) (lf 5301723143) (lf 5301723143)) (node (lf 131403384971431) (lf 117653516222488) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 12819185706) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131093) (lf 972891874627551268) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558569) (lf 819749695819005996) (lf 35737953558569) (lf 35737953558569)) (node (lf 2072733) (lf 1098989367538040895) (lf 2072733) (lf 2072733)) (node (lf 9445872513900345131196) (lf 118759872987196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 138551150198956) (lf 1080987063388209216) (lf 138551150198956) (lf 138551150198956)) (node (lf 7986798663) (lf 9395535884) (lf 7986798663) (lf 7986798663)) (node (lf 3244315) (lf 9002983988851651575868) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 9002956974950468698186) (lf 155655)) (node (lf 4362346513) (lf 15033720928) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 14362280022) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 7231952416195958210572) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 756683911430455428) (lf 3375457) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 95667175669776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 1004411578487455764) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 828753594659684388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520417976457) (lf 89619861864464) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825623077) (lf 9297996768450533867548) (lf 3825623077) (lf 3825623077)) (node (lf 135804250415303) (lf 14967046232) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 8560136018197622521894) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 1080956277062393896) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 963864884029325356) (lf 1531963) (lf 1531963)) (node (lf 9445746397715736690848) (lf 6789032397843495747592) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1958079) (lf 115462680232016) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1008919579315667022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 9298240000213807661152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 945837291111481364) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 774711497837576216) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948559) (lf 105015977410596) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837136) (lf 15570108452) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10403094675) (lf 100066497314840) (lf 10403094675) (lf 10403094675)) (node (lf 7852236821) (lf 1080949679992766492) (lf 7852236821) (lf 7852236821)) (node (lf 53332287332377) (lf 1098983324385181746) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315739) (lf 7969822195638356869162) (lf 16846315739) (lf 16846315739))) (node (node (lf 10477894764999764770828) (lf 107214061338670) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227824150619963546) (lf 123156980039726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 1008923977362178134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1004418174752014344) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 127553281785876) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 129754989961386) (lf 117653516058648) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438002440724053245970) (lf 860285396503117862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 1098979471933243428) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704491029) (lf 138549404860440) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418983) (lf 113260972589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 14698569931) (lf 972885278027612228) (lf 14698569931) (lf 14698569931)) (node (lf 139105067180221) (lf 111063023042616) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270363) (lf 1135014320695902262) (lf 270363) (lf 270363)) (node (lf 35738221912093) (lf 131953878499386) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 134149546344456) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 9002956965054864048184) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3293521) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 702640708586242064) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712269) (lf 1004421473555382284) (lf 1712269) (lf 1712269)) (node (lf 9298240007368016167084) (lf 7305793440084505690132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 1080987063388209176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 12819251250) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554908754148) (lf 1098997064119549988) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159239) (lf 981874339434151964) (lf 12282159239) (lf 12282159239)) (node (lf 4362543145) (lf 837764092986343468) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 1062963868517261392) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 111063828348996) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 1597504) (lf 1269903) (lf 1269903)) (node (lf 138551150084252) (lf 13825114190) (lf 138551150084252) (lf 138551150084252)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 7969930296323065118788) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 9003074071839315427408) (lf 1138821)) (node (lf 15100813469) (lf 1597560) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 14630715482) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 8707709956493916209164) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 92368641532038) (lf 3490145) (lf 92368641532038) (lf 92368641532038)) (node (lf 129204361732267) (lf 113259361976336) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 1004421474092253204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323242064) (lf 828755793682972708) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 720655664502898824) (lf 89619862028304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058517) (lf 1080949679992602652) (lf 4094058517) (lf 4094058517)) (node (lf 8191327264458147414166) (lf 15839518828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 101166478721066) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361555) (lf 94568939257900) (lf 10537361555) (lf 10537361555)) (node (lf 67623924883483) (lf 1135001672419541036) (lf 67623924883483) (lf 67623924883483)) (node (lf 942183) (lf 6936642379230459625480) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 134154378182736) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 117660831105108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 122610042732607) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 91269397528596) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3285391) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 11543085080) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595473) (lf 122608834625572) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986913395) (lf 846774590507466788) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 13086752792) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950965997588) (lf 774711499179786280) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15034163414) (lf 1004418177973239864) (lf 15034163414) (lf 15034163414)) (node (lf 16846119099) (lf 9002983978956046925866) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478020867438799912972) (lf 13087719478) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 35738222026797) (lf 12214337590) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 93467615510536) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 7969876243231931924530) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 1135024766928781398) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712331) (lf 860268902083624972) (lf 1712331) (lf 1712331)) (node (lf 139104396091627) (lf 7231925398996240449556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611021453) (lf 3219847) (lf 11611021453) (lf 11611021453)) (node (lf 129754989961356) (lf 13825064984) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605092909203) (lf 1004411579695415334) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 1044938474622779428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10470203538) (lf 819744752848519196) (lf 10470203538) (lf 10470203538)) (node (lf 9076653869361651925142) (lf 123156577386536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386011) (lf 1099000917779185732) (lf 16980386011) (lf 16980386011)) (node (lf 141304224719037) (lf 127555697705016) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221207) (lf 927843788759089210) (lf 221207) (lf 221207)) (node (lf 8389107757) (lf 688192) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 8707691939896383438856) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 7969876248729490063420) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271623) (lf 3490133) (lf 13745036271623) (lf 13745036271623)) (node (lf 101166412513416) (lf 79170474541072) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906414733) (lf 860278798225293332) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 9002893894868871446548) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 10939293760) (lf 11745222791) (lf 11745222791)) (node (lf 3959873587) (lf 6346436651858344083484) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 12819333180) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16913440996) (lf 101166210285606) (lf 16913440996) (lf 16913440996))) (node (node (lf 48929945329673) (lf 89620667629596) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639529) (lf 94563637657644) (lf 8120639529) (lf 8120639529)) (node (lf 1827035) (lf 1004421478253002834) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 127556503011396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 131952334995520) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 9002983993249698086980) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 1459221259480481796) (lf 138553498501216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033582760) (lf 9002956940865608237068) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5033271307) (lf 3309923) (lf 5033271307) (lf 5033271307)) (node (lf 129205167022219) (lf 9664659472) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412305) (lf 1098983322371915796) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 12348489764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155233928) (lf 981874338628845584) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852154901) (lf 117658213859356) (lf 7852154901) (lf 7852154901)) (node (lf 1777753) (lf 860288695843356722) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 111062083518506) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 94568939421740) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 1008900882584829996) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 828737101985251336) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 127557845188696) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 123158389325908) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081278475) (lf 1004393985495842824) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 101165002326036) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 94566053412888) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353681) (lf 122609640030244) (lf 132506252353681) (lf 132506252353681)) (node (lf 8255332435) (lf 1044932977064558628) (lf 8255332435) (lf 8255332435))) (node (node (lf 7748434236364146507923) (lf 113262784528408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 9297933724652820332584) (lf 65424633258007) (lf 65424633258007)) (node (lf 15034163414) (lf 1004413780195098684) (lf 15034163414) (lf 15034163414)) (node (lf 14020102025499227619436) (lf 114361155321906) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 103914386186381) (lf 107214598209590) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124061) (lf 123157516910646) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 101164197019656) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7674692312553558081592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999399) (lf 1135026963804553306) (lf 57728185999399) (lf 57728185999399)) (node (lf 13624713357) (lf 12818939916) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 9002812830075578630164) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 3441021) (lf 3154255887) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 15033171992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 1004421475300212774) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415253) (lf 972885277557686308) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 89620667170844) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 8855364989270316662824) (lf 4362543159) (lf 4362543159)) (node (lf 16980336797) (lf 936859779543466058) (lf 16980336797) (lf 16980336797)) (node (lf 16980549869) (lf 108864268189756) (lf 16980549869) (lf 16980549869))) (node (node (lf 778263) (lf 1008908582051905594) (lf 778263) (lf 778263)) (node (lf 139100906021037) (lf 16107044928) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 666609713080860684) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 9002947960054632546364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962468488) (lf 85771570872336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 14966489108) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 7748569341049868779540) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 119857706909763) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 94568469331996) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 13154115652) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 114360350015526) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210772) (lf 819747502097350696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 113261241024556) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450662480) (lf 1062968266563772504) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 2105567) (lf 118760544075846) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 13825761358) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568160) (lf 14630469716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 108861046964236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 9002920943954426413126) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 9002983994349209714758) (lf 90117)) (node (lf 2214797329) (lf 14362632278) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 119861129461846) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 127552744914956) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740061028098951421956) (lf 3490139) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 58827026571307) (lf 774698305040252944) (lf 58827026571307) (lf 58827026571307)) (node (lf 100949364644900102929432590) (lf 1004406080929234964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 8707836061681529323540) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 774708755769425936) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 100066027552796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748167) (lf 14966980688) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 6936777503711955402790) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378259) (lf 107213658685480) (lf 1946378259) (lf 1946378259)) (node (lf 12416630952) (lf 131952938975276) (lf 12416630952) (lf 12416630952)) (node (lf 17248821465) (lf 5460866824533992112136) (lf 17248821465) (lf 17248821465)) (node (lf 2023647) (lf 127556905664586) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3522863) (lf 1335435) (lf 1335435)) (node (lf 3020234789) (lf 981897979403911246) (lf 3020234789) (lf 3020234789)) (node (lf 47834057990151) (lf 9298140911126400680014) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 846758097832935444) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 10469212184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 1564708) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9445818464107210014928) (lf 13959299108) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5570256915) (lf 107212852920344) (lf 5570256915) (lf 5570256915)) (node (lf 7852204053) (lf 138548935098396) (lf 7852204053) (lf 7852204053)) (node (lf 53332287348761) (lf 1004421476105519154) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 134151828045866) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 1080958479508570156) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 113261375242286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 936823494652755976) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 134156257230956) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 138551552344148) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 1004403881100640264) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 114359142055956) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 12482723864) (lf 130303739125901) (lf 130303739125901)) (node (lf 63228026216531) (lf 134153237332004) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 936849882931986468) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361877) (lf 131952334995480) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957911) (lf 819747499211669544) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 909834883244310596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 139105067245805) (lf 103366441533496) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12684861589) (lf 1080963977066709046) (lf 12684861589) (lf 12684861589)) (node (lf 4362575917) (lf 12482773050) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 118756383326216) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 9002893914660080746552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 1135039058432458864) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906513093) (lf 1004403881369075724) (lf 15906513093) (lf 15906513093)) (node (lf 16980484325) (lf 7969840197942238478356) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3408255) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 123151745450008) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 14966669354) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 1098992666072973348) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838921751) (lf 89620667334684) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 8264961094718503436332) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499271324) (lf 1099000918181838922) (lf 138553499271324) (lf 138553499271324)) (node (lf 1056887) (lf 127555966140476) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 524323) (lf 1564833) (lf 1564833)) (node (lf 138551150198940) (lf 123153356161088) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798631) (lf 846753699786424332) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 7969885260326791331908) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3375401) (lf 9002983996548232970314) (lf 155659)) (node (lf 6509830161) (lf 15033983072) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 138552827412566) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 7969822179145682452492) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 79174032212100) (lf 3408225) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532266470469812234) (lf 9664200720) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 909808494965243924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 846767993437601828) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 10939924496) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825623061) (lf 10469507100) (lf 3825623061) (lf 3825623061)) (node (lf 119311441649815) (lf 15571083368) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 9002857875967457067046) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959644179) (lf 1134999476013858856) (lf 3959644179) (lf 3959644179)) (node (lf 33539064487979) (lf 981879282807242796) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 7305541231908302716936) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 118761215164496) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1080977171206242382) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 122604673818632) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 972858889278357524) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 11274616856) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448465) (lf 122608163455012) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 15838576676) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013707411) (lf 107214597963800) (lf 12013707411) (lf 12013707411)) (node (lf 7852040213) (lf 8855401011470265925660) (lf 7852040213) (lf 7852040213)) (node (lf 66526426865689) (lf 1099000916571226162) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315707) (lf 8707709972986590625834) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478020867438799962132) (lf 1008913530592428078) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227823600260169882) (lf 131953073193006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 6936723444023752441864) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7231970451485188653106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 1080981569252753494) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129206509461643) (lf 1004421473286946824) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314407980) (lf 129752305074196) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940485) (lf 3506553) (lf 9731940485) (lf 9731940485)) (node (lf 129753983303820) (lf 123151745286168) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020455122562727954) (lf 1004400584578973734) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 882808885621522468) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980732527781374738436) (lf 138551552344088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 11274977320) (lf 135801968320663) (lf 135801968320663)) (node (lf 16846119115) (lf 1004421477313478724) (lf 16846119115) (lf 16846119115)) (node (lf 16980598973) (lf 114361557975096) (lf 16980598973) (lf 16980598973))) (node (node (lf 270359) (lf 102265520652346) (lf 270359) (lf 270359)) (node (lf 68723839311917) (lf 12483231802) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906709733) (lf 7231925392399170682888) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 8707836081472738623544) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 774698303697911824) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906513037) (lf 1099000914021089292) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 89619861889040) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 123153356161048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 14966734898) (lf 64327403610133) (lf 64327403610133)) (node (lf 16913441010) (lf 1062977062656868388) (lf 16913441010) (lf 16913441010))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 102266124582956) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 1062972121565462608) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 114362363281476) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 113260637044800) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 117661569302606) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 6789149493632830849036) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 9002947964452679057476) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 9002984000946279481426) (lf 1204357)) (node (lf 15100813457) (lf 16912449571) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 7969876222341210996748) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92368641532036) (lf 3514795) (lf 92368641532036) (lf 92368641532036)) (node (lf 102815948431499) (lf 9664364560) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 1062954525352886292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 846770192460890148) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7674566190327676371080) (lf 107212048072720) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852236851) (lf 1134992876326354972) (lf 7852236851) (lf 7852236851)) (node (lf 9076798002144061571222) (lf 16376127604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643491687329514818043960) (lf 103365502009386) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361547) (lf 11544059948) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 8265105209906579554348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 7231790284410349322248) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 118761349382226) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 119857706909780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1004379691844468744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 6936723450620822208532) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3375473) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124849165) (lf 94563637493784) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079633) (lf 111057050353700) (lf 16175079633) (lf 16175079633)) (node (lf 7852679251) (lf 882803388063301668) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 286744) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 94569274638376) (lf 1499191) (lf 1499191)) (node (lf 15034163414) (lf 1004421476508172344) (lf 15034163414) (lf 15034163414)) (node (lf 9298289549712696230074) (lf 101167015591986) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 927841589735833654) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 100061195796534) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 6789167505832317108232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 9002893911361545863218) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 1008926176385433690) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513099) (lf 105012755988492) (lf 15906513099) (lf 15906513099)) (node (lf 16175177963) (lf 7674647256766074994708) (lf 16175177963) (lf 16175177963))) (node (node (lf 11611119757) (lf 3375485) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 688152) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 1004413778718703654) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 1062952873400696868) (lf 2007157) (lf 2007157))) (node (node (lf 10000416900) (lf 878301993364799516) (lf 10000416900) (lf 10000416900)) (node (lf 9076653869361651826838) (lf 131952670539816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101288605) (lf 1062972120894373958) (lf 15101288605) (lf 15101288605)) (node (lf 17249050861) (lf 129754720993336) (lf 17249050861) (lf 17249050861))) (node (node (lf 221199) (lf 102265520816186) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 14362001472) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 8560136001704948105224) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 9002893916859104002108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293831) (lf 3539285) (lf 22541129293831) (lf 22541129293831)) (node (lf 127555698237606) (lf 1008885487810838544) (lf 127555698237606) (lf 127555698237606)) (node (lf 1941645) (lf 1004393986301149204) (lf 1941645) (lf 1941645)) (node (lf 7584210991) (lf 9002902902068126203924) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 1335363) (lf 13892706439) (lf 13892706439)) (node (lf 7717969971) (lf 92369446043676) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 12617244732) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 103365233573926) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846101) (lf 1134996726765027356) (lf 48932092846101) (lf 48932092846101)) (node (lf 8120639513) (lf 1008900880973955116) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 1062972121699680338) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 129755526299716) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 10939727936) (lf 1826967) (lf 1826967)) (node (lf 1564859) (lf 13825409102) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 101164465455116) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 8707908145663846449220) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 113260637093966) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 16107110512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957033566376) (lf 9002983962463372509196) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 2885902347) (lf 3342691) (lf 2885902347) (lf 2885902347)) (node (lf 6862972516324592599178) (lf 138548129792016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434513) (lf 1099000914557960212) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 12616957988) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936836693155217544) (lf 981891930814890000) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4094107685) (lf 119857237147676) (lf 4094107685) (lf 4094107685)) (node (lf 53332287348821) (lf 1004403883919212594) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615707) (lf 114360618450986) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 107213927120940) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 9298167914032467279916) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 846751500763168776) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 129756868477016) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 131952334995540) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174300683) (lf 9127321608) (lf 58829174300683) (lf 58829174300683)) (node (lf 9224444023324234301610) (lf 103364025614356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605194) (lf 3506545) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068316684945203691532) (lf 1135001672419213336) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080987069898670224) (lf 122610042732580) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255332403) (lf 1098976173398310948) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 13086916632) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 95668786282536) (lf 65424633159703) (lf 65424633159703)) (node (lf 1835225) (lf 1004418178241675324) (lf 1835225) (lf 1835225)) (node (lf 114852675792889672658419772) (lf 118759201898546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 981884785264377910) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107771) (lf 131953610063926) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 103363220307976) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 7969840217733447778360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 1135026965952036954) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941707) (lf 9396019212) (lf 1941707) (lf 1941707)) (node (lf 132507057823917) (lf 7231952420594004721684) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301739535) (lf 3506557) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 16107044888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 1062972118746890278) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867109) (lf 1044942872669356068) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910035) (lf 10940022812) (lf 1677910035) (lf 1677910035)) (node (lf 3825655849) (lf 95669054717996) (lf 3825655849) (lf 3825655849)) (node (lf 2072801) (lf 1004418179181199434) (lf 2072801) (lf 2072801)) (node (lf 139104664527037) (lf 111063291478076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 983104) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 7969939299124273365052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698237576) (lf 702640712344371216) (lf 127555698237576) (lf 127555698237576)) (node (lf 61028331806795) (lf 860285395295158292) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194319) (lf 7969930269934786052116) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 131952334995523) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 774704903452196892) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003799) (lf 14966882372) (lf 65426781003799) (lf 65426781003799)) (node (lf 113038991888536552793096246) (lf 118758396592166) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 84628054252196339615170568) (lf 837761900606865448) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 11543412780) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450662432) (lf 1062972122102333528) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 129755660517446) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 13826023502) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601592) (lf 15033172052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 111060070252556) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 7969930297422576746566) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 9003074066341757288518) (lf 155653)) (node (lf 4362346521) (lf 14362894422) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 129751768203276) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 92918464454791) (lf 3539291) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747488267) (lf 94567664025616) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967751) (lf 882810540257738772) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 9002983966861419020308) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 837755296893321244) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415315) (lf 14966997074) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 6936804525309719674918) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378251) (lf 981877088682983464) (lf 1946378251) (lf 1946378251)) (node (lf 12416630952) (lf 11543707692) (lf 12416630952) (lf 12416630952)) (node (lf 15101272225) (lf 630578717038575624) (lf 15101272225) (lf 15101272225)) (node (lf 2023615) (lf 129755928952906) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1597579) (lf 1597579)) (node (lf 2751766533) (lf 981897981551394894) (lf 2751766533) (lf 2751766533)) (node (lf 12027736550504854511682) (lf 1008923970718318676) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 882786895388770324) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 1008892084880637976) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756624) (lf 1826852) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731837160) (lf 14093533220) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570453523) (lf 94568939094040) (lf 5570453523) (lf 5570453523)) (node (lf 4093943829) (lf 7896134290838605381660) (lf 4093943829) (lf 4093943829)) (node (lf 66526426882073) (lf 1062954527366152242) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 6936777505910978658346) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 1135001675037114412) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 11677630510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 1044909887320260616) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 6936804531906789441586) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 981902377450422358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 1004406080123928584) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930605) (lf 115458653700116) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940491) (lf 3309943) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884109) (lf 524312) (lf 130304812884109) (lf 130304812884109)) (node (lf 63227757748243) (lf 134155384815652) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662515) (lf 972878680487821348) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 10939727896) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 11274813480) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844703002650) (lf 936856481008582724) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599029) (lf 107764488110136) (lf 16980599029) (lf 16980599029))) (node (node (lf 12684861581) (lf 100066497855542) (lf 12684861581) (lf 12684861581)) (node (lf 4362575901) (lf 1135009369000771642) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 7969903268128231079992) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 138549404860536) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14027366541) (lf 1004406080392364044) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 8560136008302017871892) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956875) (lf 3473791) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 8053751832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 860285396771553322) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 972892974139195428) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 107212853379100) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 819749698234925100) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004418179583852624) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 129754989428796) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 1335360) (lf 1826977) (lf 1826977)) (node (lf 1135011022429847708) (lf 131949449314368) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6912794663) (lf 1044912086343516172) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 9002902928456405270596) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 9003074068540780544074) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 16107462768) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 123159932829786) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 8560117989505461846028) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 756683911430455428) (lf 3440993) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 79170474868752) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 936830092729516052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 1044926379994693668) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817677) (lf 9664225296) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852204083) (lf 85767544635420) (lf 7852204083) (lf 7852204083)) (node (lf 135804116164807) (lf 15839256684) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621024345) (lf 7969930279830390702118) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6107389979) (lf 819749701120606252) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 1008900880974118956) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 666607514057605128) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 127557308317776) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1135020368882270286) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 122606687084582) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 1044916484390027284) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 819749693805658136) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353743) (lf 107764957872164) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011597586640) (lf 16375513124) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161191059) (lf 107214866432024) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950966112276) (lf 9298239962830412316700) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526963769369) (lf 1004406083345154104) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250203) (lf 9002857878166480322602) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478020867438799962124) (lf 837769597188259894) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548349) (lf 11677925422) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 8560136024794692288562) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1062972116733624328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 134150351650836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 131948912050200) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 860288695038050342) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 936852081955274788) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 756694358065217564) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 117659019165736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1044942872669577284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 115461069619256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 12483584058) (lf 270351) (lf 270351)) (node (lf 68723839311901) (lf 138550948364346) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 7231952413996934955016) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 9002983986652628320312) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 79169132363792) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941701) (lf 105013292859412) (lf 1941701) (lf 1941701)) (node (lf 7584211051) (lf 7748515297854340235284) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 92369916026920) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1135030259721961496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 12819300408) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654372) (lf 1099008059235991588) (lf 16443654372) (lf 16443654372))) (node (node (lf 14429905047) (lf 1008913529384468508) (lf 14429905047) (lf 14429905047)) (node (lf 8120705081) (lf 9297996777246626889772) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 1098992666072973375) (lf 778319) (lf 778319)) (node (lf 974959) (lf 115461874925636) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 119857706909760) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 119860592590926) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 93467883945996) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 7969939303522319876164) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 9003074076237361938520) (lf 1335429)) (node (lf 1335331) (lf 16912769148) (lf 1335331) (lf 1335331)) (node (lf 1459221260487139394) (lf 131956428636256) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1080992019110461608) (lf 7969930265536739541004) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 123154966773776) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 1062930883168428052) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 936842186350477348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936828446616682632) (lf 963859940119330832) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3422855189) (lf 113260167282716) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061472918) (lf 16375513183) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 107763548586026) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550643867) (lf 13087637548) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 8855401020266358947884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 747672307484622856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 129756465823826) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 119859854393428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 1004384089891045384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 93468420816916) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723173) (lf 963864884028997656) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101206673) (lf 114355585286180) (lf 15101206673) (lf 15101206673)) (node (lf 7986896979) (lf 936846584397053988) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161240211) (lf 1335320) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 8264916056523206393896) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034163414) (lf 1062972119954849848) (lf 15034163414) (lf 15034163414)) (node (lf 2072701) (lf 103366038880306) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 927848737836482614) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 100063611715638) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 7231889363602151653384) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 9002947954557074407474) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 1080983768276009050) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663173) (lf 122604942032908) (lf 1663173) (lf 1663173)) (node (lf 15906726061) (lf 7969795161945964691476) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 14362001432) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1004417077253636134) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306159701) (lf 1098981670956531748) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 85771907383428) (lf 837759151358033948) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 11275272232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072795) (lf 1098987168514752575) (lf 2072795) (lf 2072795)) (node (lf 141304224653501) (lf 134152767569976) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778267) (lf 963872585778118714) (lf 778267) (lf 778267)) (node (lf 68723570745373) (lf 14630469696) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 9002902924058358759484) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 127554691580040) (lf 6198808649475800924176) (lf 127554691580040) (lf 127554691580040)) (node (lf 1062963874826322060) (lf 860280997248581652) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449731119) (lf 7969903248337021779988) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 113260637044803) (lf 13892968591) (lf 13892968591)) (node (lf 7718002739) (lf 6715389547731715719196) (lf 7718002739) (lf 7718002739)) (node (lf 48934106587207) (lf 14966816828) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 107763280150566) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846089) (lf 1135014318951071772) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 94566053576748) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 1098993765584617535) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 134153572876356) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 13087211584) (lf 1564815) (lf 1564815)) (node (lf 1564855) (lf 138552290541646) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 103363488743436) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 9003056050843736145988) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 113262784577614) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 138554572243056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 8707908114877520871436) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3178857) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 1008885487811330064) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 105014500835364) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 13153894436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 1204243) (lf 1204243)) (node (lf 7852236857) (lf 123155772080156) (lf 7852236857) (lf 7852236857)) (node (lf 66526426882133) (lf 860290894866645042) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 118758665027626) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 981879287706239020) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 1135001672419835948) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 882780298319003656) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 134154915053656) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 131954482479188) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 12818907144) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3539313) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068532865973856059404) (lf 11677319192) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 127550328922148) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 846777889042399268) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329107) (lf 117658683621400) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 8855220874082240544808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 972880879981101116) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 127555295051826) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914654638221) (lf 981891933365026870) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 12214796342) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 107761266884616) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 9002857885863061717048) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 1080987066810892384) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663117) (lf 14966423564) (lf 1663117) (lf 1663117)) (node (lf 16980517101) (lf 7748461254658811691028) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154239499) (lf 3539325) (lf 3154239499) (lf 3154239499)) (node (lf 11142328850567594819598) (lf 983064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 1098983323579875366) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 1062957271447273508) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 13087506460) (lf 1677910023) (lf 1677910023)) (node (lf 3825655833) (lf 819749694476828716) (lf 3825655833) (lf 3825655833)) (node (lf 1843357) (lf 1004421477716131914) (lf 1843357) (lf 1843357)) (node (lf 16980549821) (lf 114361826410556) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 1319067) (lf 1319067)) (node (lf 139100905906333) (lf 16912449600) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274567) (lf 6567707499954620760076) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 9002956967253887303740) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 8855139796094808195088) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 1004400583371014164) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194287) (lf 9002947938064399990804) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 89619861536784) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 774704905868115996) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426780905495) (lf 14966898758) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 127554489745446) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210760) (lf 92369916002344) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416630952) (lf 117659287601196) (lf 12416630952) (lf 12416630952)) (node (lf 12987084341976450596896) (lf 1098997064119550015) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 134153707094086) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 1335380) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 16107044948) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 114358605185036) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 9002947965552190685254) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 9002947967751213940810) (lf 90119)) (node (lf 6509830169) (lf 14631329882) (lf 6509830169) (lf 6509830169)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 134149814779916) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 58827831894059) (lf 774698308798349328) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 882786897200971796) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 11140382756) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059465) (lf 837759150552727568) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094107699) (lf 102265050841116) (lf 4094107699) (lf 4094107699)) (node (lf 119311441748119) (lf 14497079384) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 8560118003799113007142) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 1080956280485314600) (lf 3959660571) (lf 3959660571)) (node (lf 1515688) (lf 138550008840236) (lf 1515688) (lf 1515688)) (node (lf 123709622460577) (lf 76974940848136) (lf 123709622460577) (lf 123709622460577)) (node (lf 1958111) (lf 134153975529546) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 6778331173) (lf 1008919577168183374) (lf 6778331173) (lf 6778331173)) (node (lf 12027736546106338197510) (lf 8265123247394833252438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 936830091722522644) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898341) (lf 1080949679992307736) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206735) (lf 122607492284452) (lf 15101206735) (lf 15101206735)) (node (lf 1085498367919587536) (lf 14496235556) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 107213926793240) (lf 10134659219) (lf 10134659219)) (node (lf 7852236837) (lf 8043708243428550230044) (lf 7852236837) (lf 7852236837)) (node (lf 66526963769429) (lf 1062972119552196658) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980598971) (lf 6936804527508742930474) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 11678277678) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 119858445107246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (node (lf 141304157569248) (lf 7969822200036403380274) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 981902379597906006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 936823495659749384) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 118757188632596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720901) (lf 3424633) (lf 86321394720901) (lf 86321394720901)) (node (lf 103365704237196) (lf 5637668888) (lf 103365704237196) (lf 103365704237196)) (node (lf 102157552558725185994768402) (lf 14966636582) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 1044936275599491108) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704458261) (lf 13087211544) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669479) (lf 92367030321192) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844702937114) (lf 1004418178778546244) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599021) (lf 108863999754296) (lf 16980599021) (lf 16980599021))) (node (node (lf 6936696433977169445004) (lf 1135007172595253302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389140541) (lf 123157785346106) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 9002947957855609290808) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 138551552344184) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1941713) (lf 1004418175020449804) (lf 1941713) (lf 1941713)) (node (lf 16980484269) (lf 9002857866071852417044) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 1008923970718318616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 1062972119015325738) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908754148) (lf 1098993765584617508) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429642899) (lf 963859940924637212) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 9297978762848117375020) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 1004421478118785104) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 134153036005436) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 548928) (lf 1269911) (lf 1269911)) (node (lf 1135011022429847708) (lf 1135039055815114816) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040927463) (lf 1062926485121433612) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 9002920942854914785348) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3506473) (lf 9002956978249003581520) (lf 1106053)) (node (lf 10805813393) (lf 1335416) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 131956025983066) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 7969840193544191967244) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92368171745412) (lf 3473761) (lf 92368171745412) (lf 92368171745412)) (node (lf 96218878664843) (lf 1008885487811166224) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 1004418175557320724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084153425) (lf 11408850980) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 114909770817673) (lf 927831143100301328) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094058533) (lf 1008892084880932892) (lf 4094058533) (lf 4094058533)) (node (lf 9076798002144061571270) (lf 15838576735) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 9003056034351061729318) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85232590957988797898440714) (lf 837764099630121004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 67623924949035) (lf 94566053740588) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 81372987424776) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 129756331606096) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 117658683621460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 122609640030271) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 1098959680723779604) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 94562295316504) (lf 59927477723179) (lf 59927477723179)) (node (lf 123709085573265) (lf 122608700391460) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 828760191729549348) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 10939269144) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751540088852) (lf 6715389554328785485864) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 12691900403601495457816) (lf 1004417078461595704) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16846250171) (lf 7969930282029413957674) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478020865789331144716) (lf 100066497396790) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575931) (lf 138550143057966) (lf 4362575931) (lf 4362575931)) (node (lf 1990851) (lf 9002758780282980319240) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 9002857882564526833714) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882786900221427845) (lf 3162439) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1384489) (lf 1135024764781297750) (lf 1384489) (lf 1384489)) (node (lf 14027415749) (lf 1099000913752653832) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314358828) (lf 6936777493816350752788) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537279629) (lf 3187075) (lf 10537279629) (lf 10537279629)) (node (lf 1062952877763674252) (lf 8053587992) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410953375891) (lf 1004410480183771174) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 972880879511109668) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 774708756574732316) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 119858042454056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843419) (lf 1062972120760156228) (lf 1843419) (lf 1843419)) (node (lf 17249050869) (lf 118759604551736) (lf 17249050869) (lf 17249050869))) (node (node (lf 778273) (lf 13087752250) (lf 778273) (lf 778273)) (node (lf 4094009373) (lf 13825065024) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 7748515319844572790844) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3277139) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 9663873040) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613965) (lf 122605478903828) (lf 1613965) (lf 1613965)) (node (lf 7584211047) (lf 7969876226739257507860) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 94568939282476) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 131949449314328) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 14966784056) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 138554908754148) (lf 93469628776486) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 963870385950048390) (lf 1080953531236483100) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825541145) (lf 11543248940) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 1099000918584492112) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 118760409858116) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 123156241842240) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 123159127523406) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 6936741460621285212172) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 9002956971651933814852) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 9003074085033454960744) (lf 1597573)) (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (node (lf 1459212463387459588) (lf 15033368672) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108541542568) (lf 7969939272735994298380) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 131951059927056) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 1062972117538930708) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 11945787428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936836693155233932) (lf 963877532305375248) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852154917) (lf 10469670940) (lf 7852154917) (lf 7852154917)) (node (lf 9076798001593970114710) (lf 16376389748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955257345633878072) (lf 108863060230186) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698127515) (lf 927836092177694764) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 8855419034664868462636) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 9127100424) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 134154512400466) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 123156241842260) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 122604673597448) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 97866467393556) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 1008900880973791256) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948497) (lf 122609505796132) (lf 16174948497) (lf 16174948497)) (node (lf 7986896947) (lf 972875381952888868) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161436819) (lf 1597464) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 774711502937882664) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777878) (lf 1004411581171810364) (lf 1777878) (lf 1777878)) (node (lf 68727329366077) (lf 107764085456946) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361557) (lf 100066497560630) (lf 10537361557) (lf 10537361557)) (node (lf 4094124077) (lf 113261912113206) (lf 4094124077) (lf 4094124077)) (node (lf 7315726437) (lf 97865662087176) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 9002983983354093436978) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174537) (lf 1080983770423492698) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463941) (lf 1004393985764278284) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 8560090972305744085012) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 14630469656) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 1004418176765280294) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131123) (lf 945863679390810148) (lf 8121131123) (lf 8121131123))) (node (node (lf 10470203524) (lf 878304192388087836) (lf 10470203524) (lf 10470203524)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (node (lf 1794205) (lf 1099000917913403462) (lf 1794205) (lf 1794205)) (node (lf 17249050813) (lf 107764756545596) (lf 17249050813) (lf 17249050813))) (node (node (lf 188431) (lf 981886984287633466) (lf 188431) (lf 188431)) (node (lf 103916399599773) (lf 15033172032) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008067021611204) (lf 9003056017858387312648) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522833) (lf 7969903270327254335548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 702640711002193936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 12819005460) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 9002920916466635718676) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 117658683621443) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 774704902110019612) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106488855) (lf 13154902084) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 108862791794726) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054144109948558278664) (lf 774711505823563816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023593) (lf 1135001672419377196) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 1099000918718709842) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 111063962566726) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 138549404860480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 14362001492) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 9003074065242245660740) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 963883580894396494) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 16912449656) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976939) (lf 9932406804) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 774704900767711256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271053890756686) (lf 122606686879780) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419347153) (lf 13288128548) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 3422724115) (lf 3422724115)) (node (lf 3825508373) (lf 131951865233436) (lf 3825508373) (lf 3825508373)) (node (lf 48934106603545) (lf 1004406082942500914) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255332443) (lf 127554758180906) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698373275) (lf 981891932693938220) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 11677466670) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 891787497707962376) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 129757942218856) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 13087211604) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 14966390792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 108861583835156) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997286160605188) (lf 3277173) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460059277) (lf 100059853537304) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033618231379) (lf 129755190755364) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 891813885987192868) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 117660831105048) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 819747495453573160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 1004421476776607804) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227553852) (lf 129754318340146) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 103914386137229) (lf 1008906383028650038) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860077) (lf 138550679928886) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 111059801817096) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 7748515317645549535288) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 1080987068958376032) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463885) (lf 860285394758287372) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091565) (lf 9002839851673342902292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301723147) (lf 3359103) (lf 5301723147) (lf 5301723147)) (node (lf 96218744414351) (lf 16912449560) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 1099000915765919782) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389599349) (lf 1098986069003108388) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691192343) (lf 927831143905607708) (lf 3691192343) (lf 3691192343)) (node (lf 8120639543) (lf 100067101294636) (lf 8120639543) (lf 8120639543)) (node (lf 16980385949) (lf 1044946171204460618) (lf 16980385949) (lf 16980385949)) (node (lf 16980484285) (lf 115461338054716) (lf 16980484285) (lf 16980484285))) (node (node (lf 1319063) (lf 1135009371618508858) (lf 1319063) (lf 1319063)) (node (lf 103916332482716) (lf 8053751872) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047274535) (lf 9002677717688710758412) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 8707836083671761879100) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3359067) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 92368640737296) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 860288693830090772) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 7969939277134040809492) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 734172510832263184) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 837769598262853778) (lf 9297933718055750565916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 14966931530) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 129753513033766) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107194376) (lf 11275624488) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416630952) (lf 119858310889516) (lf 12416630952) (lf 12416630952)) (node (lf 106390194929471083827036192) (lf 1099000919121363032) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056415) (lf 114362765934666) (lf 2056415) (lf 2056415))) (node (node (lf 4362346525) (lf 1597524) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601568) (lf 983124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 115458116829196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 7969939304621831503942) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p27830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8610f82a085ff088417f430384420c0a26cc41109b1135620884d4848b08741224433881a10ca28bc5730a2d14562b985148a2715cc289434d87ea0d321a8c3f506a10c061108300860b088418242a3843e0a8a21ac40d086910c62068430885b1034216442f881a10ba26bc41109ad143e2b9850e8a2315cc288454d8ae2153284bc40d212d43c620890f0a1bb087c86e50518ae64142840c2212101415e1fa9056a25717343745129819e42e2893c11900ca0922892c179224722343edc8c90fb50ba6122824b0be20ba2890c5a30dd121ee449887a90532324414511f8cfa1a9288ec0771b71446e0ca81c69183212c460509780da17dc21a40ed81e203b40154feda12e442220dc403083539fe2b387a10af539b673f84dd09d6139c7364e7f9cfe13942708e6e9cff39fc2768feca2330fdc0748156a22f172c30b5115840222540d587eb90821faa87dc20d21f5444e0c68721097e1512888c727074915fe2b3857e883f011c20f510f8bda185a573c52b0a4e1474573510d8cf219dc2d9510b911a231e46488c6a213159c100857aa20f17b430951059ce23fc426f8feea207326c6bb84e31aa144067338fdd09c63f4a7cbcf751c9a138c7cb50ff95ba01dc54c50fd8f46421487785b2a1f7159c3d0857b21160ffa87cc40f0c7216ca1d3c3f3074d20564198814a1ef04b426b50f58ae615bc29a50f380c2092a878c5710ae6134a877c5f50be21e2a876c2b91bc142163d19084a1d7177402a860700fe43a645187c1910e1f02873c045011d43961a98169011d438e20685eb08613e1e7be8f8708f23e427f2cfe51fce11e47f550e1843a17b412350df81b20b723dcc5e30d6e0cdc2ca82330f72226a1d4c3f30751437631c80ab0541436e3c786df0e79436610780cd022d0bae1fb82eaa19b433486950d79bda37d41578e04a1ab16ec303468585ce1a0634286810b6514be27a852e882f100c20b50d38436025c14550d18a4a148c60b50cf8b76106a144c6250436025c144828b219b20443e250cb9b7203ec6f950c984360274145441d8b821072425c8871095431e2e8875b0dd143163ae86ea8fb320cc3ec50c38b42168c39950c18b32166c3994b3f8bee2cfa85fc149035542f6293857a891f15bc25780eb091d42ee33983f101b20b6a45ac8d511ae22d285cc0e9022d42de33986450d2142d63ca83fca167159c3ce849d0af942c620185c108310a2604b906c8237027414441158236078408a50af81d6044a856d0ad0b8e170c7fb50ad9dba16fc76f50ab9d3a094c77a50a9826e136219ec3ef0679429e3de8844a1130fac84450a5806a1062851c341167d42860158bb505f60d4284fc573205e00ac0c881f6a13b20d440dc8e11035426e70f82531c6142662b3857d0352425e445909591ae1f92391c7250e4616ca849c0e90231092610e8248967f087459f50918312151a847c6730d25411e2ba80f5208d42362b3820d211215f4845c83d1123224c4485089841a1002843c3f30e5e421633b878aa10715c41f987310f15420636781370605419e2ca90670c9941fe2f2805b085141f605485a70b4a16841518199005541ee114907980fa41de3fd87bd91a21ef283ac67d0d5141ce0df814ca0e322ac3fe506f84c208a2836c02f01f602e2835c7ab108541a62ca9067914e233c44b5065856e418e34690618c46192282fc4190c9a417642388ab918622aa82dc1bd0212035282cc3171f99415e382816d06a1215642a88cf1085415600c80110115414e2e2803f09da1072828c70502da144a827c20103b615ec3f688e111111fbe0ed888111ae1fba826c855119e1f12825c7dd1126232a824c4a90c9f19ec354464b83c2077c175878106a5055e33e82ea82a3055c00981508127028c06a40918126003c04845898ade16222c6c64f0b1a192a356c12702991a9e35387770d594106311864c8253163c30241278252049c0fb4803a082200a823c687091d41161fb82e8a08715d43438492a04f088481348098aea123a3dcc7b91011214e4438852909f233c42a47ab8f56213a820c8cf113920464678810a07f214442b503d81aa21be010814c8f671ecc437489f8bba109a3d7c7af113d164630385910dc921463d78850a077215446788a6900b234440242e587ee0b9281cc8cf100540de205841ea06b177c3035033825a0552818c88f0fa722e43e9502f82ce05ac0154bb582d205940154b4781b204025a1c6a90b961aaa59fc06d04950ffe1f583fe959f04ac18146f1810a021c01546eb8de2166c3754ac195820db41ac836916852b065608bb506b62d1a560c35f06e22cfa55fcac1159e0dcc1af8abe959f2b045da835d159d2b061b6835906d62b02816cded056e3c82815cde11d560ac47475029856e381a813c12b0d8a0c0a7d4c341070108a610b82289d7b08742d182f904993abe7578ebd1f523b541848fae9d5f3abc18e830706363aea7decfbd063a0c6c7564fa9861a0c847584ec99d360c5c79a4ebd9d7a3abe7648313064e3aba764cec9061e3ea27dece99064e3d5275ecebd1f4a0c5c7de50259eca1a347b1494786d60db44a3502380ca01a40fb50218092055280fc40309d2105a6c1d01f1b0600bc0198dd89b07407c6c680391b05407e0188037007a361280ec2b9055e37b280dc2af056a3a3a80cc20d07f9) (q (ReplayFast.packedGroup 6 0x16a437651e38526478a8fac879111947ce0a281a8a3e30ffc0d691ef8fd220f28f6c0db01fd47ae33891e981b6433a8f3cf8f056a3a8a43ac875111215fa8f2c24123c70bdc01551b9830e46e20c8c191032600aa8f0c19903ed46e61e091b8a3bf034416847f18fa61fc28eec88110b9473633980d910c6216c3eb8823116647328edc67301b22224447881b0fa622dc8e6d0bb239a03fa8ecc64d23af1f2c45751d58dfa1e2a8e9c6750901474639583a70d931b243c551cf8cea0b6a8e6c2b10d21472e30391c98f5e1fea8e3c83d112215fa8c8c19523214716031808aa38718dc15151c18e5e0ea28dfc3cd0f2a0ffa8dec7930af9423e44788b70fa6222440d80d90ce6423c464825b0201464614691910efa0ea28ddc18723731c741ca51b78c5e0a728dac5d5206d46ce3ca91b187fe1cfc8d7c8bf106d46b611b835303de055a8d5d14f0d21448e2bf912302f946a6400884ca34f206c3e640c9810e032408a51a587fa45340be51a3976a0d4a8d0c0e30905467e398854c8307060c0d540c38192030c015519d8cc21a9a8cdc49d22b145563389154a33303648cbc3ff22c203fa8c9c72b232546560738118a327066417e83aaa31f19cc8c75191851a41128c7d165117a1a428c6c87f0fc5462e2268474a3131cfc46ec7eb11b9461e0c6872107291f9e0d687e701fd461617b834ca3070a8c165518181d243628bfc061049145f633d80eb2092045c22f8808a2f70aac7775133a26615f28bcc5ed049145de0b0817ca2eb19c424045478e36151a8b9c4490159452e38e88df0ce609fc459881b105a452c16d5171819e045a8b7c81b05b545b645d8692a2d705140d551698f0214528b3c2010af945960ff91638f3e0ffa8b0c7d51079457e0749044a2bb1e841ff515b81d244f28acc7a107fe455e845857ca2ab036c240511381b6444a8a9c5cd0c2d454645b8692917b20fc45e514fa28215fa8a6c7dd1079452e0e98394a293062438d84bf0a89451e2a784d2a28b19c434951438afa450644888baa27f03a4146913d8cfa411289dc687208944e633a82dc8fcf1f4c3f347b38f66212289bc71b0a8922d645a873ea26b22fc44c51338e7e44c645f888aa25f42cc889d0310201441612d8ea8902b106442587f28feb20543fa50fd8fee2222876c05d00be07da872c7b50fe5437e0ed8896a19f03fc34887d7117942f633d8490a16f19ec35150b58e3622e2852c0db0201428674e85c51d5942662708e3ca12319f4173508d826e1b3c18250859b8e17046de505f801e006c0aa505b815e0452827c73d0b7e1cfa80fc21d21f940661fa90a0968f159c82748e98806417a2c8c5b90b210ba610e82e891cf0fd487247b984321ee2342c3f70d092396100909891c739b488248e18f3242f246fc791216d235e1f5908c91ab15a4889428985620a22468c035219d1c963929084919f0ad487648c987e2437a462c3eb21691076201841c9187100c852411b8c4e046a45cc5692121192e0f1864a913f101444f48938086416a200c3eb08010b6e1f882da8517086c145488784122d1a2bec5670af91096202842488531014214433f87de0cfa119c219046508c610c8230845f08641174235843208d216ec3f105b90b661f882d88883101c220488387d640621fec3eb07f90fee1f583fa87f30fac1fc441988061062420c03f203d10562018414899310242644427880a109a263c409098d150e2b485428a8f15a42a344818ada12023f6c8410fd920fe420883e9047210441147df90821f7a3ebc8410fad076e44981da90e3224c43847e991261fa2430c89310c120ce44988828fab224c3ea47dd91261f72006c8330019200641988008f9720cc3e547c390661f0a3dac8870f6921a644388688f93221c3e448b7917222da42fc8b910bd207e45c881e901b22e440648259192209243cc8c910f122fe46b88d49103235c440482f91ae20ba40cc8d710311fde47087f68f6f23843db487f91c221fa43ac8e110e9216e470885a905b2384416482791c2209a458c8b1117d21f6458887c831f230c0c748679186219a3e3c8c30f8d219646888648b2b233c2ca47a9919e1ea2436c8cf10d91dc64728770913723a43b8489991c61dc244bc8e70ee11fde46f87708df7231437d4595912e16523fac89b0b291fce44c859483b71fd40ed47f18fe6076a3f6c7f703b51f863f881da8f6f1fb40ed418f8fc2063a006c7b700191ed63da800c8f631ec400647ad8f5a00323d4c7a900191f9610085670afa222c46b87e5030e06ac46a871d0e7a2224470882d06320e4e1f68392872b0fb41ca45458ad2151227fc56b09fd14062b58500890715b4241443f880e10fa221c407088510f6203843c89971024265457b8ace15ea2bcc5670af139fe1068e7ea2230fcc888441f8816107a879c21d21e543e610f90f8a1ef104487b50a38bee428a859c20b216542263d09088a193189c86450a98d9e42a2829c40320a541fe202907e82af0fdc0ab512d8b9e40da173c3f705cd0bb61fb82ec892715d4249429b843e0a6a14fc21f053d0a7610f829c889b103c2264acf84422b3a246c5750919122e2ba848a892315d4248434f87ea0d3a1a9c3f506a50d561fa835489a7104426943ab87e60eaa1d2c3f307490e8e1f983a2849708741254247843a091a126c21d0499) (ReplayFast.packedGroup 6 0x1fea628c04124f50b166518c53058a348418a8c84858b32046518c53058a317c18a8c50858b0b1463f8c7b09da34746944c7f862a0c5c68e8c9898eb07fc8f842c598fe0b1463a8c7f062a339263fc2bf25750b1663f82c518f60cac6944c7f858a0c5c18a8c98858b172402083f3058a31ec20d884d100231fc15282ab07c21d6c64942c59a320c541f982c51a4931fe2e4804107ea08a4184824f06fe31fa68cc2ab062a172402083f5083621344008229063e093c1bf8d189a3b0fcc0e2875d07c532066518c53254e347418a8c80a6374b5444b53138eb248fa953cca318a64a9a975c17100fd4a9e187832518f548b6312864c998717449534cbf8f361c44656c401119b20fc4664ca98f361002650c3cd16d931b62cc92ea858b1d6c16283e098a74c4c98d8c5307e60fd41fb82ff245a0c0401085a90d8a0a8c6508ca918da07141f14c6d998632b463683f30e6a4c7415282c5197e189498bd317115a1932654ccc318da0ca4654531ba6264c6c2e28caca63f1894324531d838a0f7a98dd2b71a254c6620d87b38f66132298bc84b20a54bde2e592f6a56f0fcc1fa92b6a62b0fcc1fa922ca6270fcc1fa922d18ee0fcc1fa832b06021b1468952e5856e08a296dc5dd00aa181403e849b084d31c696d8ce925ca31c2988d0710c914c2602a9308a61f1774986c68d0c094c2e03e90e90c094b6e96d8ca2a61311e42135307a57a08a2982c09908814c0e2ee8604a60302f48eb9040a07f40fc22052ff90261f2495a52fd97620d9c5ed52fb806a106c853807ca5f30b44163862f05454ab69568228a5ef1a7430847f390a61fca97ac6270fea4322979c7c300fd4b461f983f507ee0a74968829a8fc320a43f046038f5e180a978c161026a412e8258178a5df015403f52ed8b46091a975c5a90dd14ba6007801b02a54b9e18b8ce8a5cb0fcc1fa83f725c70c0417f85a325c3006c12652df812e02e296ec7af0c094b6e1fa8309070233b296cc63901560a8a96bc627088141de83b8228a5ab15b407181da90a321443d652d38bee01b412652d18b42006412652cf8ff21ffc3fe884f0f9222ac22080b909361922962c09925894b363468648a597018c21952c9813a189c22152c7813202f2299c5810a654b163ff87c901794b0e23781c6a583160429d52bf809a44b295eccc901714aee1f983f725494ae61f983f7236d327625b811698e331c464e52b78d8a0c0295ac09701794ac60e08150999b00840a94cc98f8e1ff2638cc7119920c249588ccca56701348da52b187ea0e02957c5cd0dd94ab63ff884b08314aae0e09020a5531d6437552a78d861d6437752a581460a6a951c5dd00aa10a2950c5dd21a94a7e35e812509914a760228cdd825a054a638c3f307ea0c0491686c518e20cac66e529b809a40da94cc5d5083d4a5e2e7841ea52b1b0c87b529387ea0df2948c6730d2142f625890bca4ff149493f528f878e2312946c3ed0e3a1fda945c3bb078e2f0a8cbc82710692fc63cf8209232d2a5e54b8bf117de126c54a4bf1893a125c5484a97952e2fc424c8c14a353010420a91a904511b362d184310d990b9e10f821d05cd1b3626885168d931b3436452898e3a1cfa90dc02b01da486a943c1fd03590a4682282eb052208ec2d95285842612e43d28588a3a7038c8e9528380a600d403f90a7082d48a63c99228a5030394073802aa2c3458420051ed841612648f651bb87aa09fc8dd527f82c21bd427f527d84ba3aa293dc5c9083546261e09188a4f336e47a882611d31495e92b8c1aa4ef125c58f52758a3214b4290850f15a949ce1b3815f067f1bdc19f52719c060adc754526f9be60adc74c526d95b249ae8688c04a4c3498456e51458bfe4512934cea71f360adc700526782da145a891c20722454996290852315b904d637a8710826304d409881f6a4c714a45ff52618a4e2b4a92fc0110032023a92ec205078e1e541b583fca4b706541d452598ee61cac3978b430b6543ee29490faa3fb0a7c33f91fca4af125c5f95255819e0452927c68701ea1242460ca99249e306a372c5c50832230437252538552328a8b9c0ef22e5494674d8df505523c4a8c3c27f230d493e24e8c16a4970e5492583fea49b0e54925c82f106d49260519246a41b483420c52478c5e0a7a8aec20d22b949161ee866701a60b42921c6c50dd9490610490bb0f3e206c41a84008c37062485f46198c32165c30d5031a06203fa8f5c79d041647aa3f8c7f101fd48fe2e886e8a47b014c11952278d0e489a91dc2e503de0d5291cc637054148de0a181fb035548d638d873ea4670c5c6e45231808a022a917c165069948b609582fea45705b428a52298af644c439e51338f2644ca913c0f505d5088e1118e98a1bb411c86e913aa44b22242be50cf8f2207f432280b5219d488e0b186f921bd066e0cd81f6a44323740d65189830e1c748c481aca43f0124049521d91ba1cf290dc28f208948660c48544a42b08dc17382e50f02485290bc23705d648560f78352a42717dc0368432a27703d489d52118172483e3e5884c830704f40c1520d8c0e482e3d78844a41314a473f50af819e42ba903cabf1e8547461f991d0a40b3f8473184ed1fa1480e0f48118a4030f248f851ff8fb620e420051fd8c7220228fdc65f0d5145661069158a3f304ac0a951f78b32))) (q (q (ReplayFast.packedGroup 6 0x13e424c80b10fe113de2b284f709ea30bc3f7854289df1b1437444d5856e48f202cc8450f5e4c3a004c00921ea3362004ccc70bf6002466780590282135461c817115a501662b98575098631e462b932b08b2335c66984f517d611e42328cd48013331c66885fb0b7621c402c84c318f2315c64f821700124cac66b4009880a15cc27a84db1406281420d88430f5621b400484290b2a014435986bd19be339c665405990e216ec6638c2d080a33442b785730aca15d40a0841b1086213442487ab10da1f6443e8d2d09de335c27a84c9098e28045f58c0508521ad438f80df00b2347c0a5852f0e1a062410081db0f6e225c444847d0af913be2b98571082242a499684ee9a5b15cc2b88121023e335c9948cca9a3f15cc5fb856f21a121c60208c9e89df332c18c8cde89ab011c0a08519236a2ffc66f870719b11306134932e8283050426a84ef265a0c9443884c11a8d21c699684e3218a34ea277c4d5028213bc1958d5089df13540a0813b0ae615c42769103082242a418a8d2a89ab050426a8caf09da331226ac4d5265a32e226ac14109c6130626f8d4a828305042cd85d521e2130466284e51971130666381410b3643c42ea85d308de115423084c109ca13520a0c41f028113566b18c6b1b020adc6ab44c18b7a319c6ad8d651ae611e49c090648283331c2b9857108de13540a08c4909be43d462541418276360c22a8413028232e426f843ba1ea32ea0a0c055080a334410b85bd04c2051c97790eb0f761f0c3d588a51a3210a4302851d0dea1e5c1958325063e050438887a9119621c427784c10b2a10ec6b190c51a7113569b884d499fb15cc2ba9376998f15cc2ba8cfd212e331a68dc00f206d33462ec85df0bba33442ee85730aea425c67e4d0380360c0a668cd0319a1344645586469a0715cc2ba842c99ff028c14f4c3f84c230fa673c0490efe07b409593650056028c83983a899c7338c184831b1a3d338e696830f1a353176261847318b9300e0208418963315c42ba80a50899239626187870ef215bc2b985710aea302458c8beb180630143cc818911ca1254351936299b706fc1f44c9786d631360bc914d07f9130e2618ca4972f482c86a44c399fe342c9bf8ce30986325c5cb85730aea177c2ee8d52972f4d5c67380390b7a2e5c626937b04c241bc3ff87c1109601f446180fb1a9e113c6b54b978aea16f49ab8ce7007215bc5cb82290ffe1fec3e4884b0f5e4b7c20c860501f2353c345844f1a212e5e12f82551a6a4db466d44c3898631e25cac3410489130e6718cff26ae4dfc6738d0b015e1e1c3bc86a50596130c9958d048987085c2de84c3268e33f2261c6250bba130c2288d02898710242b985710d1a41a45ca84c3172d4e1e42687cb25bd338e67f935719c5339e15b82a919cd4dfe67f935726fe0aa4671537f8072342c2de9387109a10649bf53878ae233fc2ba862d089a008404a801100721f2c05e81a3029a31e29bfccff08ae33ea688ca971ad533fe63c8ca5270e00e468585bd19fe344415b937f271233d49c5c1c302a14dfe311809926fd4e2601c85bd25ca093c12f8255061e33bc663932f19d54e1e96d8cf5064e345c187937519d54b6e2b7857125b54e160e19383825605328e5d1cb045135be23c935e9aaf16dc6b78d5720c611e49c0c8a7109e33929acd35919614dfe2b785710ffe1ff43e488ab017a19340d187350ac541be2de906ea6fb16f4114537b8ae615d402a80531aa7354c84b8cdaa6a7070c2b7857126a54de631782a0a6ef327c84b8cb0a6eb1b149895373841a1e84200908b1cfd4dc600990368b2715bc2b98c1724ca3022004c5930b1e00229b7c26125dd4db602282692665355e2b9857519be425c6ab44d98ae615c426c536b80c6439a9b4c5d3206d352e87a8d4aa6cf18bc33453658d8a04ac1824d27a04e349a9b1c56f0ae64d866028497180d4d7e02d85e5084d4d7635e84c8a6b7442c38a53598ae615d499353578ae215d49aac0ab0c7211329a9c75d0ac54d463628304a69f495c60b40e18032035206fc0df01c21ea29a6c56102a14d2e1cb83e0a69315cc2b89328a68f15cc2b88575085a10bc2d0801908994d161cb83dea6870d541c05341809a054a8e7c0e3239d4cfe8a88400a67b1e7424e90b322834504349533b8f3e0fea8a8d15110754ce68d7873ca66f15bc2b9926b8a5a49aa99ac333070547a642687c323d14cce030808ea3d347a4977533189b64cac63344d9825a1362997c34106f94cae2b9857126554cb636190f0a65704b426a5329882242a296dc75f0386158a8f4c8450f5e21343e188430f56177496d8d1900aa181403e8671040647a2993c063085d1d063c98740a3631e5438d91b0a64b087413952778ace1b74470910b0e212c5693b8b14a647482c3024ebd86823af4181532180b608c298ec5ed19094c26199822ea59f026431192cea54f18bc95352cd872e0d0417f4009899200242145069a0d24b32953c397054149ee2d1824aa4cf0a7c2d08248a47b16dc98791f1a39208a2694c4770945349607d80be9a431cd42c64d1d813202e20cbc1970a99339604c8ce49a33177402a842699cb188c2204c998bba4c22649c6250562434a642c341049532062ef923c98ff17743034805900a08a263dc3410605317e382926698a7093c1be4805900a) (ReplayFast.packedGroup 6 0x6be0d781c903611f7601e822882ff1c5c46587dd02f705fc0e5817aa3cb07440d547e58f261f928e3c43101e20b92118c5e500b6201c11851bf83321bc20e2c1c507d146d63cd91a4a35301a412551a5840a46927dac0a11f69466e555814315e546660cf83aaa32f01b41245191a14e020a401c8030c0942be3cd8205215d463e102917d87fa233438a514d80a635ca3d8c6f71619063e0c787b0a29701ac2858432a24b32049305103840e14b437b815f0f3215fc44690f18fb620a4463833d02f20c6438850eb8f7601f2198c1470dc20cc286ac78f0dbe1c42837d25f053d038600780e096cb41bc5b2835916e943465b7836b15613ed60dc80d490a701247da4807900e214c83f50bd82862be281ec20d207942be939919707f942a625a853aa0e71eac2144d9d80623672837c35f06da2d72834d1250afd41960bc81d1034d418e0f78110a08339fc8458882a07b1e848e38882a06343a403e50198bbe353a7dac1bf2079394e01080d4817f4d6c2bf40bb8dee1c52001c0bf000602ea6b9c0351ae535ee03190e29ae701f485388c297cb083c067811086f70dec5574aef81d20b92566cacd06da0dac5774acd97ca0dcc56643d187a22f726b8cb6f078e2e1a6b5c2e10d112db66b583c7075e2db26b5cb6907762dda6b3c0e91acb083c08c4d6383ba07a40884d5d841e071a6adc0630861355e99184189aa7177c3024d03841e0442642c3411a0632126a7c5bb2419352e20392f49a8f14949784d3985ce486a148c681052134d63be92589a6708848f24d318b5e4062474c5c111d121d6104887489ab00e426a4d2f8b6e4c32696c03b08312c363c78b0c9a4b00bc6924d1f8b9246a2684d2711f3d341624d91ea99f71e7c8c74ceb877e452a673c2092331337e25b917c8fcb0eec3f24c2189ce308249ec5e71279150e105854280f7148403d4cd980724b9266bc03b083533562db930e99a717048204ccf8b6e418a665c3f125a93206296926298cf0f5c8c84c638416466a470c56711c1300e2e48c0291af05a446b44218956108262bc03320dd312e12d8c80989307fc8df4c3f840246f208dc21b0235220e3d08882987b0b0c9244c3981d642f2618c1dd03d2045a617cc2f1862277c1d9897298630ed41e68954985f272c4fb83c112b130b62dd88c2985713a420d4c218b8a106a595c04502a52c96382922a9633179c2f4878a8f8f085c3d887c7029202f2586c52724ed0cf637b833c958f028c04f90449403011c045493f80d610ba366c01b02ce1b32318c631089924f631485cb0b6524ce2f7843091cb019c0fb48d7847a0d4a468c26324f921f67c58dc301f6380243ac3f9213a2322438c20f01ce07da40ac815062a0cac7da48159cfa0c5c72947ef98e2094c61e47d98d920c123dbc57501d607da3d9c93d127e16ca386c1ff0412081453441258a42049235cc6b90292050c56346b99542051c58646018cfe16ca2c9c77d1011150e06c849d206242ca297c2010f42480227cc7a111ad120e06d849b0ce2120a27bc0a30541066e2b8819a8983084c25c81168843083c857414b8ce24cf20a0cb25092e2caa092c7990269047e44a883f211101ee3cc820710ea49fa02cc32b0632329a004ccc70bf643d4004805900f631a426181410f0e1de42ba85fb08aa11b42308d5d1af61a8c08f8d6680f70164004932d198e1e1c3bc85750bf601ec63384c308aa11b423081411ab635cc3518d65023f11e43468c2080f700242ea929b198e13d42b98c7902822fda02cc46f001343d4663840519a217ec67d85bb00f6130c63c8c5d2656047c0048c69197635ec6b88d23042e010435e88150c3a188c58c8d5c8013047c2fd807b18f24cac2618cfb0b76331c0048c6118ce315499886bd024a13d402093188013047c2fd807b18f24cac87a8c5d19f617ec2618c790982331c004840500b24db40a58ca71972108427a86bd024a136c3d9414b8bf616ec020841910862134422886d0f861ebc0a584f726de312462084f5253d13de63c851d03822392260c5bb198e0024202856f0ae64cdc02c936d0296228c42584210082106c294851f1809108661b8cb909b623420a5d2a1187e329208fc5fb00f631e499590f5198e31742618cfb0012409c1a080598b76047c6348cbb1af634cc020825f08d2359c02c90b0823f047c2c9870f08d2318a08fc7870ef215bc2b985750bf61a8c08f870f1812305c92b84f51ac9047e3c387790bf61a8c2b98d311a6a34bc27a868d180d01ee67d814b00f6047c9a481410b7600fc20d884910fa331c21084f7269215bc3c184f8823f047c18a8cea823f331c03d8cfb028216ec01f841b108621b408f8ca680f743d403d8d23062a32ea03dc00900f643d465d831f098234ca27cd27515b113de2978d04823f047c9968315197213d49ae44c980c2022a0a5c4c90282347a03dd32d00f6331c67d81410b7600fc20d88450f5e210c43687ab0ade15cc2648171189213d4090814b1809132687a8d0888471b1463d414b840e108466885650f0649d40b885230c0231246158425099219c424b879d0d6a1ae43fb922480f743d46638cfb028216ec01f841b109a1f0c3ec88430ade15cc2b8857515aa2b5c5688ad912664cb403d812124ca35c203dc423080a15940a580df0f5208040c4843909ee30c46258d7100f6)) (q (ReplayFast.packedGroup 6 0x2a9470853f99e263d941558e9aa7cf1e748a051518f3e45448b2535d9036473a795cf2b07920ecc5b54f2b95f20ec45834ed386ce4d72708d3fd27cd30267088f2b05523b4a466c79b119a100228ec51d27f22ffc28f8c08a89b08341028ad8a89708140ff8aa2a87f2f5ca1f8bd8a89317248a651258b7a4802640d12519022b62a23c79f080151167b7923d1d4d510e28a926ca1331e7c3484e45a13239120bbc20502ed51067a78f990e123e72a1fc497179d46ae3ce91aaa4d714b45eb51f383f647ca494c37906ca24a2573c20d0f4215fc845915c822711cc0894ae3888a1232570d26b15ce2b845715275818a49d2900c2a9240150f658e852d15452a969fe820503fe2a92a1dc0d108e950e6146819507ae0ea2a1bc0d12415508e28c9422a86b174427754098f121e1c31982a32812029c0fb5433867a07441c954318dba149c914542f8dbe233492e542da262436aa15c3d705a123364668712a1ab233486a5429811609d2a13c66127c9509610f82c6a7330dcc9cc423380b608ca626c34104f520ae2928c4c903f207c4155423928e49b20d8c143036150862598a94a02b233409a5011a02a16048084a77840a07ec53b541f841a15faa0ec12b204129be2968a6e817f1e6437a8521017d506e09b84d6a8330dcc562517d8dee0d948be523d8b9248f2a0bc043011541960fd814320c950561088588a7c31a549f05077a0ee01fa640d125190214ac5fd541386e60dac5ed541183fe45f2a07c4b708e94efe9df8ad8a37f06748df540d842603ac2578116a8170d441348354a81302a49fb54078a763d3aa02c52d1411500e11081330de150063628302a7ff03ac246517d8f3645f283dc03320f5463e3cd918ea7fb0834100820715414fee55f8f4ea7f314ac2928bf68a3b2b4c56a851d15b94fde31982a2a7eb3ea413a53f3842616229f8cb2524d94fbe2e69394a7db173c9ca53eb841e033408853df8bde10b2831c1df20c54cde2cb93de93eb0de45f94947a6ee4cda498c94713ea0dcc49853e9875e0f141e38b08a75b077c9d653e7959607ec5874c4d82c23132936d12524d94f9610f82caa7c7034408a41b1878a0ff48f781b0a7c3172c9ca53df8b321a229eec3c516454f6e2e08d72965b0f141e38b2ca7a71e243be87870eee4f4a9ecc0a1013e07da9ebc06708614f56319829ea7a743bc1264ae18a422b82901c1dd24054f465ff86e3183d32066408c16a79f07a41d553cd88f22f3a9e0c3672781466610f822113da46644e553ab83be4eaa9e5c3790a5647929e4c14303f61e3c36f935ca78f05641aa47678dbe1e643b353c580de05f29ccc52d27314f0e0a48aa2a7831e3c0fd852b028a1b749ae51358e3644d29dfc49715a143c60af86f721e148ee10f821d044248ea9dec3c50c354eee4ca89930b654ee6430883ca76f04ac95543fd83fe0f141fe53b5843a09c29d9c1ff079a23144669392a763168c2d48688a3cb051410283cd118a20e441e87db0fd247929d7c9330a2d4d760af86f72095407e3c4877d0f0e1e04886901f043e08849ae539b8f264e6a9d6c1ef02314eae0f78116a74b1df43c082f926bb4e941aa5271896e04525ccc3c516dd1d8e3b18ab924e22e623b1c76326ba2e329d4c6790c2d4e663c7820127314e9e0c383b9217d4e960f383aaa747083c07580cf0956045a9cdc14327352c361038b0ca74318a4334539f843a08841a7539d8c6633fa9ccc3d327314e6e0fd857b111a222c3ed909523cb47940bc53998dbe1d9e3b3857aa293234c39e48998ad6452438d888111314e5e2ae8150a72b179c30846018d0618029c9c78f0dba1c429c8c36b18994e3e1e98af6a71b2df45c2851d16f54e265c28ab10a562dea626c20502860f14626537f846e09d29bdc5130a1e05ac218537788221034287536f8442104436785b2a6c708dc3254b799702125c5bc535d8ec649c45594927924a249c2d940bb86ca02ea9adc043011d4d5e1948ee8a6930c6475b417f828e05fa9a3c21f043a2bba0bfc6e102fd42f685e8ab302922a7a99bd02f0a291d8e2958527156d1c5e36186ec8e271c5c3b18712a663196499040f781ee07da997c6df0f3215e43b3c88d1116231c45f87110ece436a96ac51525aa143a991c0a7053d4c8625b86a691bb1cf446e81aaa34b05848d252f5918e22fc36f92f4a63305140bf5127a2fe449a987c145035d412e8258710a61b0e5c14e4ddf89661a9a6eec16d06a913fe0b184fe9653050c0a38b289bb337646ef83171bb9445603782749d6b44542be4e27846e09ca40ac8151dc6389c18c8eb4a5eb1cec3b387108e8322fc3a05171841e45c2978c20f0f6d4bbe1e69040a5cb03a495652d582ce135a956c47324154a860f383548f7b057c19e47ad80fa1ef43d651578f42455c441529f8f3a15fa93ec275046e0e0413d527782d60932818c05520624c0a93ac0cb176949ce2968bdaa4e314a42968b8ea4cb1e548d2514b81d6028405287b722961232915d22b04e920164029234a0f300cc62b805520f1498e0b683528993011c26452619656496600d808aa4af068c1f4524986660e0291ec041255936d601980411b6948d62f29320a45708dc1c0522583fe486e1e688c4a41b220441b520b842612d408b52018072332496f51eb8072000c664ccc90451232e0c492212469) (ReplayFast.packedGroup 6 0x32cc346828a90af213c421885710ca52fc6018cbc8b271cb42e88d0e83cf1e0468a8513090e079a2a6c5670a9e28220f3c1e703de164c2a654d9888a202268ac5110a1e07bc3c084908e5b1cb42b485671a2a3032a6ac48b091a1e040f785169a2b1cb468a85670aaa306268ad4d50dc63452a6bc5eb0a2d467e0cf919ea9ab1cb4a66c56717f51cb668a855b0ad2153ca6647298e521cb42d954d38cf62022a68c0eb0921533e2b48567181953365fc8c130dba304286cc0eb21b1532e00a8027029d21be008886ea99317a437e85b2a98f1e8c354449f8d1a127a8e2c0472389127e2b68567087a127ca62c86510ad530e2b485670aae1574606541d837e5072a5fc56d0ace52fa21fc56d0ad210faa60c56917f110f62b685690c4610f2435c07d0f8621aa21fc099087d52fe346849ea97b04b401554bb8f564a8aa57c56d0ace2fba250c86709410a2e2b68567295d062e408809b0516062c3d454b9805e01f28fad29f23ea140208dc21b0235455e1069156a04701b4a5c4eb3a0460932728ceb306560c5c72854b98bee10c2a5bcb870dbe2e12a5ac7010a2948e61cf92389d67389418c8eb2a96716842cc861694cf1b241804a3f947e290c3708a66947f1b8c36f8a3e8d971b2c363878aa9631bf43c586cb0a2d52be6018867093d52b687185eb27ae01b40ab54ab894a219e4338846a95312cc35546c18d821afc3c554a784d6443a80ac2090f36405420054a583fa0f5405a81ac8e4f1c9c1d547398e361ce289cc0e32271528e2e58610a943197c353516184124582826cd1d209a3392a4fc20900ee45868b08100a93b12b433d912d8f4a1aaa041c79d010515fe3b686928107082c24e857e8103020c0008080a1cb012c8964efd8b2e166c9bd92d509ae006c218425fa1ca3bf412f82591d0d526e316844ca9332c643085497a20a1862a4ac5ed04e10ebe94583aea7a34f4437086df18014f7e90982eb0d0e4f7aa49c4a7249d03b6173802b01da018417542ed843a0bb2046c015003a0232a48c2091cbd523e10483fe875f2f741d78bcca8f3458407f46ed8b461bb2269c6c309a5441613885ed0c2135c62d18610956b2ad4a3c9104932b35c41e8c3c307a1264e4c98995005552362d193d6a917165c2d08668a1cb3d448728e9880cf10cc0338808a91307f41ea80b51195492e1e3879526724972352c77d0ee61a928b1d0251eb9074e3be87730d5107261d8827f0f3e19cc0e482db039a074c92541c9903a206c4178835072a07248b154878c1a183c39140098012342a5f3c79d0f262f9a78fce0305523c7a615c0311855515e2e08d2c9ad718cc6b54eeb8b923baa7b6c1c11ed94f9e31e945694ef080c53b47bd86ce1ef28d0c67523411b3637e86cc984300d46104cd98b863362931c70524c5465e2fb91968f8f00f43e35387a7ce4a7a77ecefd04a23aa2872c2551de140b601d938708311c2ea20870b0e1e3e82815cc030c4e027423c84409bc7042c353408f8026006c0474c099bc6302280ed02b25ae40b41548e049bdf2acc5c6852317112ad688284e709d2393228dc51b0a522ad2526ca4d14ae12fc51e4de3a03a43946f182ab1bdd439615b90e4a90b02a41d081330341520e00a801d011d51f624b8a0c9d03238c73684e909b63a027cbcea71f32095477d45ef8bde121c6ad4e4580c20922714ce2928fa38ba714c4e109da38a26d5cdab1c8a3e5a8a1cf4f1ea236e4778825b28bd1a6634c81148feb03a408845f18be2091a08dc6270fea046a348c79d22861a42a40cb4516aa0de45554d6b8be235aa763cec71b712de65bc8b82a77f2cc45548379166d4b5e81582ab20593c1e7838f9ea1cb0ac415c8e929e0f371c1308eaa8d1317bc24286889dcf2d1459983c915e5397e72f91629d1b4efc56d4e5f917a426272ec09d25ad396e02d90e49b9f087c1644dad89b63b9a6d4ce5b1cbe138472e4da584ba369a6cac5c71f45098e1318da91b4a365412c8d989b5336a412f82511b5936a66d48dce84c73b1c131825704ba3a32763cf071d12096c7634f0784c2094c7834eeb8b8216ec775547f8b7a170c2e48ff2849317c412450a19f4613b47254da984aa36a27e1d0a10b8e17247ba4fbf9f7e13b42718fc89f7f3f0c2728fbea8fb138c773547b9e3a0aac7cd54799f3a13b472351059eea3dbc2758e3c9edb01248194d9b9eda37146cd8d969edb3db48828e869edb09841298efc9e13371412f8d969ba7210c42784429b573e5c27284ed1ed9366e13082551b4d215642a8dd31b3609546d5485590aa3b4412d8e8a90ab094c1308f088883215422054779dae38942728ede9cf312fc0a28e78a8eb371c6cb82ab1b6151ce5fe8be9092e2feaa38cdc31df651be1298ea6a8db3e3c1558f1a8c2b172c30a546b9e3e3d8c1538ea8a8d34eb490181190f6e4f5aa33cdc31d4e09847cc546599023d3aa31d273158951865aa8b510a422d32a2fcb551696149c5a8545d85c24f528c8c8c3006a4642a2dc05500a63bdaa0dc6cf2835516601e8d92a3b3172490040978c4a0ac404b91d90171515e2e090ac9b6736cc1558d98a8ab3a8c15b8dfca7f33e7475383211e9d406e80d93f8a8a73aa478f82ab1f3d514678a82ab1d39513e74f82ab1e2d3cae7958b0b16de0ef45e1501ba0363c841538eaa9c230ab480e8f20954b)))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c19383250b5e00a42ce80170ac21bbc0a98e84a9f3212c60153118066170c9888228a9eb2044864546fa49a27fa4c0cea7081a10444c08f4f28de317c50284111f2616bc01483091e760c141c489cf097e27faa37c9b106b227a24c0cdc3130216bc2ce946f0da653d479d830f1ec253de3ae86eea9eb0d5c2d7802906060d0413a8a1113d224dc2fd8205119951be00b93859f3a0c5c193832b1e763d849c28e46930316744c08ea728de098477d910f1f3153ce2e48228a5af41ac20d42338bca08ca926c40b082239b47f891ff9d0a138c80951ed8ef61d828eec9c918be29428dcc63d25ad3a0628c8e80a17f12a4206840f23d9396625593fe9c9f034416349578cfa47fa4a9c95712ea1dbc4a94ae3879e42fa503ce4f1cb125063118ae2925b25048cf892c939f103c20889cf233e281a75ac1431d6946264e08c5f149145d680e8992a2070d9c88148b98ce246aa36cd17523ba22e2244c1490dc6237208dc3c1030e1c741f687910ce2126c06d856d249a462424487e30c8620b442d87f70db246e48ba84830bc2046a944c3c1251153c6343840d081e03d424951ed8cf6122a8d3c40d081e19ac33884931439410e8f691a7239d3f66206841102be05844dc4fc781ea410a4dcc9b918be28c275bc3271d6d2bc69df8af09dc712a48114ebb9f8e3b8c18d8fd89c5f38bc1938e589c5f3aec71783131c413aee18883291d751d4e913893305d51d1e3a987470f1553be255845b101153b616083e8a9d71744822486790ce128aa74c3e305a1539e2f59116a2370f5c88d54e5a5960d4aa71d2ef15e54b2e2f987052595538680e89769d6b080475a512d897244b290dc0eb0962045a899c2012265394631b839f054535367288d4c8e83486c1e68741106d5366314862b0f1503de9ec80f6a8ff19f4a6c4e559d0a38ac18b8e54a5bb0c8418d8fe0a40b199432a85b2a3c30b7c8f09378a08b1a042d9862f20892a9e5948149154d03060c8820f03ee045c0608bb49dd715242b14af195522cd45988af1166e2ce429692ee9dbb04dc828444b81de112a76dd47f1dd63b742db8eda9ccf1fec2c792dc9c37084c08b4e17a40a385c73084e71ccd385e27484eb1fa5350e6a18e1709c2386aa6fc29f053618dc1d340a78c5e029a75cc2c1248d38b671683111d71537601d94db8b76177c6ab54d98f461aaaa66c2d101460b22a5fc775297b1e0435540a7a6f20a7405382ea8897112c40454af9f223e2c2738f6aa86f03a4175543381d619ec2588808a82b197435453b38c5e0b0c27b50d78f46447a708c3ad1c22435a467c8cf1d560acc702537796662a1403b8ab09bbb1c146ee52ff9e820c547264d4d9a9a3b7a397d2ff1925131614a872f0755102602a84090f561ea426292a2a5eb43a43034faf8b46166c30845d58baa1bba727c317064e0cac7274e599cb20c541928fae9cb3399c1878e588fc308dc17547bd82be1f843de524d830e0f040d6507984c241e2910c549252947562b991d4a43b168c2cd8616a42303a464ec20f019e3272907c7a50cc212cc35451ff81d213048d7c7a5097211cc35446fb8f6a1bea8a5c0e9286d1e260938152891f084c052848f0eee1e24341914b27e5463613693e105d545be02294bc8aff1e5c41c883b118e22dc2bf8714a2cb0fbc0af87eca2931e540c48c74a2830e1c1a9508b876645940c3924ca097116c823501781b203fa801d02316493ffe18c8eac8be317c487086aa8edf0eec3b741cd839a45bc4594fe384a2094c6dc4da59b4a3bc27dfc79d010612748a04da99f7e36a27c3d41b18bd396e0bd820523fd38663c08e4506a535e690780b69abf169c2cf86109a9b39447d983151ce135262e085bb0b8a405a6a1c4db09ce386242bc8571fc5184e2d3859f0c2534565f493d11f0d343e2d085990c210bb610f82ec997b2c948cb926299670fdc3d2867d0f15309e2e1931119b129ce102820914e5304627a907e95c7086472d48c5a422230a220c441180521de3ca836d118a20e497a883690af400c2708ffe904f16f41308c57239231fa3b7c35f05e21c743c786df2292209c41694328c37080491445938106422ca2345658c36463446a454d910221da24fd10d0d55121e2f5842c832f065c2b6856917da153c2434489a4421cf2243d4af032f065c396874f0dd510f658e814315b1079e8d783fe832f079c0cb94cc83cf065c2b4854f17f1065e0f3855b032d0a2e1b293b283cf1bac39641978e5a1bac2b485670ad6065c2aa8c2683630dac0d841d98bd64b2a0cbc56903ce30440f385690ace30340cb81e1092a162428c81d903cf079c22281970aaa153c0fa85650e5a1b0464086e70a7617542e885cd1a920a2c6bc41e78f02065c0f784890a2a153c29d4197887a1254a6c843d0efa079c2a685930a06121c8cf81970e5a1b4c3b581d5039e1d942b3855518322b6458e849f178d164e24a8ae28a9b153c21e449f878248748b541d98ad2076221ec1e70a3215a424f8c1103b32b5c1b9856918221cb4369876f039e07643b2843c893f14ec0f3443da09605142ae8b1a83cf079c2b48567092a3034a0a855b0ad22b5c5ea8b1b18264f2c60841e7892a53640f384450879079e396849503ce1b0c3c093770cfe1a0c2a685b2887b1cb42ea85cd0b260a2c6a1849f1a990a2e42b843d1abe) (ReplayFast.packedGroup 6 0x27fc24a85af0b3a1b9c0128a1108fa15e425f84ff0a7e21ec23c871090f7138c0148017081a053c739453f942228643c7840d09fe16bc2ce86e70822400423e84791aea12fc24a8025081e16ac4e789fb12ba281424586f50cd6226227fc5a5142112fe51f855d08fa12542d7859d0dce284449b840d081e104425f9013200211e429a84f329aa13fa25fc5570aba15e423e85af0b3a1b9c50884e30a7e220c25f887a8a7f157424a840b081a103c23c8d551ce607040e184751faa18f429f8a5b14a6125c52b866113d20f2c4cf453f88f614fc50c8197126e1e3c39c88db11a622443fb91891cfe27a22bcc5790aae28fc2d7859d0dce102c2088fef0af2103c24a840d1fca220c25f8a110aba21ee43d90bf09ff28b44da8a2909fe24e243dc9fb092a103420784111cb2535448b887b1491220e24a840d081e1044512855d1cb242fca6a8a53123621ee24e8a4c8af316bc2ce86e71422102c20885790b4a3fba2bcc40b0b5e16743738579081e12542068fe5004a2844388c54d0b571034207841109e653544da8a2d12c24f0449c457988fa12542d7859d0dce00945088029002e103420784110dba13944f0919f14b612fc52894d5145a053c734447d8b5e1674373840b081e11f451f8fe688fb15e42ab85790aba16bc2ce86e7081e28fc2bc84112012138c73b81c1081a3fe46b089372016125420584750c7a065c24a8a11081a103c208853518be53542d5878f0e224624529847d14511c46508878f0e2224ac4de82070e7244c4470471194221e3c0cb80250dee13fc49c892d08fb11f489a873889ff1bdc27f45ab926e29844a589c90f32081c7694579942215e42d2c6dd143115e62d7859d0dce00a400b840f08224024271814f1ced153650284bf139d151e3cc85788a0324dc20790070b02402a041c6f706ca1c42012c0830aba284401289650b5e16749d386e7071224dc0148017081a10440aa924d12a6317c29b40838b4a1c740128a11010625b44b286dd0776248a27fc3671619020e4ff85571422169449885a51422020c3b789c0839713fc2a688d4810728442d2878f0e3a0fb449b840d0822317c52385ab137228e451a8a31031a020c50e81cb106220f444b8675135227a41da888306ee0e541ab898304fa48520e5c89110f620cc2bd85790a8e072c23c8500810724dca788e59217e26a44898a3d010619cc87e45ab881a104462f8a47142216943c7871d0b5e16749d386e707da103c36e85ab1492462452988d5097e20cc8049001112e11fc4d58a29217e297a2d5c5a5142210342088c5f0e3a24ec1df85aa927724dc2988a4292630eec38e85aba86208344f445a5a74e2862012d3a71432169449d85a513720f04508878f0e3a061c1f681fb1fb200942d589a9126228744cd8e5901b2244a4cdc937081a103c2088b471472129c2a794d50916291c33590de926315b491445ab9fb207ec508893729e227a450e8379208247742b68a39107a076c8a58fb0804b16944dc83c114221e3c38e818707120fb401285ab0542266c49889a929e227a450e91dd18ea15b441a89130fee03a48d3915b147924c67ec81fb030e46ec41887e91996529450e8e59122516961e08a110dba1e3c38e873d11b61fa446c88c7030e24dc91b89310b4a1c42a81c4a713f554061bc94ff840a511a9d3c55b274d26e6508840d082226e2a7ec7810a2d4e9e50589ff0ac225745088937040244244459095274d13fe25f84fe93731bd437b89b8a83f0d948444e6988f239a2735ce7d09c239aa734c40b081a39cc2708e68823f047ca0f5069840e41a2884c799221153ee10780cd0fe953d67888e9905563d4a7ebc3c706da220a3d9c40f08221fdc946871b1fad16962d7859d0b56169420684110dea1bdc3d98c5f125551be7888e99055237ca98dc0e90fc149961bb92eea313103420886f50dee4622523c56b0ad2291a72cc40d081e39628eec379244924b62078411125928863d284b90d5126d62068411136a317c51041258f3224dc20684110e22049437b91dca45319d498d4923926e186c91482071245432674c923d1e8941663ca91609fbb0fac4f44fd794a6467c4ed4fc58f3e1a4a4d5c6710ce628a4a7889aa926f24dc4ff4fb181b6244a49bc9370a5628427d3cfdd09b63f4a798c1ff031206aa742c71b0f2a1cf263ac0b518e9384e7098ea69d0751ec7534e139e3a0aa47004d439a86384a73acea704a23bea737c1950745334e19383251d09290e6698ea71cea15842d7859d0dde0eb44c0806f0052005c0a9924d148624ec7378fd906ae49944f44e758b5e00a42ce801702aa39d4377946e9ceb334c3ae8017005205542d7924d1336259449d83d902860c1472a4e6f8b5e00a4205840f1cde0c841848fb720163fc41828c0307120e5c42194f51e6139be2d780290816103c73a8fc1060a300c1c48397108620447374e75a0b23e9a737cfc521923ca2669cea7081639bc7e88c03108e22ac73a8e8308223f6c2078fd708163f442d780290b3a005c0aa86ef1cc61cd42718cd31336199c7ef4e838b5e16742b086ee9ceb00a400b8fe10656054c7314e6f9d4e53ec193830f064a39bc6018847115639d419283270b5e00a42ce801702aa1bbc7424e758052005c207873502aa3a1473a875919a63a0a737c40b002e3ec49c18e6ea9f7)) (q (ReplayFast.packedGroup 6 0x1e540ff8894859f452416791b287df26444bb8361062e14c21dcc221043a087c1d283a30ef64a82167c63d015e0b3a1dbc90b076e25fa143c2870f710ede03b89348113007410e80151d363bcc044838b84a636ea176c0af10f5046e4d3821d043e2bbc08d42e785ce263c1e7895485cf0edc1dc894e8397034c9f2411b934e072c08d82e711f212ea173c9a707de0b9c9a388991222126447c891e85cf0fbc4d382ed0442087410f934705ce424417287810cd61df448f81e924760eac483821f121208341c5890307623c6c75182ab1cbd0e2e484890507160d648ab438b875a1ecc46a42ed93ca0fbc07c89a703960bb42b288d305da088410f8f3907163c6a2b2c389043e23e448983ad076a15943988a6292270b9c3c0923b1386455c1b1894285db269c1f782ed0442087410f82e721220b943be93cf13b924460e5821d043e424451542eda2b2072c10f83ad05da2744488898f284a0b24057863d1a09244610f89111a0a0abc15a8e949223087c15682b31d290fbe08d89a70396289c47c8a5d0ce215b4110821d043e4d1c17382e5123a22643c0877d01ae07a491d83ab137e27644f783ef0442087410f879f04123ce478d8ef9071a0cde1c78335066e437a47cc21d043e424247bc72707bd238e06d91609133046c4d381cb11c6226448e48e38236269c0e5849d0936289a46ac909120e0ecc47f48d398c6456444cc497121d22161da898e8fe31fc44a783b3131d1fc61d883c912a91be64c889f7077e272a2b2c9a313e20ec44ee42ed8442087c1d183a503d21df417644fd8b62167c37744d7876a523a1f6c375293d072e07a868705d9046e2ae811a831b16c42cf85ad0b4e4eea08dc9a7268e0b9c10e9227043e424417280d703c21e0491d822103d21df41d581ef0eee19ac2d88027003a008c00a88e30a32156c2a784d712261be444c84fd015e035423982a505920eb40c68a2f149e275447b89670236292a0c6c9a705ce087410f909105ca1e0491d822103d21df41d5866b031a275c2b28954831b0a942b689a705ce087410f909105ca035c3c0923b07da06344b98a63138e07f40c3849b02c61fc20c6c3ed0ada269c17387812476087c10e82e501ae19ac848871d039628cc51d8963136e06343c881fd2445072e4d382e70f0248ec10e821f2122072c47c896914aa046e0fe811a839723540e5818d110a25443f592869133241448389191222072c48a46f99366286c50f89d10396288a27ec91709fa25444aa89690396258a27ec4fd13ae15964d689d313ba277c1f786f90f22226227ec59f0b5a087c48d863d0cd20b1c1d684fd138629540e58a3a89fb07f427e8a410aca296227ec18707da07f42b6871d0f224a2446d88d310c2076c3fb84fd0905246e10f901d27ca26744c6899903971be40e54917945e293c4ea89671496291438d83c10f22061c0fe848892271e049d748e38b1211a42d8859f0b5a169c10f8467203a4f949dd48e19bfa0aa475148d9862a069a465c21f24a1225610f82c9058e18f405788ca9107050c03b817a90f718f49f24857a12a20dc1fc483f8442087c1ec91108f67034ca1247398442087c1eb8e6e8e63199c16444bf843e393a0cfc19f097d1c463cd91608b5f005c07583f502da1c14a0587b72806028408b45ab802a007404545a58bda09b4879459d874e0e8c31b8cfe8af319f470c454d8bbe16f412a86068a8f17242dd8ea88a7f39b44718e8123fd14c63ca933907f514067648f6689ff08040ff81fd151d12fe110821f0e620eaa23fc1ff03fa242223ec53b1649104638683f8881f1e7c99f411f8f42047a206c2bf2471102e24984ba824b12d49f140299fc63692012c84f1cb9007e1079128802f005c4ae89371422007c5059109112a20fc2068411004a290c2988c5f13d2507c4d84025926e284400f8a0b004a273c884888b212a08044ff818915c5005e2b08016803f156c00bca19142224dc2d7859d0dce11f44ff86dd024a007c80880290816005c2088467097d049600f89ff14221b743c781250a7e15b423e85af0b3a1b9c012840d081e10444ed8fdd2312467c52987390a8e234c3d9847f200e119c806401f8a9a007c38d8025139d007e49b85af0b3a1b9c23e89ff14221b742bc85ab0a0214fc2d2847f0f1e15b420684110e7a234c3fb86f7003e317c4d8401f926e007c00b853709fe260425a808a8b5735f42c08d6c8b4b24dc205840d0822215c2c08ffc8af327fc50886dd0f1e04940128937081e10444ed9189233e294c38d873d11b2231c9c9836d13d115360928a0b0b5e167437389ff14221b742a685af0b3a1b9c23e89ff0052102c00b84110b023fac80784e302a639f22a3cffd08ce4012092c937142211f40928547112a20fc7eb89e8824b28fc23e8a11126e151c44688c7024a0dcc4a5453f93fe28442d2853f141611f40128a11126e1e6450c85790a8e222c45f8739139d15e601289cf126e284423e8547111622fc3cc853f0b5e1674373871b0e7a14ec2a6c93714860ad4774453faa0627fc508853f0aba16aa29fc9ff08fa16bc2ce86e7004a28442088a190a9a1b7480744ff93fe11f40128a110052005c207841109fe1b744f08a511296467c2ae8a5b029e39e44ba44ff93fe11f42d7859d0dce00a42058017082212fe7f5900f09c639ac2ae814e88fb) (ReplayFast.packedGroup 6 0x178c35889408823205448f855d12de07f404483ad0236008c00a841101aa268c05a90170fa620ec4f894cb07f2378418f8dda88232054515855d12de02241ec89dd13e2061c48f896f03fa046c33a8089075a250c1b5841110ea20f43ea88611996221c8d0816102be01dc30448158ab6205246ccde111b237c240ac55d0b3e16c4377881491cb09d44bb48158442532c25988148a3f172c334451b9bde146c55b851f172501ae03588e492cb02ac31c829e92c73b5418c8eb092c303cc01547f3893a082c89747178b9a1c5a37ec50f164a1bf418144278fe6109a265c1210995201e2d3859f0c2d182e0268cdc8c13201c119458b8c16162c304495d80624baa4aac36d21aa4a3a00bc0172089030600b80c092a7005ca754951802e48124a6c01722dd1ca600b87289297005ca64449f802e127a076c01701d9064600b8190928b005ca43493d802e468a49dc01724e924e600b91e2926f005c8df4931802e500a300c0170c0124b600b901e9257005c49e4929802e34e2493c01725010a4600b82908d03005c3404923802e34d248dc0171a65030e00b80c2922f005c8864685802e1a1248ac017213d1c8e00b87229227005c5da4911802e40ba378c0170de100ae00b802a8b67005c2d948f9986202b2470cfff1d2d2356127821d2906366a465c9f928fa282244cc385158251ba1c7c38f08e91df63be86aa82ff14ac0bf48958ce63f12442c0eb29dd21ee1d68e2e882f00ec20b44af879a4522247c4af091d164e106859289af1e6c26b43b58b620ed2415c04129e51fbe3f78ca28fc319f43f047f1841a29ca3dcc209288d1ece2b78cb28e771e845f3440d81461032225c67f0895065e0cb8c8c8e73065c6804731832e351238cc197188d1c2e0cb8cb48df3065c6b4466b832e35622d5c279228515961af90f082ff0dcc0bf453186ae1c2a26bc379105512fe0fd916a836308140d8446b86f2463a220c35f27910fbe1e9939a86630dcc19843bb86f246d21dcc21b1a950ed637f8d30874b07fc9de439386c642ba05dc79b01750e3e2ab844c805300a47438e9904ae365a1c6d46d1d450d964708f1a85071704323408985061584044433981d6202219acded054e3782178c07701f90b9e00e821d002a50a2143c929050e271216bc14311f90a0e141855b01110b568ae909d05b90a0e14180890cce373c141c3350442087c044911102360874141898f129e26840c3820105ce0ce4779838f05ae0b54178898d06ca2642173c221043e022488882e686cb159c08d83f1044208743d0915d107a20d40ed85650fed0a0e19a8221043e0224888811b04fe2764110821f0112444408d827f05020a0c173821f20360884044911111963a6c22f84710cba11ac7ad8f5713ba3d7424b8440866b0d94110821f011244441f7833513210d96110821f011244441c6836513950e3610f838d077a3c4a1c6c2a50442087c0449111066a25621b2c2a50442087c0449111066b1fc4789419584fe2732044c19508e6022410f901a832b06544658088832b065404482a50442087c1e583d50df239bc4ac41958112088410f89f7032a0ec41e489df1cde25ca0cac089023616c4110859f043e06544ef827f1e4a3a4c18b86e91e59065610f8f13066a0d5c4fb8221043e0e8c0ca897303fe0fe441e819f14b215a41dc89c7030227dc4b981ff02360fc4013821d002a25240a6815f0286076c16a8e32866b022408d89f70442087c1b2827f13be067c1d183b9032a29640c089c712e615a40ff8359066a20f41fc436593ee087c7938a6506f225221adc7190e361c748cc433582360fc4110821d043e0d647d28f051e4e0cd416a81da859f1e54a478c4911fd0a1e1b18365128908b61c9828707290226110821f045a02244d282cf0e620f341d18195129d0b3e2d8859f0dd20e347b34089811208b41678027002a0d6c3d98973078a05341dd894886b75094069835a871b0884764435b86ae0f1c1c681ff0f2a225410f82c904423b249128837117e07fc3ca863d0e820d6c39d438d878e16c42cf86e9071a25c21adc221043e1c6438e83a506b62762116c22d07690eee0a18e3a859f0b3ca1243b593ee16c42cf89f30dd20e3636f8f668673088479a42cf843a09c406885aa845b2644298899113ee1ce41e9895881130b3c11689f71322272c1dd942512fa0344044422d871a12fc19c82cf0b62167c2d6821d0b4e26944c787310f2a3bcc6798e9b04a20fec41e8835045a0814493438d86720b3c1c689a5131e240c39887950412523c679866a871b509404480d3185d0ce6167811b07e2088410e821f131625dc4bd83b50f2a12fc4808ef319e63c4c79a80d90412135c16b838d107a20d40ed928d02b20ce4379835512f11cc644289908cd720f441a822d82360fc4110821d043e3bcc7898f35045a0b5c16a838d131a4a340ed85658de64f1a1dac98b076a25ea298c7b3185d0fbe10f8dcf08e60b1a1adc54f13ad0b3e167898b0772271c110821f074606544b9811b045a27dc10e83c51de50b3e110821f07460654167835b078e25621adc3d3059f046c167835b045a14c44bb42cf8442087c1d18195074a1c641dc819f135e26344dd895103fe0b3a1adc21d1d160884781821f074a1c641dc83ef0a620d6c1be8f048a63088410f83a3032a067c4be8985129a))) (q (q (ReplayFast.packedGroup 6 0x1fc04483ad0236087c06a84fd0eb602f44c3890112fa1e7c6738183015e538205ec0d50179038e04593b481ab167c2d3861105cd01fe03f85b10b3e156c377407f892a00bc03f8a0d1216127450440bd8c26235203fc67b011216c42cf90c7298e1ba2017c02f13c9015e6cb92331b6d00be02b8a0d00fe00bc485855d13f21264504407f80fe256c017866113fa12540138015029205542d882211c3e38dc3538317255e4bfa03fc90b005e0224011801507d2035403f895f0932156c4b5407f843e088404483e907be1c9c0c08027002a156c3ae815500fe268451b80b50292376203fc089075a12643d08c75132d015e017890b093627e2017c089075a046c1f882cf0ce6015c2b3879d031a02f406c820b01fe038ca488bf122ba0b5441e883510761f5440d88b7110e42ec44a802f00a6189415885b70bbe096c32688a7115a22a440890390f821f243d78c93189601fc95a8607030e0cdc3de40ff841603643ce85670ce6218c42d91cd10461f5c45990bb05ba040407f92910d26014c01786250b6e096c32688a7115a204481c87c10f92324c625807f256a061c8b240e3859e063405e89eb00ae082c08d867322aa120c07181950d22046c0d384370872101c06c821521661fcc2a1814b111200bc02a85b70bba21fc3269067114e1c7c0c584090a89069e21c820b01b21e7433990bb2086208440d88910faa22cc8b3810125221a4c01785b72601065602b80bd04160b3c3ce81a70235038e05e82cf031a27ac8aa80570416046c3ce867301c6208445d90bb25221a4c2db8195034f476c2be4195a45a40ec96440e384161e7407140bd817a24220c6c2cf00ae02241d6818d11a624220c6c05704160b3c08d80bd031a19cc348418d831a191431e811b0a8602bc06c87f300de19cc99e85fb04161e7461f908f043a4f94472418d823619cc3ce89eb031a45b408d80d90ce6082c0c6882105ba42ec31f86430c8a1e742b3821d0bf6069c43187d7020203fc037825b00a6065413a88ec834f046c06c8673031a208416e90bb0c7e190c322879d0ace4554241840700b6069c0ca8542834f046c06c87f2832b20c404483ad02360fc410a802f04b61cbc95a871d0f8a225c0c5822c831b082c44891bc81c722442be40bd859e015c04483ad11a5015e0ca811b01c6036416780570ce602241d680bd12b225cca488bf10c7a191405793e5129d02f60ca8089031a0f5c15280e3059e015c08d80d90ce602241d68215142a27944fc89cd126a23cc3c8949117e2523c2b6871d07da0dac321863f106a490443a9161105a4a34142802f00a602f4116818b0f8906360ca811b01c60364167868b01120eb42cf85ad043e19a40c6901d015e2fc44f2419581c6015c4ad873502360364167867301120eb4013801d0046087c00a83dd0ab252445f8863d015e45d2071c057059e022408d88ff123a038c49083db07ba1564483890303921c842a9891881c7046c3398089075a242407189030c8a397c10288fc81c7242408d867301c620ec45b90990c7a072a071d25d11f9015e08d82cf0ce6015c0ca890f123a241c0d681a712421e440c3811b01c615b404483ad0442087423f890907fe20f441a8ccb10364a340ac82dd0de60cec1aa8904834f061c47581a3023619cc04483ad0442085439a847f1212532c8a8879f19f60ffc16b85b7107a20d43f488611036069c8e991a1239e189c2ee809720ce00e417a8e20835b061c08d8089075a33ac13f8921239e207441783950e42154448c4195859e015c0d681fd0236036417680ff0f9a206c85d811b032a0632176c027003a008c00a80b5132506b616789e50307046c06c867301120eb40c1419f9c9a38dc18b8e1e830752441768bf080af015c0c1883f1429060e013801d004600544c982cf00ae060c0fe811b033e02241d680b5202e1f3c84a81ad14b206240d38143129106b601181a3002a035404483ad0442087c393818111b1060e0d18089075a046c011821f002a24841ec80d5120624248dc8cfa80af0b3c3c8819f0712046c3398089075a060c1ad80d903fa433c4cb88ef082215b40c4871b0fce1b640588057090624940d6923686b71e4404483ad02362464481871b0c8a22d446f4183859e1e440cf8389023619cc04483ad07e20a9423f835b121e2464484856d01c6062438d91b107fe1b64321883d106a20cc430881b0fee44dc8d091cf0bc2060a1adc11b01b21e440cf83890ce602241d6867511e227ac4f6835b0ada062436c843900ae120c0d69237125d06b63c8811b0ce602241d683f10fc61fa440d887f0fee236c85d91370bc2413c0c1c6b50771015e0c4811b01b202241d683f1042a2174431885f212a220445f88230fda1dc40c181ad226e436c16e80570bc60cec05986b509f61bea33ac11b01b21e443398089075a0854a488bf1291e18fc05880b3107a20d43f487d510c2206c0c1888721760b7402990d310261ed4202848311e910464c7819f13390b3e16784108ab302241d6811b13d627dc1ed83dd1396264413f91cf103a1564417918713d9104650489e501120eb48ac42cf8aba2054515841114c6247c4b781fd023619d42b688fb01120eb41f883e313e2067c3ca82cf14aa339c41e8835106e1c6c05880b30fd220cc430881b117e1fdc39e873f0306413c85a91a12272) (ReplayFast.packedGroup 6 0x8545c045e786360c2479a45e381a24eaa2f0c7af0b1516c6258864e8b5b117ca19459181de039425d4575940e258c71145739296251a2b8d0f90c5e11d22b7c397211901a6034806503ed156609b86cf18f515162dc9034836706cc0fb45438cf612a44049047264514862f685a50d36248c2d986ff060d146e7568fa104c2372227ec2e127ed13ee0848103050a07da26ccd710dcd00260048a66898700248f040f7801203da23fc00929b111ae004874681830024060443b80121e2221cc009296110d600487d888230024a4c440980124f621ffc0090d950fb600486c087bb002475943db801221c21ddc00916310ee600486c88263002409843b7801247421d2c00921d90e56004872486b70024877433b8012421a19bc0090d59049e0048126860f00243c541f7801207da173c8d11e110b560ff83c510ae0e92142c00903661ab213fd04723f901ae23c805510d6128a005c00900d610c2002c00b000a02e212bc04326650946030826d22f107b61e6915683cb00e495e41ad8ff61ebc981417597a6148c56241738ca61aa2004d0f50011055614087a8805b09640e1905e801300249c5802c82831c1c6a7402d98f209fc0168d7f065632ea02cc2b7247900b6862800982e60554128800919ea0c9463c84c3165604ac0a881c118c10026016815521ea32ec0b98ca70d8a09440ba80591972002498981ad09be04ec65587870ef215bc2b981e503da15d423792c326b2118462a84f5196e1a8c0d28141184906b665c90f51976137c2b98575264e32e46588cc1195e30442e0803f25ad0556016817302aa311461b8c41064a1b1461a812b255630cc95784c282ab09440aa8173087606b42618c7921ea348c9db8c68835b0c9487a8d3e82ab0944685802d0012096c0b98155194e05d4362813b262606b42db8cc082ab0944685802d0012096c66881730b7a06b409d815518ba095c303889d114a40e44008c4b18ae0ccc15a8d2684af15bc2b98ae0835b342c0d68cd10ade15cc63c895d15c24bd2128c27f005a17340b9924321ea348a0f9c4db1a3d00b668b8cf502e60c9c1948ca718de04ac01684c325563152016c1f3064e094465784e1065231bc0b98ca7005a10ec16a88430f560a1464f8259001e095a16ac5c502e6329c6108c37008a4e0c0e08cd718a90a16193843b03e6095c0078337182232c212cc26b2639095e193832918de05cc8fc8ca684a30c9c1948c6f02e6329c095934083e7016465c8d77064e34ea02cc4bd265a4cac02c402d805a33ba0b9c173061e43d42b7857324da32ea0bacc7909864ac462a417382e60c54652417382e631e4652831726a6345a0b9c56f0ae643d49368d3e82ab320c26192b118c900b60b9802d02aa342c12c800882ab05d487a815505cd05d601685cd06ae07cc3c1830724860d420aac02d265a05cc1ab81f30ae61e0c2ba817504a2055412b831b060e4d4c69d835309ea425c69b4257805a4cb40ba817304a2055418f85730aea0ee484b8c8f09ea3222128c57504b2095c1288d0b197230dc27a8d7b196105d60b9836906de15cc564402d876e05d4016825d82562caa0aaccb909ea33f2016c3b702ea04ac0b9837104ba331418e8cab038615bc2b8856302aa1cd4016804d05090976190825d189d0a169958cb9198a32bc16a84e10dc905ce0b983b7050a331418e938b19550a160b983b702ea04ac190831b1a82070c96d92ab02aa3604635804d056e48f46a8417586760d6c6954173a1ea0e54996857302ea0c7c65d8cb919fa05cc1dd4175872a00241ab878303e60a141a985ed273e17341a886c50b661dfc2b7857303da05d465d8c6f26a604ac9b2937519564aac1d48cc118aa0a5415c851a82eb15cc2ba83570f0607cc1428353212e0c6c0ba86eb265a15cc3ae8d3f1a6e34ec27a8b4c82eb0c6c2b9857506ae1e0c0f9828506a6425c1ca8009265a09b4375875d1a7e311469b81751a750a161ca8009265a15cc2ba83070772425c2d282851922323c6448c3502eb13d40ba8ad4850b0e540048307077216941ab932d0ae60c7c65d8cb919fa0a141ddc4f515a90ee6639831f193d0ede1db8cc5064631ba1dbc31f0642326a1cac3570f0607cc1158353157d0c1e1ab902726a6338c653830719550cde2b98575066d0d6e1908ca686770c341848cc4866f17ac21a42f5a9020bb61b7836915890b9e65d831f19210b5e022814c859f1734a5341c998320b3c56f40598ae215cc02c93290392323a16ac6af0d66136465c42cf8a46302a142c17102e6310a13fc56f0ae649b2116c36b15d9085610685210dea25520e5c16120d107266bb832b1971016602c8c9b18de0c5c63e405980b234ac18a8cc4835b014c02a8cc6834f0dcca174195840a0e4c8be815f045617ec88a83ba831b1e8c8fd418b8ca619642d94187a32e2c920b3c5e70b9e346c21840e384e6024205ec6fd02ce1442046c5cd09dd00be38384151092211445887af0b21005600a808d005e0edc05e401d8f46505200ac1870702007400a80e2830f08741108ddd01120eb400e8015011609d42fd89e5126a283c50186f50a4a11aa0c1cc570ff2060681c92491895052e29291a481ff3ce47c883171d4503566f08df1062e381a05ec22100ad01fe7aa8e99062e3cca017c02f00fe16c42cf86e901121d6c3a8904880ff)) (q (ReplayFast.packedGroup 6 0xa9414384b718621d5c47787a509821aac3af86790c5215741f383ab0442196448148ef853a1456640853b1c25127e3d18657093d0d8e97e836306f22ef21b3cce124a63162143c08710fe0a748ad82a50c1e183497b826f04a21bf49d5946f0a2a0a1c94284c10ebe194c2ae83e70a6e240c93183668a2b09bc30692f727561bf434a869b0c1e30e4a19921b03b25394316820f06ce24142d9428784de51bc34a869b0c1e35ec4778653050e14e421c83670bc50a1e709926d0a2a252c5078287280a24ba477d263116214e4709487f853a40723b9c5d90bbe17742188ef6873b3c447a982b11be50a7614e847307390a7693882a5073a0a74317826f04d2446498684b727560e0443f94bd06a91a6601f8e1e853b49c434c839d053a03a425b947f022e083ca76429d810a1a641ce829d04e51a7e565926b17c50a7631782a5264613044b29433261a087c14e93ab0d2e0d2c126469786a224643ba878116850d2e81185f50a7614549368f791f023e2c7a78479279a27d4568429d853a4ae434f8697021e1dfc183834b10c51a661ce862f054a4ae410f860f0c1a4bdc34d86950b6604541dc826d286e0a7499191d5098249b429c8f3b1d4e0c247a7439d873a4464152869911de12dc83a8d670ee523be1368de28d3349c41ce911904da4c821cec39d264110362e18d94873b0a9420692a5072e4e741ce826f04d612dc9d686a90eea4d0a206c901073b4c84152896528660a741ce86d9157e23bc1fa8271022a1a6481184b90d4222c418392690e0a14e21cec21f054a4aec9ce80a3254a28841cb839d010e09b4084810311aa1bc446f922f24da4fea1ced2a5072e0e7495d860d0c1e09c420687750f461a841f493ad041e0d443aa48d5810e087c95d939d01464a9408481031442237c29c440da5a2087c9ce92a5073a1aa419d810d11aa0d2c206491f8c5a202248ed37b03de202248cc6ff06a1243e1dd9116920b24148ea490b8a9e462a266c4cd0c61242623a854f26a9241e1cb83010b5213da482c60f0c1a1dec4a2833b07c90a8605482a0920716cc8c989268e2b1e5c38a47998f321e3c614490184de49c247fc5c50b924f9c77648fd8b9a0fb437447558bda0f723a4c467022910462e594a329161d543a4841091f70b8413848f5818a1bc4081810907ea24ec917893103ed23ce4a682c5026123c676e90568e5717aca5a433b87e60c1c19d872a83e31e140f885148c7718ec4a548e58ef62392477d297281d23b617b83de90c7491c43192b901ca07da475c78503e2510c683429d8c6e0a72472c63b0dfd2386062891091bf24dc48881f691b717446368668853b0e7c14e4875889220223becbc710ea2ee23b9c7a307d11d5e3b9877c8e8f14e43a3440d881a0e743ab48d98a76508c741475786b60f7237bd2e106050a2e37b828a8e971d2c3ab48d3a5a2078446948d5821a04140fb48d3a64616841ee48d18dfe0c1a45fc065049522eea308b4516ae538c5a848b5854a0fa2459c5390c7d22c628c93f0817b420405e48a7827200aa315c62b0e571cac2d948879832221c60f4897a3aa1c042d9435d95be0d745df488795be440c5df463f9caa18fc9a48ee8910316a4150487f8eea502c1c048758ede305a438c20714d921ae3d294a890cf15249aa47578eae0c1a381ceeb08e91bfe38186ff0b6521863af83e882370b4c08d83f7054224444304863873a02a49bc4861873a07da0bac17517ad217e5948aa715a521763a48755060d07d60f181f50231215e9318538909310bc6ad850b20fa07da420c089126e0ea241fc0350b7640c2418c0cf102920be68888a0905b358c6ae459d8146167414d447f845631c41dc834908fe16ca410c7a1036120762e08867118520561e783cb07922c8a261c4cf0ac50ede04480e9002e19f48ad9203076e4eca040c1711082429c04040ed8cfa2b1c02180ed07ee02249d984c30332244c09785a5074e1dcc355481380c6408c3a94811a8fe0f420b7c16f03ed1fce2e5862f0d3a09b4290925f05411fb661087070bc2211217ec2fd0b651f9e3a683ec8fc717743ec478981121e221e7c3cf16151f662dd8d568ef31a54923862f014e02a43bc47d78b7a1814a7c88a28f9f0d0496947cd80a6177c98547c5a76224aa3dec04300c21dc667f80a30b421dc414d45ad8b5a408a3c5cb9f157a0de45d64025806a01f401287ba8f13248c1d447878b5a35ea3c1d41917b51dfe1ad824c8ef3022430685cb0d360edc2d94771811200ac126819905ee167214cc0a3053633fc0448043010a24dc2ce8299157d1d6e095802a8e8f49b474146e78dce238239fc73f028e0524534473f94e2050c53d473d8e7a379c2db8de48e7b16f42e18e1c8e5f433496f429985ee0a6401547279d5a40a47d14725a8aa3e3a38fc31f06463ab237ec1e303ea045a1b3c28713e624bc1b389ae8bc718340c5408b80be178c04546f3802a244c1a986f30df71dd43c086a88de71bcc02f808a8de70d4c2f486108dcf0cac97f46e5a89e3dea36cd26f1ea51b2e9678cd88d93170c830907104511ad601c8cc90d691b0648885108d6b00e468e46b19c3e0c8472646afa9660a7a0b9c67702e51ab61dc83028c6b18d422646a39d4e391c18a8f3a8ceb11e48264643864a0c9c726463f9caa0cac18a8fb6842b2e145c38b7d16de) (ReplayFast.packedGroup 6 0x3cda1f2c3e510c7033c43148d187e607da45ad0ab1b790f9646780510d3a4eac08a802507ca456c12888b50ef6450444c48b580a21a74012869b0dfa243a431c8cf11690f96028869d27560f94290c051054a083c908886287cb01442e5862f043e009434e81150dfa1a5415283e50a42210688c8840919f1974028c4b700a21a9a42bd3a51259200e2ef88031895207601886e0901745ec74347cda95634b23a3c0410bbe09543ec43bd8b7a0ef223ec47d0a710ef601983bc8dc3096c3e643bf8b2e44821dec261206109962e482532299095e23c84a3298a3972028c85708de1b8475582570bce0efc12b915b004a0ef48bc8051221e16d411586e10bf61a2c07c874706ae233c40e93db11860994422880b101a219440d883b094a44e48448b9e919f456c1288d968e8f0efc1de825722b600948bc8019001e465c61c910f0b6a094442b86e1100e12dc34580f90e8e230c4228865094a15dc37d88d88e8f367c6d9845d1b4211e45e78b4906ee2fca313c627013a11e481f8d6e877b009412b84b70df6233c9d6914107791b86370825722b600948bc8019001e465c2f68807096e449c37d821311b11b86468874704ae009407c921d0bce3bfc2e4805304a62d5497d86e1255e3e8a468c25722b62344128947491a3095ca3a88cf896e215c37d80250086201c46788d124be2356489914091a300941bf48cf90ae010c12b8025096e53d44678ac10d521e04473474784ae456c01284b711a217b48709197224e084c23e874691a31a2c12b915b077e234446a80f905563bbc2f3805304a64f6a46ac25728e9234615580f904a23bbc2f380412162210c42287ab10ca1294251857708ee35ec372907f09e61d1a1dfc257096e0e3212bc02529660a9442b8cff077e12dc83a87a3004a215c88c82571ace205415283e91ec90efe012885729660a9467f9119221e173c46884b720ea1e8c12b8d67102a1a2c07c83bf11aa52b423b881d07d23d5a46ac025100e215ca5982a519fe12dc05190750eea255c06594230a76009442b94b3054a33fc88c84b720ea1e8c12b8d67102a0fa47b043bf804a215ca5982a519fe446425b82571ace41d43d183e9077d234625b90750f46009442b911904ae359c40a82a507d23d72467c857004a456c12880430eea239c1de43bf9b2e371c15a8dba866b0a9c19a8b05077e2c4a42bc2a5096e0a7480e8025108241d407487a3022e083c1f44841822a52cc837483f968a2b9c5a84811968a047c5a847d79e863a6415a8f528f13316468682b719451dc61c388568ec3400c6ee4757a4da22c48118ddc8d2f384460445e7a8a23dca063ce9b1ec636ec13080c6893f3a6c7b182611b750ef656083b1870a53d219ac3b107962c22153c3c907aa0ef45e24287850e2f741df8bc285331e8c3b0428787960ec45e640258bce0094990829904ea08ac6388335050e03e4345824f054a11c425b92030eae127c1d48f2b054e083c2fb9468893f204461e42a7a8d6127c153946b1b6a3c5c6d885bd2061179e127828705320cd4012827526421a2c07c85ad018d127e6cb8e9f107e3a72063ce9b1ec636ec7ac85bd006640c2012c0c7066a0a6414380f90d16093c152860d04d644642f3869d08e230f490181f50f121a5c24f8f2b041e51a422f87711d0e365c7478e9f1d423a74029847900491dc61538f191e2e36c46da806a8d2f3a6c7798dbb28923d5a2f3c0c704d6446419a8299050e093c152901b273a12dc35487a307a203e47798f651b76014c9ed846f1ead031e19a8299050e0224127827b04e2183c30680c70d3a1a6c34a83b724064eb461e87890bce1dc423f86530d2d1dc615288411e55179e34d869508e2022474d8f431b763d5c2e4877108fe179a3b8c0f906c64642063c29904f609c419a8287049e0a9480d80a328ba12dc35487a30fae233c11e82370ee2031c40a48cf8fae0a9480d80a328ba1aa43d188151083480c1158c71041e359c3aa47d781f23d7474d8f431eca36ec2e180330fae3d5ca0991908faf03e4345845928663d6c811806b1eb11ef67cd82b51d4d0cd69388299810e021414380890d16093c15284b7066a040c14c86a70eae11c43de8269223230f4a35884107020fd4060845f28661dcc7958e9b0fae3d5a3dec335096e0a6435384710eae040c0848087010a0a1c04482a504e608ac63880ed10821ef4060845f2866408c7958f5d1d363d5c7898f5b20563d623ded15b045631c43ab92070efe1e8c41840ed81da1ef214cc335050e0224137826d11ea0a6419a826d223230f41378287240e2afc32b472399c20a9c65146579d320a9c788449f9d460a9c78d429984da4464137833502060424043828701120a9480d88d52576028c9528299250a3d3c46f926c866b12dc0438085050e0224152829d0dfa30c4156862f066a195c3ab872304d2446492391b7264600841d380c1029a0be424f923f102a21fe74d8f67065638ea3bcc46d1ead1c8e14384b7054a0a741568657066a18bc9d580890d2e09cc11b823f236e0be40c5465784da44643bc43358702195a156d251066a0acc1568e8e8caf0a1c55f862886cf0a9495c83668c533d0c6f982b31d310eae32886570e46234214ec8cf1d3637d415b8f64850f0a1c2398287053a0a9406783e90ab6320429d8e82850f49c4043887f053a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4652041c4b7010608740d386a702b20edc11f823d031609ec043815f076a0394956415f8d4e020c10e8159076e08fc0c58653266208f4a5f81a7004a021c1da886b018a10c49d5940b26de145c10a4159834e0edc13d8083076e02149e9912d004a2d945b7944d02b1020e25b81a704e6020a0acc025170e2e145af8b810f622dea041c01d004a2cc45548b39166e21942fc8025034e00745988379040a52fc34580f91de210047a888390fb6231c0ac835301062cba0acc159278a4eb2041c379040a057c041817d02f21b6c40e434b821e041c0fb41a7896e069a14ccb6f11ea0d2a0fac897060d069e0d383b704d61a9c13488de834f07d41db8381034e09bc25b860f0c1a4eb433c8089128a0eac3c08695122e0d54362829887570fd43d183ab0d5119e608a87a30c1e446492a83df0cba05cc3548cff10ad069e0fa88310bf600945588b85170e069c5b7465782761b9a2fcc01d0cad15e6420938f16ed11f641883ee83eb12dc353865d06ae0094418847d0aba07d223ec8310d4e18f40128ab1170a15e45b98b9b040a11f22bcc025170a2ac45b7820710621a9c31e8025170e11f61e38876876f009400e8b3287170fd434d865303161bfc1dc835484cf3a6c1c58ef2838f2e0408f8b6e803b12dc1db8267038e0fd412793ad003a1e0433c867d0af24a141098551224e51a429b8f8706a90ede0e3824f076e010c23e87810cfa39141c388e688fb0edc085801d803a099a1dbc4b7049e071c13387a327560edca0a4267838e093c13387810cf219f423e85790972084c9d69127228115e6418802506ee0094076447d896e099c33e824f24be520c0e387811c8a2354133824f038e4eac1dbc3870af1099e0e3824f0bf2099c25b811524064eb406780cb2966201c0e983b722b6446427b83e90ef10ede25b81c70bf2099c12793ad022a46bc418880703a600941bb80c5019e480c2fd86af0ee2465c1f483a908fa2c9479583b68ee312dc1278267022a46bc0e388310ee251c2403c24f100e52cc2e5910f11dd099e25b85f9124609444ab822b00de17ec0129211124a1aa41bb8aa50f1a20c4133880f101a224441d857b08022dca492c5f9124617b41279116924712dc0e3824f2906249437d892312764502491c9250df6093c49181c6924b17e40e3824f290652cc2e586ff24be249446ac04311a924960e3824f290652cc37f8923a75645022fcc4b7106217e48968025022a2e145c38b8116de49940678af88bf312dc12794bf12462494021935b2666018c2fc4925a25a009449193ab124217dc29d94b50429248e0128377049e44b4418892122fe4ccc0748043022e083c1f74921849e0e1c12f491b8ac20f7a48cce751e9d0d867de8f430e3e38ea0e3c1c7004a2dba0e3c831038e093c1c2802506c224167a789038ab614ea0e3cc53004a0d840e38901908223de1f48f42838f12dc47b83ad041e093c64e80cf03d2039c0e3811491ef1574012836111ee410455b8b6317362e34102815f0f2a051c64b436186ea0d8455648f7804a1d8a47ac3c515f1233e1e08b6887670ecc65047878f0e2e3a432c79b0f2a2e72420c3c7078a2bfa1dbcb85076e1bd45be4831804a146494287628fe713b42728fce87f71e6c1fd478796ea2ae457e91e5173918ee3bd863a87df2ac45c38b8107de2be232bc0250a3214b49428b3486f723dc1f4437786ee2dd41ba8ab886ef0ddc1bd44a396de2b9c5c043b796de2e14a088af886b731c41ad434b96de40f45c041f5970e2ac45b78af9030f47945bd40ed96de4dcc5c040c7970e2dbc57c84af16fd01460c38ddc804b014432e84a30696014406380ed03ea30f41e8802483eb1a6c2e5869d223217b41db4025869603b4251805108e23d5c063869d1eba3a6c012868b01f2456c78987f30b9236ec0fa80f90bd6465ca348ef30426094c0298b4516a22aac87d92fa81db014406384a3004a03b48ad82510f0e445c2f4935b00be450456083850cad1e1e076915b04a2128c028869d06961e1c22f85ac8f0f01443c384a28b5b3c4c7ae8ef31eb2189c7ad40c7894601444188841187a0f4488c84a30696014434580f90b5a031a420c8310696009434580f922b651ac1e88e9b1b76031c2de8033232e1b847794831894620c4251805101da11c41a58043004a1a2c7ab93331d3623d4a3540ed8946042c084834b00a20a9461e80ed22311fce22f8f5904ae3d6a251d271119e0f442514779874e0a5c48d44a380a20d2c15683670112009415284b709461a543f9884089470d2c02884b71eba1a2c07c89011eb21de474d8c03108a2194251847908b63d6a480c34b00a212dc34580f91ec63d7474d877918061d1c4228ef310ca34a481148f58e8e3bca477c6ff2281226601d8d79082d218e1fa8913005607dc0998354838f439c0e3416f874a05ba1a5c863096e0d2c08a42e785ce49e2435c44928651c0621c94b50b65148638085f88a2b19f4722434b80a211cc1a543e59c0e3ab41548f2286970f94028865d26620094152925f290614841a5867d1c8a245c9ea93a507ce157428a434b80a21974152834b27460fa21a5c0250a420e1c1f2886b004a12dc9d594bf2282014444c845b06952266028865d004a0a948bf921107d1148601284b72756014432e88990a4253b246fc4730229236674e8f75062e) (ReplayFast.packedGroup 6 0x4dac2f784ee91eb2b4c0a18b1689df14e428484ef10ba53b2477c477249e534472288ee898f1464482400385ea024407c83871262215c7a285471176106442687cb05ae116c31c88f500050b5e4a98df2800b024437e93ab186200143db820f070e131c17a808f05ae38e436c86b909de25143be875d124624024aac36b1d19219e43382ca80073a346f986d916f2000c1688143271638e2263c45b12610016048838712620bd47a78f451be600ec22d8f532162210c426886d0f9649bc7a28df3007603e496f80051e2218e49aa886711ea14f47a6926d09b613cc26349539e2251bc96f494f9e9e3d144a4c4e91c7123be7a28e991e8e3bc44778c02928b3a6471c83151e651df638f877c92871bbc9d883ec91cf0a94473494188aa24c20bdc14302f52316462803f0076376a397c6250e5d1c7e38f86b0927b0cac74f432986523ab249dc20f223515362a685bd23e124e642b861892630bd4048808f0dfa30c49d5893912624a641c3877c926311d423689309273439c1ed82d6920f241c754493597a24dcc5fd4931870e0bd47a28e991be63d2445d8099180621343e58931012203e405c875f0c5124c617a8387012203e47a28e991be63d2445d8099180621343e580b9016e0a9492b86288db70f5c36d492f851a0f8a496d1b117f107be246848b249e07840f79408924b020c182492381064d4248ccea31227390c1958f90920f39241958fa08caf1d6446d419f8cae067a380d1690e0122ee02088ba82bf16842cc815e920b3d4c6f98f451e963d442e0868d17b24dcc3e648f9896a49b247ace1b01ca242a477d06b26bd239e4b2901c90cf219c23a48dd962a2c7246acf451c72138c7a648d3951a4dcc54e46818b3619a2298c53128823d443838f5485d71a0417548c59bee00dc71e48bb8076378244bc5ff1ea1052e3cd814a90ef3d2c7788f471e22189c7a4486b9e2216ec816434d8dfe0d32432c78106a90ace7538e0105663d8242bc01d012121064208325061e395a420cfad062a3992291ce491d520c5479e41cb8a46072a0a5c3790295005e40780169063203c4a9481584de0e1a2bcc8150af1178e15f890685bf0b7c469438b8716178a3e2c6950f890a4640782908d0b203c34247998f2e1e6240ec1652309062e0c5838b87160052407d34700290d6e115835a901b00d4462448987a61222403c79722891ef61e48c748e8308043a047b1856e309a3c3c22112711df671c8e9906563d52121d05704864dba277cf431d320c9471c44d389de134c09c46318f7a3d822d8ce9d1ee60adc6fb43779c3e392c15b8dda852b0ddc9df419983320a522b8ce9f1d423a1c75186271d1d130671e8e9d062a3cda25cce471d4e0cac7ce415f8b5215c2012cf751d3a0cac71e401d804a12e400e919d003a1984260815e88832d045aa8b5715e6110455544c1803a4a5c068801d004a12e43d285b114421304072943b0a9e18c2128d3e904a114560a286dd11b912de1a8939f122509469458bdc847b00ac49388f8831b0b2c04182a2804b007406884b70049020e165839705a100963be823d0106009400e93ab022a1bec35383530a2a09440c6913f230253a23bec083070d12c67bc8ea71f3241e46e14083803a1984041932087df00e4983408387de00743308082869b4e7c49e4083803a0344012932101060d3223ec37317bd0bf61b6836b15c902ee1b58adc804b0074068815f017608f429d801d05fa0b2c9f2860d0962356c94b84b705fa093c23e80250df64eac2d28abf042912c604380850c1e1834a198c39096243e405584330df61bc426885f88ef30ffc28946af941e501449a465f9d8a347c7e045a58a32510a17ec01d01a20bf22a4c5c320f50bf617e815e87530f6415142fd8d5e169488c801d0a92197c94b83a905960f6417e46af803a1abc2a443a98cbe0b4214ac089052a0ea23b8c13303ed15262a480d1003915260af801d0a9208f4168476f9a3a475c8304549958202ec94b801d047a0b2c05d85a5223211f425b940f0df64eac96c83d70ede35ec9aa85490a76145c45d926d12311dbe00e90d9286630e496c85eb011e0e5c30b82d70b9a1b9e3738e388e532bcc5ab83cd16891b6e07282a28d5f12dca5043b5876a2c8233ec2ff0d9a0c0223ec47d06f919e63be8c1885fb4b64a074295852a0bf41d345f99222144a23ec0bb07df09bc0af43b7810e1bc448881310a2d0ed65838b230ede2c0a1d5cc1f16421f945e5438b803a0344a13415f896e057a11ec661003902ee25b80ba834f3944165415fa7c6007205dd19d003b0094868801c810708dc88c401d906200740d38904803b0074012808312ae446490880bb046e2bc205dc0250106255c9088b6508f9020e0d38025010612dc418823d250a084c3d2855d0a6e337c0ac815f16ca1e1c05d8aaf16ee2bdc5b893c116b902ee012823d0f4a20c40d3855d01064a1429b84b70426337c0ac815f16ca1e1c2fd8865071608141d58cad01750eae5b38af527962d821c5cabb155a2a7c1458ab2847b0094868823c869b12dc08a93ab04a20d4c1a687750f0217a437d822116860e2a11ec831010600941f78831096e069c00e8025019e045494b853b042b3f0491e8ec482bf0fd43d282130972498c382905718be08742f6912728361b3c3078729122e0c1a0acd0e31af6)) (q (ReplayFast.packedGroup 6 0xb94969442f84d6441a172d13b05c903c69ef80f101ea10ba172c2e52046165c8e340518cce014415285cb0c22168c91f86191353093c4d049a79baa0c5c6e549a59d5a3c041298dc8910f39746d847e58ae219e691e802483df4b640f743b59eba3e441938ea28757221c1da86790fca4e641d545758aea3e9a028c6670dd60e1c02889a384ea3ea40cf4051a71601424d0d3d10d09267e0e1819e80a30e1c33380510aba0a9412783d3133b3d5c91e8e9a9337054471d498182a2385a4bbc035007e3632124c2c30e91014612482c30e9209244bb89810cce0d5c13e899b1b3614ec028499b968a2d4c53f92411675260629d82a5049e3204a224977a4560e1a2f7c34125c50c4618885ef1d2d092623982489233484c82892d291a70d1c1c042498e92234c33386ea81e7123424580f30491234e4bb8519054a0d5c4cc8467123226041278275033e00942ac8dab11a6266c68f80fb1b2d260628c8357033e26044b08dab0ab2366a342cead247a3dd2172d13b20461a14a4682e49337378468f8df692ef199c4bb4999a7160b1a4bbc387049e1bac1528c8112ed0dfe81e8bd080a301441bf49979d463e341308dc080a31bac1a0805124da26469e88f9c931f263c4c84993965a2f624c8c3271bae094c787498f864e098412a8dae901b0264406496194fe2d4c24e8b5081df03bc4b0497f80ca1242290c6010a4125d64ba923d12fd14862158520931b0db4289498b9dca13847744985864a0c9c7384983802233324bbd3d112ed26065fd8bd117fa164c549497f9d963eac18b8fd28aff15fca7f497d9536307424d8bf492f72b4c5a58077152507d63ba81f492f34144936440b88a6102a0fac77b0f0207d24bbcee9247a3fc24bac30f064e48f47d947858f0a0c4c75b47859f6e0c3c774436d8ef61e043c281f486b325d41b68359178125d65d9835f17bd25ce7a98f451d3201646f949719bea3d7407d8dba8fb3004c7294783825610d2220c2791581088e220827905ea088a2e2c6cd001610c400c81a08447088c22087d8844711cc2208ddf0445110613882f508821a743c18223222e15dc345865d077e259c2e2478388e611022e2cf451e963d546f985c50f991de6104917c888309c411180290ef214dc93187790a3215742ad8440883b245c35443c195f20f045b540bb8f060db405d4283850610724b7cddb01f6390a111c27105ea088a3eccec70d1625bc3ec44cd803a005426689168447088ca03496f9e8a3bc4a6e8f508fb338346c48e09006a37ac2ef8e0d0fb238224b6c96f12da2b2a4b7c37306d62f8a4b6c36d15d50a0e82e82828c4f3afc7488ec31d12189c760422384e225b428c8661044525b628c82710ef11f9655188870fca2b0a3bcc77912d70bd47a747798ef21a9c259877905ce517a3bcc2f50ef11dc63b88f448ef325043d284b320921bec2a787791e9e3bf428e477992820a549d4920e8e571cac2d9894b0ef125a67f08fd109c23f6a4a0c2f528c918a65498bfb09322fa2243c6232621019e0338486852b0a5431482e716650a5630c801d0c524ddc14a8db88c5318a4111855b0aba0fa249ec01d0c310d4e81183528c5324f42398628927b0bd43eb411388ce044a49cc94112711c0e7de8703127a3d9a4b3d0cb1e9524fe1dd85b286a7498c216893f0be60d4a1a7c6ff069d258e6e38d97056e361a4afcadb0c8a2b7a4aec6450f2252224adc3271f7117d603491788447088c59985f504462e04558836f26e62dba2fac76304470bd47a7822328bd09168288b3f0a1e14442fa91a882d732f41229197048e05aca5a49598ce646aa4abc30d1d2d254e074932292834b74767831d1dd124f61908e9a92733b147dd83271f9924c609783048e073ef47a1462985ea18a234fd4630d3d18d6300848a87a71c0c5ee83d31615152e23a854b0c691a062d4868090c72f6c2ff8bd88e070f1c9ee438f871e1c0a047c08f10c524be71494769173125c45c490586860e640fb408f8042023c0fb487b9dbe3b6426e8ed68aeb139c26e8fce89f721ec2ba425f90823b42001c00307ea097c5608cec84bf4a4c001c00326b6017c048804309f6097a468c8d11ea124063cf8c14870b0e640cf425f9202024400e80030c320bd40678043266624141c2825f1c712416001935b00be010c99991410e0a14da12fc25f2335240604880030086497c999810b02124d6c031805f29060bd448085890eea251c28e9141070a3d3a480c0030122007430c82f500864ccc1c3825f28be3d3a405c80b1dfd06f63468e4a837306f40dc81f691df0fd4097922e91cb1e0447243298652387a3b8cd1f1d3104be097877091a31a347a948c58b7a472a0cec2cb125e0b42047c355033a4d42001c003008a023c0a940979c7e24f47be40038006118400180912152231400188570c32024407c808f11a21bac39a92a91db612d46408e011c8e3a9c7cd86a3064a025c9a88f61072e3c72468c003012212d464084b8826750043628133025e234418047b786563a9a2f7c32509dd151e80e8397053913be18a8f34898f3a6c68f8f5680070bd400183871e95000e4a0893900050b5e33382cb05a20f6496c400385ea000a002c31f06163a5a001c0910dfa4eac61880030f6e083ca0680f9000a0e1c49888571e8a131c2a388bb083221343e582d711de) (ReplayFast.packedGroup 6 0x20120e2c24f2191066625a81c51c360394a068d7b252e0664001826f04da0214043824f003a357c01584d9003a357c7d78d0f1c3603949d5940d0ab6242c2e5851f29460d3415285e906b2145c2678137077e526c55f8d4d247a189a1acce1b01ca0d342ad93ab1862451c2a784d30a6e14fc1ac890289b3071400e81991a1e4a5c4cc8e1b01ca503400e855b0a3e242a0e2c0c500061364378808901a2156c0e244d9833211cc068855b09b2071480d44d98006040c0428213015e11bc01380d10ab609bc13688ef003a2d942ae854f077e23fc0a88da8877f173426c41998426000c136821f0f1206640818021010a0efc1fb94370ea61e043bb83b70c5714dc9f943bf8332034400e8d0f19fd0666001821f0f1209b4043826f10f61bf410990b9281a008410f85cb248e3ae431787c5069a4be40cc85e908d60efa0ccc62f00423ae4923821f0c5606621dfc5a3077e26da481c947116714747a7487ba81a20b694b89088f13021c49386f10146386a3c2c09105290b3e167878526da3e5ca2242cf902a5114a3882cf1f3a3a9c19389c3005a3d823c2d46728891dfe183834500111cee01c82288db700cc83b4637a5a625fc12645bf97062a1424e8b80832b2a0c5408a87032a29aa1edcf3d1b6e098474b437fa87a2c821a3c3470b7d069e0d386370229069e23381a7003a343c7d784ab096a12541bf813b049e0d5c07c86db0f0a1dfc6b190630f12068c68183db26464afc29d8c8121c6407444085570ac243dc288882d171a2acc5c4873b039520b643d91eb1a851e261bf81a70efe007468786db0f0a21bc14f901d096a12543c4477f8092033c3bf478581d22f940a846db803a343c06891df05961e140a886db1a051e16a7d81508e934d845f541a78f0a1d240d3478588e6069e31b8115096a12541ab82750a76320493481a71f521e144ed41a78c6e045425a837f003a477c0a8898325d2158468183d729f61e9c0d3477f820a043419b4637819e05441bf44fd8c6e0a7a0d3c2750596069c27e8307068e1dfa1bfc37f0b3b11cc3a4437f86fe167408a882d053a12d424a91df0f131d8c1ab82988b3b268c1bf859d0a7632040c9459d8196477c1358213096a04648499203070216742ad80cf0af211bc07c90bd13610dfe1bf89a3003a10443c48115096a32043c48115096a12541bf83ad06ae118429d9269156a261a3c4c7891166156c64048b38f12032c48189ca8f13033c1f4837f803a4f8c49d84ab13460344092826b06ae343c1c08789139e0f641bf851912f242343ab437f81a204949f184ab003a343c3c489cf07b23ebc165837f0546008449288b286ff0344092906327c6125400e82cb075a50dc3c093ed06aa15bc29d837e939f0f8c041875711651e2668194fb01ca1e224d8c98b1b22388c1328e32931726c476546f78b2e166c37b43c997ae0f2458e45d38ba601424adcb8120822dba342c6dd0d090e861a183a103ed22ce6ee88b2919f233c5bb47ad880a01543d6437f8a7e0dfa3c4c789230520464e7881090f7256c4c5887a934f48f44d349db97022dbc3b1903c92b7256c43d41a781ca069a38ad10b0e292106312884093b30d049768c7a86ff0dfc5fd49d79c763d7c2718f5693ab3e1c82b459d8112406c493859d05ee4a92480c3e9203520be2db868d105e335247fcb9116e22e2c2578afa85172dec5af8b6f170a2be41458b86910323fc85646ed8b2e1bb21d0c0a90742220449845bf9ad60c1a2dccd490b723fd42df8ff28b7316dc2dc8ff6908316fc98b47a18f4224021e7c3c117322be21e0c3c3079d0cd619a83c1170d097e4208e2d04bd1c8658e8c15181a2f5c5e387212115171e2e3907a93a7103475585b71d5127461a090e0939f273c08f8862939f305c2ff8c148fe3030c831408f87ea023a356c7f10d591e0e3f889cf04062a3a19dc33b0f05273e3f886ad1595273678f8ea8817b2c9405e49cba70a3a9a4e4c30f1c6d271e11b9226938b363c4e38dc890e3376c70383191be11ab6105887087e70fcc35649c39f3a3cec18b8ea6930f2dc481e8b8c8e1b1c34550493b88c60142479c66100a1229e7518f5d064a390a0ccc02103320a8a0c8c191114d07ae1b6851283bb07ac0ee48499f8e2712175c80f05d50a1e1438b6c8f13033449d463386ce1e2216fc1e905bd0b8e31982e28eb708843ad466f802a00744c3463b80c62122013c02711e5046e08d829e884f101421340c187ea030223fc7810c750a16110847e83bb077414242438486498a336c66d0cde16524dbc361159e3aba43bc24d10ed256e2738dac805f16e4273802e9013270c78042e385c64c8a189c3131d2d1a0e11b926286db1dd41b6431d8d063aec18e83211d991a0e75d895b1d85064e3418cd326ae38aa056c19301591a0e4db8e628867202424686830865271e1958d9681df1b3c09b80ee81e7411c8cb80f281df03bc3008808938b122c246806527a5270e718832b1d0d2706236805092f325e41c049bfa046411c48c49bd862e3cf2277ce3b09de3a6a4ddc04524c126e60dd81b5074926de7f0832b1d9d26d6009925893671dd496a49b19cc20cac7e949af9ee2347c75440518cce1bac0288003049e199c15289a087e70fcc17f49ad90de40cc2fc4875805603bc43a47b78f6e391a4d5c275070d01e6019807885cb))) (q (q (ReplayFast.packedGroup 6 0x7440bb423b90ce01444a8823f24c508c60b7801d1d1a01bc3a4943f24da08148bb87db1072066e3d082050801007e437875a802f00749278003003e237474680e9101e0fdc043824f027e13cc2bf8683052e1bc44888017021203441db8131033607dc3c086c1126e0d8c28c943f1ea23d1c8af827d05424de4390861d25de20bc7a94017a49e203c00182970de21b34279857f0d06007c07482d3049e04fc0b78f511e8e37cc1188ef104763a6426a8f53002e20c44a8866307d226da14bc00309e615fc927801f049e04fc07c80c502de3d446f98e99224a3c4414782971e560f7c7a1457f803a493c3a48003003e203c169824f04d250dc57787810afe0a3c14b83df1e563bcc1188f588aff000c043853b128d15365eb849d17b10ea616883a90595038e07182788a1f489c2fb924e891b0adc68f446588e211920d6c26100aa00cc36d822920f6209c0d682030ff21e5c6a394ba891716f434681290f6110e6127800287eb0c247a043b981f641ea1c5c05510a24a8a145c4730516054403383678aba14ea145c65d0cc2019c28c84390aba0a2c34a838b0d361574330886107720fb427d428b87ea0d9c14544398a76019a142d057050a498a1ffc53b02a2157c37542e9a27a0ba42bf824c8303060442141dd83d20772108c24f00061fba0d9d41700c210da02fc9b5282e14ec810805f00ba08440d943f3a7de1734361891687cf00744af8ab0842b03a410a42e389160b8c24641a7834e0e1a19ac1a704f50b1612a84d4855300e415b92bd19b107d612a854c83c71dd41a283f2831f389c9ca9216814f484c927863680cf029c0f1869d0d361a540c7858903be019c1c583b907da10e428e89c280cf063c34e869b0b12077c053860d03c61a542e5801d002a194c22d872b00cd063e22d80a703c61a7434d86950b96007400a838b0ca60ffc0c781f50b6a143a0c7c6950d36078c053838b07da0ee493689c2814f198400e809108e648740c585ed003a1a74a7381e3058a1dec34d8695014e420c0c792d50a39063e43e82a8814f062c2f6801d0ca61a7432e86950e66029c2ab833507ce0ab40c742c58d36243a154d47114fd078e34e869b03c616246838661257233843b185e9194618cc39182a919e20b1432e8cda8bd3341c3b184710c6516d62f58067123a1caa2bfc60d04f515ae09085ed005115062e686108a4b18648878222835b16f413081ad18ad119623286a68a3f09a4001451799b21ec43fd858f0c05133e8468c5f0cf90ca643f86430651132e00188de88fb033c14f42fd95a60bf423e44ad82424322240c77523d911ae4c2898a889b3204a03443784e6000a1f8c039258a1cea090c24f00060b9a06fc121006217743d5886d0cda165468c84cb086e037c24043bf8b36165c642439184f60a521b9c7a30b9a1d0c32886950fce24fa1acc4ad0c9d063e4b88a8482fb12b485b4123840a149437a8379197d026e001829480e30de43cb86f50a4a19cc06c820307e205842b59501248220e441e88350fb621e40ed87f702fa49fc04d854102460e440388075031d0d3e1bc857e85d71e7424b914f100d0ace60a937317b10a1e2398269010a021c1ab8381056605444c1875b2716007c9d1855d0ac2491c7378757055a0a1c4ad42b3803a195c22d847308da093c15982130aba386ca06855b21722184072948b248e356c15687e48567320429d8ab512690a7e0018114842b000c08c41d9912a22f48ae419986d62ba20bfc36123f23aba0b7c01d287e00744aa414f8af20fa4277413f80060214043801d1f5e357c0b7929702fe0084062813f10ea11244958474827f05fc072816f018a045c1078003010e008404a9297033209b4137824f01f235ec640853b029e085415281d91fd23b8470a8f0d1ff639ec20185c91a3e47ac02d813f0f8d085629d8c810dfa007410a82b3082249a210ac53b1902093c0ec8f8a82ff4a5c0cc853b042a05fc00e8003010a3ebc136826f049e0d3c1ac9269053e03a43a982ea853f49a400e8d0f01f20a7c1df43599a0e007468794a327c2147c2f4846a869f085400e8d5f0006021c042802b04da09bc08181090b6908560cc8c8082ff06646408003010e00746af808500560664136826f02fe207455f940683b30074746934f287e0de410a417f82de034437e801d1a1e06640bf81d905460b2ca5193e10cce430c2f487a7060d07660b7801d1a1e000c136922701d24a5c226918d08e905fe001808702de022c068801d1abe02140158d0f04da05fc26781d905960a8c07494370ea653f20eccd5f1a1e172ca51894b29ad05fe068816f003a343c0cc800304de093c2fd806f01f214e40ec834f05460b2c9f0866729a24a5c0bf8fe91dc238548ec8f2e82ff0a9400e8e8d269e1e640bf83730cbd0d3e068816f000609b413790b91e9e192c55f416f8006042c23383590596477c2558d7b021e041c00e8d5f1f5e343c0cc826d010a021c137851724da14e44758627004202a40b7834f038621ba1a7c925069e173431f46278a7249b400e8d5f005616d647793fa8a2f000c136826f24c6066426cc53b09a732049fd4359833214ec0cc846702160d64640926886b30664001826f06b10efe8688fcb1d8a3f047058f290b8248021acc763069b43447a742eb849e0b4c17585b51ede3bec7538f791176) (ReplayFast.packedGroup 6 0x2d642ef8d53239e11ec44e88a31142208c2ca886911561aec35b84a50c8e1e4c44d409d8b8616f47cf407d854a012c4a985a1020603a408280e503c207a40aa811d00fa014c77f8215043609ec7d494de80fb04140258155023a3e3c01980e501d2040c07382a502b203e403e809d0f75047607482a501ca0a6c0818105056a08d47ae83971e720c5408e8e42846b0ad401982a512a6168407480e503c207a407c868d0dc20ef411a94df1eb23bcc10a87cf04f508d607280e901ce0a940ac801d043609d45a9421b8422254c2d080e901ca13f407581e1003a085416f827b04360cd20aac0e501d20a94025829b1f3e0ad47b1839702a9086e1a3875118d9056612792671b350556291811d837e054204ec7ab00660a9402589530b4203a44b280eb01f2098403e87bf0f8622ac452809d1f0a32649eb8f7a813b098401982a512a616a42cc861d01d2039c08180e501f21a34370858b0c8e084415287350dbe1ba419a92671e01012e08180e9020a03e4057838d28ea02740ac94530096465c3728055023a00cc13085bd077a01f4347868d0f7647a43d58c991f0a300c22c85e6823b040ca3a809d01d2012c8cb86e500aa1014082821d071a0564a29801d01f23aac747868d0b6e086c12b8ea108b2032c2f38927006a230c5d5811d02aa210a025c10328ea04141c6815928a6027480d801d01f2366c40582190bbe014c11a8eab1d1e4f6c34685b71a5e18942f389890cde1b8444e804b0b2a249c0188e1f283a04b474b86bd1d4908d602985df01f200cc2de807d0f761f0c81c88a51896181c199835f07610566108809d020651d4082838d01d603a40f081e901f217d44058053046a056437284590ae200cc129807d0f761eac6b78f1905563e1211ac211020651d404e80e903c207a42fa880b00a6086407380eb003a03e42f38403006a032c28482651d563a3c87190b10c261b9442189270bca40e408e87a905024cd411a45098052438ca2d8508813b093c0819475020a0e3480d82a501d207a407c80cb019e144ca298275043a249c08e85450dca015428485e708b215fc10b80330b7a1eb4818868d1e4202747c2454584f6151413a4513820651d407380eb01f2144c23785e68aff0e3480d82a501d603a40f081e91d563a3c750857f0b9e16740ac85708b3b084407480e503c207a410e826b0eaa249c47288ed096d15fe80d82a501f2514c13a827b0d1a095c37285458f9e0dea289c24f0a12015487186e48a134f6c6b985c91d5503060608a770e19084628482110a26344a108d2b30421144e651931525cd14460d181508a1f23cc16842118422142663b8509256e344c1958ca28a1333a418a8ca2842308449588633194648f467b43fd8f3e0ff2278ce0501f63e3a268c6c50ba913361b685f8897b014c38394b921d20fda213c5c110190fde12d854487db3e4407d8e0687bf1fcc88043b788f2188c213438fa5960d521b1c38f1b1e4a5c1b1438f871e173c1b1438f871e0d8e72483631c3d0e3e127910f213500062ee8c7f118a2274000907286df19142c54363849e09840018d8e86b31b14a7b4215842a449a18ec7a506b1078e3c081e286231e0c2bb86ac85c3196c2e9408b803a022a163c13f0de50b0e2d185c48543242c1c7429fa99626b20f8c1f10e010a461b7888281df08840774287875a0c42124c67b099907e600e81f905a108c61a98b2483f3022c16341eb8aa60f8a0cdc6ab05161aa20bfd0710fb904de02690328227153c5a740c183f607f40ff8a6c814f2a4c5fc8b7b1802522458b408b8c5e029c109808b0182254c08940c181160494053408b8182000c04382c10116199420f805102fd0306053862f12a64ab2053c1f90116029c64093f8814f029c2ce800308ce0a1a053c24908ce000c0428087027e199416182c103f2022c317821f2756029c37f940b0f0e4234828846d00a204dc713831d24264b649ff80c0814f0b0c9d5813f0cca0b040fc808b0c5e066c28f80030192018418e80c101d6029c9e992d329a1029e10f850f05220b8449480a709a207aa0fcc23125ca07e2126c8111ea108ee28480f0846307e41b3808b08ce11cc22d8115208e08ec7518151122507e60fc8467187a045414f828703f20d9c045815110c20d820fcc08b06ce0b04236805102a20d820bdd10504f5022e04585d10eb24d9c0bd813f033711b409b408ba62608ac63885d10eb24d9c045914b05c21e9c1f6408b8d7e1b142d1817b000617443ac9367010a021c126940b08ce022a0bdc5d104921d649b3413780a210da013c81b05b1005e1188003010a125400e8087119607e409b80bd047603045bc8017052e02bc06281090056040c013816f0a32033c46e83571d1a01bca1f819b10721f6c0bd429791ce11d211dc1370006030424a8286817b107c2cf8047046212540fc82312532107c2cb8d5b0a76320428880bd0c1618fa0fcc8e12755030609b80c1070105de811827282df144c28885f30861005e24a823101d2204c00b41378a7632040b78f4e8183000c042801d01a212549d582310e0a502c11080c10862165c2d1853b083e08ec28940c1803a034424a93ab04621c14001940b0442021c0428e8d00de2c9462f8519097a04dc3678927022e0304a1f81f911ba08ec209936905a20eb4a39814509e221cc3f587df0356)) (q (ReplayFast.packedGroup 6 0x183ca53828b049e25cc30794a700d20a2c07790d1014a2afa077c2cb203a4e241a640a5851601a416882a5257e183ca53824f00da1474a22406da0a215bc82b4069859a012430794a704da0a2c306801d002a01a40ef81e100da04b405180a505d211fc592905120ae0d4c077867b0d420cea096c049003a0054015812d02de17e41b6809f8952534a036c0490516007400a801900da251c23486fa80d3012430794a704da18340ee8049003a005403482f7013e028c160816d05d10bde03489110eb600ac0fb9057025a0ae407a816e859b4afc145824f003a14741669445037f0a940df921f1d050b369349444851f010c82a8fb511260a3a0d2c53b0ab61baa047c75d0442158492185970b3217342e883811f520e1c0a88411068a0d0c0428087034a023c10981090a76320414e81f9080d06960438151044203a407581a5124e10246ad829d059a0bdc267938d217a14dc72344119f5226aa1afc75d03f104ce1af81328813008417b82a286930d141a48270880f42f4723436d86da111c0b743dda47a3aaa196c3c30659093617a824c877b387c72582b51c75076e79f8eab062a392a006c00d03b506fe31881bf24d10eee13d88d304e90a3e1479416850f0a1c34c8e9c850f010401e8e3c843b13bc14389c91c3d07560cf83410ef9073e8468daa814f25ec05341a5820609d20cbc115022e03ac00b413d819e4e8c00b811480e7136c7af400d801a1ce201bc03304a608a2006c46900e600dc2a794c1001a00dc39c856d0ad2129c2ae8b26801b00dc39c872d0ed615b42b481d5039e1d94006875d094e1224611400d8e7200dc2c0813d001a316c0cb8c8b087e213c233884328ae32520cbc00d18b606942748d3c806f15a42b38c0d298600dc2b38bfb0aaa1dac0ea81cf0eca159c2448c18827b0eeca678739094e12d4259821c80e7114439c400d801a15b42b48073094e153c5f64073a986159c03983bd087a321a039c461001b0ef462d800d0e6100de2b48567163a153c58d400d832e00dc396856d08aa11b433586f9080e026421f88590f96200494c870b0e32085c15b8cd9258e413409e807300190ef667c92b30e590eee2ab8150876716ec20d43b19b9a48f46cc41cba7a20ec45fb41618f724ee42414135841251e208cc67b0335037e0258118817f14ec723407b8c8a1a42018c20702c21bd43cb929f23ea448c446888900aa231c42d81610dea081c8fa807b0f2e04d405f81cb22461acc2fe803101be43aa1d8cbd1152640545ff43a584e20a521d0c4c904e50d961b292a70e49084610892f085d30844174405f8422017a0d3c211034d0e5610889b886e708441b9438d84221dfa1afc21107410d6e10889048677084419d42c384220b0a1a5c211126104be108812e837308440dc43478422217219ec21106950cde108874a866b084447e430784221042034c21100d10bce108863a8017084400540098422002207bc21101ed0b8e108843a85bf084421a42c18422102215cc21107b90a6e10883ba82630844098428f84220e92141c21107290a06108891484cb084419b41278422049a12bc211060d07de10881f684ab062429741ad9c3e38fc7248d8f013a06b211ac3b3119d08ce4318b44843b4e5c25d421b81d2203c90a823711de0a3ca1b86f111f507f600982f7096d04761088942816b08441dd835b04f1029e0538dc7043a086a053c0a7003a2a4c0fe8dc10cc2194c5bd847308da116c6c38dbd1b7e02d420b8b17108615744278bfb0c5212642a18886814f029c22d8dbe814f07f46e08bfd08e60454549849d17f6153c08e8d870c7a11b46de84170ab615744218c01109e1e4472e80a71b6201441608dbb1b2e0c6c6dc421d83fa08cc11a421b83fa04546e0821b043a08d637593d11b91086e0fe8ad30c7a157458b821b1b0e045454980b516f60b440a1938b1b1d086e2ae8b170a9e2fe42ad8c01015e12bc5e841fd846a086c23381a31b8e07f4230846908a2158c6de8d871b7e14f420b80990c46374a0fec21b046a300424a84b5094e2a4c5f481fd214a1f4c41d8c4917a108d62ad8bfb046a11a46c3423588ce371c10d8735092a118422885551b7a36fc5fc803b0c460624474828315a60ae43ce8eb4846737041198b170abe033c10e42339b82156c0578bfb043a03445bd855517f206242978bd0843b2fec5498629093a2ff432e87a30c9d086e2338b170aba371c58b849517f6118423484510ac236f48428d871b7e300420a809910862264427820b19ca444c8de42158ba2087436294350b661d0c3a6835a82c7493c4b282e282b3122c8e48cd880b709542f2805b008208642e0840318061d1c6a7923d1086190415587ab2072165444f8429246a08cc8e7835f05e6058c40f833c82ab0aac98f411d89362ff2065c05111b501f67e88fdf00b23b3a025c01d054a012c4a98d0f054a012c4a985a101d2040c08280e503c207a4057807d1d463aac754868d0b6e0474a6f80cb042a313416f40cb8206365c75480e701ca03e474386e1019600c43ad8e1e823b039407480e7054a056413e80eb003a0eb410d82bb04ea205c59e935d16b101f604e821701ca03a408180e7054a012c0ac89530c3a259414d827d020a1ce4075801d01f201f461d8dc71b8a37046df82b50d1a101c6dd8397043636dc13a8da7167a) (ReplayFast.packedGroup 6 0x3fc1da81c306ca00b477c43658256314442688010b9200dc152902110de0d921cad2b31f210e1695f8f6a86e748847bf8f8f0c464a5429e8c031086213c22180991eda37f21adc35b06db3a8c45390c512250d6e75183ff1f224e2c1938f5c86b31c5c1a6cf9102a215849e8434b8da63dac7c594af07661c1c5cb43498eba02321a2c5eb04910d0e205849086772a6c53c8a9515162a6436f8740863b172c124431982a238e4189c19b11e90bde0a886b91c710ba69fe84ff161d0b7e3ac875f269a0d82167c57911ed0b361848f3e859315844ca42c79d560c5c79f42c38de2040c09740bd817a528a0f8c1f122f10a7e14f877c858305c41d842a18bda092214fc5ed03b907de74c8f4f1e8a07cc7a641bb82a2158437541b5836a06ec0fb429b808225da01ec03f007a367214bc5a10b32092210dd363043508f6861829a82ff0a6c12440bda92a1862011d1c500c6011c0108023052e0a7c05e8463047902f614b8003238a3784072920b04d2018c3a98e0502fe46e4152829d08c245c46fe80bd10de112c6ed930d062a37c214bc461004600848e28063008e0a5c22b823d811608f214bd1c500060394905809501f2093c94b82a1052e07947548ea3017a11dc2248ea12702333a150d1c501ca000c8b8920b04d2018c3a982a5203a1c9414e80bd089621bc986837703b60adc74b831925323ab20bfc095052e000c12791c5252e1cf47018de1053e11846fd80e522e237f44378ccf02fe376a14fc0e52416113c22480bd1bf907960f28cd8852f471407c8003049e4a5c7558e05013a0fba145c35b06950a1612b839b05bd05f63d2817c85070c841fa416582ca1fc2136c5cb04f5092630b800b0c2107be92781ee83e307c4005896a83e307c43d28c8083e3019c0059075096625020efc5c3056e0fc20acc26102b107762a0800b22a504f624a813c8397070c43041bf864e0c4a0d0c46f0105066e0a393c2832b498c11f828482e73e8c3848f9e82df1d143a7825682db002c35341678116457a096c12b259903de005827481c744ac2e687a306e61072070cb57078e2d12050c00b04f501a693688b124ee169202fc05d09250066005801d01c5002e00c805f0142038414587a5063a002c00884b302e6242a005c0690032002c14584b30aba1bec14f851c80d30284005801900d20a2c00e926901c20b3c4dd827081c34afc00c40a1a562006605080e119021474077800b0f4a16240ef855b0c1e0a2c00e8015063a05cc0cd898d03e224cc0b380190541038623480e081df12cc64040e18516002c306860f0142007400a86fb1902147418e87a526f6066c1f989170d9e067a050c0a100160a2c7cd868b049e3a9c2378e010f62188c22a8f808143002c723828b1f363dbc75380e1014249a2070c5c900161a2c12787dd1a3e1ff455a88ab1a421baa050c00b1d4e391c14582a528f618c4351800b003a0a3c7538f6f0ade0e5c2f18f9309ee0d2482884e3063e0a0c0e5406b87c6020c1f4405f80d60284936800b00d209c4145801d00be4afc16740a180d6002c307826f24da3a9c7a7832106120c6c7ce8f3b06b23d82035c00b00d2183c145824f003a00543458c811f363a9c2e1805f00d64c443248dc3115e09bc4008f4f10560c847b792b31f3901ae30e86230c4a3e0478e80ab00d609c494d82ce80d701142b984cd00c6253202fc1bf24d101567d182ab1e45010e01994588017010c307828b0c1a093c00e80150a761e9418e85810b0a41d40cd86fb03a6245c2a7855d0ab61bac02a805f21c610b4281800b05860384368948507320b2202fc24f0516010c29d831d0b021e9483a855b0dd6015422e8d150a7616043d28043049e0a2c18e90750336153c2ad86eb00aa157400e805f13420284152939d0fb24ac480d83850341017e2c087a5049e0c742c290750ab601542ae801d13520a9407087d901ee14dc81085071b55015614b890905962dec5c28685170d010e02f80ef257e010c307828b049e1a2c237846108aa40dc00790e300d604b44b7816d0e4a0a7407d8dfb1bc237e423c82170b86015418f8be917e6259c13590c51bd20fb42f286d5076d05b60b680fb1efe121c751416d9bf6121c6f0412d9b7e188c6c387b11b2d01ae0218d830516093c345806b12c605b4311812d1b3e1ec46c5416d808636fa096c6c91b0a19d46d1406b8086360c127868b00d63a7c6fc8f77056e170c3b7406b80aa01ac7508dfb056e1522035c62300d637f43d88ea281df4afc021860f0516093c345846f025a392c0b680ef206e14ec29b8d8300221e9425985030336371c7c78f7b049201ac7c2416d88c213c46e3412d851614ec2ad86eb1f4503be145801d1f2a1394549405f85160c7429d4043803a05bc307828b20aa09bc136812d00860b1c0b682a5049e4a5c02f8abf01dd017e00e805e82df0a2c096816d059614ec145831d105905b6136826f02da498c29b416d834a09bc0b6816f25620d820b7c26f02da06941b0826f02da0a2c14e8b65049e4afc864414d808a48c41ca814c82db0eb428c85fb02de00740b6416f803a0a3c145826f157e1b620b6c19516be2e143bc8b6e825b12cc29d40ef9c723a6419587711eaa06944a740a58db21dc2036c7d9204101a630794a7051601a407780a524d21b6414e851d00da2afa052d2bf00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3ab202dc1070006021c14c805b012a0b8c6d54095843e000c083810f02620cf405486f080b7041c001808705320b8c55a402b821600ac6fb82990006021c0858107021e0d2c7038265036e139c2708e01067a37fa015c21f0532000c04280870216041c087805b012a00ac093812f10e1016e09f810f020e042c0018087010a0a64255808b049e016c21885d905e2204c17987271a1216c493488bb0281016e14c8003049e042c09f82f10e4e34242d88de11bf23814190805b24de147c6f442f181f2378468f81e485330a6437541e59ee63a740f28df685334aa4085856106be042c24a84b50a7632049348c8121a20a62023c3e3008d0b86028827a85bf3d3c71c84df09d63f22156c77d283a01fa0e6c79d0ce61a4c0e6938684cf099c263428f800e02e20ffc20903fe29f20f6c67103d900f601e8e248507364c18a8dca8303080c0c041ed8f2e1a4a01cc0390d95078e17a836c8397014416f419b82a2217c71c418181b20bc2028c0510aba15840c092a9076506061b3805080bf18bc4b2932329a50146028866100a21974233805e819707b457c405f870e0144005801d0d16093c1ab863d08da032c23983e90af23d5c7b18df500760ceca6d805e819711cc028838708da002c2bb868b005a093c2bc83e91eae3d8c6fa803b0b76536c3e6805f9de609a44b8405188da0142023c251008d014602880cb0eb20146233802d08b601440cd8a9700be2704233904703c606040e5819f03aa1f3c42441e38c5e4c340f1418180a2066c4e085bf00be0e1c0c086630b9609d414793d107c9060602f89c10302078e0e5819e8303017c4e0838703020c1c13a418180a2066c02f89c1136a078c3af93a10505017e236819b00a2004c0cd80511382119c1c3802d0b7e06041349227065248c4958905500be0ab20c0c0510336119c4e0802d0b7e0e1c127818104d60ca47e182e11eae36ec7798501229a04ac955897083030144233819b138200b42df847705c23d9c7ab8f631b7630b442181810f563bcc68c8f59037e412c3e742e1878215841e84221973e047c5d4405188ce11cc1c3822105c2014408a8087206d08860168c310116066c08a801722e604f41c38087010a088433185d107d215e4194875b0a0108860cd8387022a09a4618808b002e45cc9d583d507021e041aa82210de20bec30043d58336045444280168337066c2ad84b50aba11b4239845b00a2522c0458387281a04541348d5b0af221842d6419b88da156c028854f0aba4e5c1f48579033638ea185c5a3047e0c2a1dbce1f04c239221dac467005903ce24a83b512c22a5c490845b01e50ed624a84ca868b173c1a2407189ae01c21d9cc811321090e8cb8b3f2426090c82843b1805a14c446043a1831208021b9c37318910de660c852d06f24dca1cdc5990b5218b431a43998aea25a2039cf6100e63d5a0a6c9b50299017e4b293d500bd0e5623b9304871712d43b141b5836a417a0e8c5eb063906a637381a9064207421b9d20d21690cf619e85070a650d2e6ed8e0709da37da03ec07d1c1d0a2e14583028647002c1c341bf837e3b22153c49506e5065e24a819682ab170c0aa4235854e08d2185c5a70615010e1a580028083010402141fd804207f20c7d1ad031d0c36202838a85630ac4397430b8b2e14820e8c30d064638820d4ce4d1e820c2c3734179911a222c3ed909502f207440d4401fa0be004400f420198920f348f784be80f70f54100864500f61da489940df81be045207bc22b01ed0cde48d83e0850b347c4a48f4e85070cdc3d38284802712ec00940a19d5a3e8c7ba8e070a360162009ca9700590046024801127160b42008c399072a0114141827100920284009801101060bfc492823707350e56022828304f60e541384283808a0a0c17380490142004c1d0921d12490e86022828305ce00a41cac5ed03ba01fa141c049009a028417a897283e307c411140a1808a013414180a1072903862b0945f01c220fa050c2830b96011405094968507013402282a5095a09ec17a407f80fe0a0c4ab8eac873716a40c64399809a23ca1cac5cb0a490b8e0a8820f05c50e162bc83e9008d0dcea6880168337217c0cd873f217a2fe458b895d18010db693685391e9d07b65c38b8103da2dba093c12725621bc408841e78f2a079c742435b862a363a1acc1d510110d2e110834a869b0e84048434b8212031416143498b86145a09bc017152d018e2f088a8808f011c94b936908c211bc8b186a7053a0b445c1405f80c6017a07fc4bb0892124a016c36d069a4acc751802d06b20d2407f8f4b06420c247c893751e7103fe751802d1f1a0d641ad8f6b026e314442287af1a3e0a941a4834b1df23e2c9b68dc125523e4407f83b50fda04ac63d875f0d161a021a5cf6b008216f41ad85df1aa60d2c34586571f210d661278003132d0d267b581371d46347c8f3938b1eb904de751835b1f1604dc7b594af09b63e241b9835b026e52bc7c58f6b09b6330c7c4413786b63e2c09b8f8909ba0e5209bc137253a370209bc02d1f1a3a8c1ad8f8b04c24acc7c884dd1f1211547bf846d1d4600b47c685bd1eda04dc6fe872503460fc2016c35b1f160d647c4802d09b60e12016cea3005a3d2c190830906363e4479c83491eb900b601683658b9a1bb4124402d902a4afc7b58dc11d46) (ReplayFast.packedGroup 6 0x2de0288067297e235c00e85d104da48c41b040ad816a408c96980f50952116ca69409b80ce02dc8ce80ad00a2026a056c0b7016a484c056845b137d02de05b8ee3016902de00180510cc20a5205ac05100ce09ca056c5f7204619ec2868347095202b43d2818b0d860eca056c119204502a67a38f510fc63d12044c05b00120e5c1c083551bba0e3c3ba862b054d02060ad815d0f6901ee02d8009003a04dc9f1406987be38ea02dc0090059013e068802a806b014405e4031835606bc0c2906c80570454004c02b00d21e0401a8775009e0cd40d384b500b60db401880690eea013c233802b0f0200d419a81a70012016c2fd84b5092a007455f896d159a086c3c580890151016e01580690f0200d43ba804f066a069c25a870509b1013e034802b0776002601a80090dd601ea004c05b00d21e043bd87750062119c23084b5005603349f5906327ca07e407280e707ae070c027819100120e3438281e280f7119c018838700f60224041807e80b700c406880350062119c01580ad00b501ee01a825107c600ac0d382f51e85016e03484b5005601ec04081a700b60bd405a850502d616aa05ac05b096a01ec01581a703c5016e233807b0056069c040803127ca358c03486c70ef61dd423084b504f202d42eb85b3016e1c1402d40b7806a00c425a849521020ae4262820f0755020623380690bf600c425a8495003a020455f896d0f162b3438280a983f20b2c1d6827d03b205d40e6408180f600ac0d3893d049e119c230897280f700d43754069805602246b1906300d2084401894fb006a12d400e807b27624cdc377853b076501ee25a8035003a1e9c960808900d200c42338257285601a404484b50056155c6b19063042200c4a7d8035003a430408e83b280d31144044846708c2054401882a5005603e403d80691c7901ee24a84b5006a0f4c21e91590d7101a66c78ddb1c96109c720403580f600d40b78081005601ec1b283bb070d00d625a853b01020e1c1c08781015208fc01a803100f60d9415284b50056007407c91f70d1201a425840a981020e1c03d8365005609d201ac03101020e1c1c0807b011e00ac01a408981a200c201ac80f263608dc01a8864810300c4922808105ea12d424a80c305ee320408f408180f60d940f2407b80f62afc23380a90902022403d856102a20d5c0188461096a00ac17a82fd006a0d4405b8081211902de29d853e815301ec0188abf06ae0bd401593b5006a0bf41ec856102a2118425a80a90e0a14d455a40a9839e0d42040c8d703fa02a203dc56100f61254040802b034d020627c82f680f712d42b0855517f62f5c58e82d5181900d60b48164806301ec24a8031006a0d5c27c4035806a158403d8031092a020428c80b6810300d42b0807b0062125404080b7879e2b9a040c081095612d4065926c810301ec018846708c200ac24a80f9023e146414a824f1e8a36e40408e39256225ca03dc4b500f602da061c151087a38e205bc96d089901ee2558031006a12d4015853b034e0e04369808f0ec201ea04cc75d1c7501ee56c8c050246305a018c4b517ae2b1400e8bd924e6081c24a929f111e22dc03d833316de12d4015801d01f212ac5ed80bb13ce278c5e781ed0bf608cc018937f044100c610388b905d64a7c444885b1036223441291cf055e0aac89c91a1066200c4304407b892a2ec48818bda806b12d401a807b013202dc5eb84ab17ba083c00e80cf17b219145628357096a081c061851902ea032e1188abe818700ac24a87f5018502de05b836b006902de04c83c3092a45640834099a1a200d203dc03521a215e425a8aa5006a01ec05b84ab0196026411640cb896a066205bc07b024e12d401a84950af212ac1ab8ae70a320724118835c80f712d45eb801d17b202dc24a807a816f00740978b10813319140a04035932a119c230802b01f2032c7a98f451b720b3c7a180350b82068c10780cf07c206dc0888df30712213407482b10f963c4405b896501323d22065c467096a125412d83e901960a04082810d256204ca140c3e908ce0a7212dc467096a00ac24a80cf17ca03a412d87630945096e14e901d26964c8c636899e8267406c10e81330651092606782ce843f014409041e5805609ea0e3c0bb1e9d06dea2b88c31b11067600e8be1033300740cc4127892a049a0a0c4b5092a397c3388bee825f12545858b6f00f701ec5ee412787964562087cc150a520aca085c25b0979041e25a8ad88187256445c8ba0815b53ec0ce40a98112030c0fc40a58b9e0a8204ac5cf04910046008875a80b702ec1b6402b88ce00ac08582cb00b60e2c015810b012a51bc028901c812b041c08780950346000c043826505321c7a04ac05b012a12d41bf409580b623e402d802b00060214043810b020e043c25a87630d5e0a0405684532039016e25a805b0176501a02dc4b50056042c24a835700a20b2c80e81c6805f0144165402b88c2022c001824f021603e4228802b005e3da404c85b103c900be015813f0006022c127805b005e3e7c2468ea8805f022c015805b2152025401d8299027e16e420d88450f5e213440087cb0216000c04284510956093c07c802f1f363aac18b87071a9e1cec190832b1e7e1dcc14e80a5025a0dda017c03b091a3a9c750802f0e0e0dbc68e40958532000c1278fa3091a)) (q (ReplayFast.packedGroup 6 0x1a2c06483cf1ec63a6c2de8df50186336473380e58d161ec2064c1a30ac2265474d899512ca093c6fa80c303be3d6a061c03b1ec902fe9248802815712cc016408f983e0de456f408b84062b12044c0c30112022c005803b016e1a9405d8bd7003a2a2c105849517ba46f4444881b011e0eb44ca83d324b650e413e8b9f239e028e2548bce811f2f6ca31932e811702245ee8bdb003a2a2c0058bc3075e1c740618bd7041602dc24a942d237902260058561016e12cc0778151062602fa043c495016d021618181a880c715841e7404f95b6013c01f8bd906d615740cd404f959a013a01fc357007e013e5fe810f15b500fe5ec8adb009e0d5c0318085163e2ff416a8c0f007e154460e408597fa157c1eb8adb183a2f645e4871d0dc6492a031c55d163e013c5ec835717fa0fa416a8551181d013e56d8bd9009e2c7c0428063183902161ab8bfd0abe043a031c20517fa1b8c1e390fb182a154c2af8c0f03ce3072027c04f078a2f62027cbfd0292068c4cd4047802e013a01fcb1f007e303c0c4820117f900fe2a787351326305487d8bfc805f00eca4983428057002400b9254804700ac00bc03f011e018c028802f0012008ca1d815f0156011c047805b0012242c00b4047807e023c031800900060144011943b04d2503486c9227088a0b5c2b1402388aa00fc0478063000600bc13481f9001203249d5801d0046156ca06855d2296011c81b93370111008e001803f011e018c02893e500461bc40fc8009271609a404293ab1862016c00b813d01d610cc91383390cfe06341d484c30271008e047803f00c600bc02d800901ca0a4c0118e1b03de005a031c003049e023c043803f054a04fc07c808b08da274c0318df31d321ad422a8f4880c7022c236808b027e000c1278087007e016c15280a31d523ab475587090d1a018c66784551d41028e043813f13a610dc01f808f03f20eb4001824f00b60a9407c80a30642381c7d191eb19b2135434687fd1efa0d243d888ab20461c3c310858d281a186c0ce41038c163e52051c087027e274c0458003049e023c01f82a501f2380c35a84551f05023e068803e810f00fc0689299010e022e01f82a50006093c05d90c8810f00fc0288043a18a0b4201fc08b00864a6401f40438086022c9598086807f023c01f8003049e0144051857907d20a744ce4043819e023c021814e811f4d342ad803f0116023c00182690702377429c926d0d45022e045846f0012040c016808b032e156c2ae83848207007401f8051020640745c1820f001200b409f8151217a06f44834103807e000c1348009005a084c00b922703c2022c8fe802302c5028e004802d041e15740cb408b8116021e004803f005a000c042808700a204fc00e80a3186211d4088901d1706040c0f080e501d6065c3ad854b0ab615741bd83a715f208d48124103803a00fc028901d17060024618802d00060214043813f1c3645c400b84490eb60dec81283a31e55028e00180870212040c06782648117022c021819e811704fc01f8051000609a41278009005a0a1c0458111203a241c012882b0146428468f4111807e01440048475005a000c134815f12ca254c9138e1b002d028e3fe88ab0ffe212c34690b102aa3c52045cea91d0e3aac74e868d29b500fe004802d014602ec01f8009003a156c088948b0d02022c6ad8f4f27e614742a789b28223028c05d803f023204fc00480f9022224247a28f511be60e7443541118146156c05d82488117028c2ad80bb049200fc00e80a30ab6522c6ad808b000602ec0428213001242e42a7853708b6275443b403f800603ac05182130012045c05180bb01d611dc1098577023204fc07c848f264a3d147a892b10de216ec71c8131007e2354250841a8147000c12780bb06da0464004802d02363d1474c80170146044491e40a39d32021c1278009021216bc051923c8237002400b93ff023204fc127847701763d141b68f471ea216ec27985dd084a1eac421889d1a5a33546f9845f1ea5028e075813f001210dc08892d305ca0424823868702ce028c31c811b0fad0466037813f00b6007405d811908e2000c0848f531ea23a6421b93250d1a08ac5c18c1b15b62f64a7a82b50726028c0a58bbb0586415c6034119817604fc02d801d08da04644688b82823302ec088d46f01161b62054cb51168a1ca48ac4019803a024400580b701523b8c00c40a9803a024400581b3069a002c12780a8821b00ec3eb41078f361c4447180d917450416a2f896a81e300ec83a40e980761aa2073ca99152a2a6c54983c7041a149c3b340cda44e004a065c00b223d030e00580bd8076377a05bc03b0d4d02d624a80ad807605b204dc03b0016435a02fc03b095205b201dc47308da026c02f868b00a202ec10f803a81531a2c05d803b9be63d1401d80a88137002c001846d00161964028852480cf036406d8ba280bf017c005806680bf000c02f805108da408c111406780be01440bb405f80be019c001800b293a14ea033c06700160b82033c1d100a2019c8cb846d0445019e02f8051047603c4913850b08562cfc1a884a9233a437417c818a80bf198400e80510f0a0144056835300ce12a402f4067a42602d202fc051015a0d4c0338661138e017c04d801d002a0c2c828905711e21b3c05b85b30c5a534c0f491c10609) (ReplayFast.packedGroup 6 0x11cc01d802f002602b40e5805108ce00b40b180150cd217441f289cd28de1c24072402f815a00ec0678b830c7a008c5c08013041600bc348867316b503fe2a68046815b02b433286670dd600ec02880e302f502b6056803b0c32146402880ff092a093207fc03b0c32014401680b505da013c44b80e481e702d41da40e381a21df2057c3b5007603ca056c0ad00a2134a056c665020200ec02880130caa199c3d380ff015a00b4242810500a209cc0ca9212815b03fc01d8655015e0404028849501c604140c780ac820b090c4908104815b0144139823f12321b0c05640ff80a203fa080c05103a203fe45881c6805f1a1c07a802e8023533400840418082392202dc44f1f8e016a07ec2ff0602006c93d40f995be2d5c03b803e81ef4e5c29d4041837a00b201ec29b008200f2077cebd0bdd02061ee8f7280130024040400d80120032017c009005d03ae004834c819b002406640e7801207fa072c0091181005600a839a81c700241d840df80120532036c00900d9004e004801281b7002407f40a78012029a06bc01501c5034600489ba819f00242df40c180120302065c0091401032600481b2818b002418840c3801226d205fc00912f902d600489608167002487f40af802a1bfa056c01512a102ae00493768147002482a40938012214a03dc0090125016e00484ba8097002453a404780122a2a01fc009153500ae0048a7e80470024542401d80122a2200bc0091529005600a8009808e007401f804706ae005c0048023005615740258bdd15be2c8c1fe883d0fd2153c6008c130312416c8f9404b8046153c051805b00f62c2c58d8af92896012a051c05b008e008c1098051002e002406f938880f7016c023802b0af21e441ab807b014607ec0558bd517a22f6c38d81890a2902ae0fd91e51259028e5628ad7289646c203dc05b0056011c1ab864507ce061c5b7405b802e0494011404b8c8a0f2c8d8402b8ab6008e023835700b600740258e8d287e0814a23883d1122008c24b805b003a50fc746920917d1008e00e805b0096008c03d8b788047011c02d804b00560f2400e88dd06ae50fc7468205288e20f43f48bfb004602bc987404b8012005c08a80eb002e00246b2804b0f3a028ca318047158a2c2c55280af06ae15ec35c81788147011c1ab804b01464dcc06887628147011c06880c501d6014400480a3088a09fc2aa89008147011c1ab804b211220f444880a31546482458b40a3815e09544108ad6809702bc5eb879f002e108458e8bd703622b62023c0bb008e002400b81150146439413d4047804611cc01180ab0096011c00b8009275a1f5c0dc82ad0eba0b3a055c1c5014724f40048017022a048455580a302422d44090801d16a602ac57980af008e005c14a8519016602b45a540b38242011c0558ee6815b1e747f6930e8157002423e40a38012005c08a80090426011c00b80af08e6156c067854f01be031a04fc0172389026e00b923080e701cc26340918016013a047c68d009d022601980fb051e0ee2043c9a5138a0cac84d4081956a029a033c00b10ad017e24a8019805a12cc02f8019001600b402d8b4515162f5c0458ac500ee15845ee879309522f3c85287d3111e15f202fc05b00320ba4545800b168a00b4562807700be4294051405f80322b145858bd700b62a2c0058b450fa21f6c93982908033002c02d805f00320d5c04080c101562d4454a8ad9163a01dc03387d310760f141fc408180320d5c02f800b005a016c0558b51152a2b6403b84a917de036c82c85611831019e852802d09522fba00cc05f005a016ca10805f001600640558b5115b2018e1ba911c80bf002c17a84f8801b2a6c006854f011d0036609808f0aba2c8c0c484b30f4a082400582f5080220f43ea83eb00761ef483a8baf01b2003400582f5142e284c5ab803b003a1a2c0488adf00ee060405980b1010222b42c683871ba1002e01d806301961e9404d8089011e00ec03180cb0f4a002c3538495011202ec02f84f9182d017e01d806301961e943c68089017600740338209080220e4414808701ae075c06d81570fc208ac19f805f176d021e044803b00c6032c3c680bb0412100441e87d500161a9c24a810100de49f2033c73501cd018e00e80890176018c1d680c9106a206c0568495095212cc8ac8a9517522fbc60b8107227201bc07b40638076018c168846902d9018e031803b016a406c00e80890176032441b8819106a206c05a800b1ec6030c057827d12ca33fc30e80e5057a16dc0338a89239e2a4404380d7013d021e044801d0076002c05d80c9106a206c54491cf152205f454a820d106e206415d8a99121a085c7b182bd0b6e093c34582d905b6177c6a9876d113a165436b8a6f197d019e13e801d011202ec0648835103620f43ea800b1ec602bc127868b0412019c06c80fd017e0b62033c965015e021c06b809f00cd021e0448bad0f36002c05d80870269039605d810d016903261fd83f904122a6205ac0c3015e022400e8a85170a2d6c3cd80b519cd018e03189948187030c1648089003a00ec0648697150a082405d8b85195220d440d8b5b01b2002c127868b1ec63a6c2de8df50e761fec3d786051aa6176c16e40c38076032434b83cf1d36002c1e78f63049e1a2c2de8df50e761fec06187af02520392064c00b049e))) (q (q (ReplayFast.packedGroup 6 0x20e43ed879f175e01d407c820314260f4c9c890650aca135c0ad80b1177e0c340b089c717e9026e5ee803f009e127427c8bdd06d62b7a009c0130ab6007a004c00901fd016e004805a809f00240274035801200d2049c0090199023e00480e6811300245a9408780122e0a017c009005d021600487a681030024a4b407b8012033a03cc0091f5d01de004823280df002405a406780124e52032c0511db6248411487f92072347c13a89af1b7a019477a4061801202fa02ac32b000d0126075804900aa3d441908fa080ab0024173827b16a60064236804d8d1a0002024c00908c200b40248ea8801b03d40068561053a0b445c3400d86521c0c00080d70e6e00dc0958e0700024ba40a98b2b009a3dd4050805904b22692003c0551f42001c3be800d00c210e428d4061801201440008ead1eea2d4c02c868d1c0e11a4016400d8efa3ab4194819f000e00347ba4055800e3dd40cf83290efa3ab4022800d849e015491e400780c24a5c3be8ead00a20034230802d000e11bc703405580a20a9402a8397066d001e3be80511d5a1034194819f1b92393407d8007049e021c0ea80fd07120e5c04d4007856e336415491eb0ffe001c0a187c100f1018600c80090efa0144000808f1f410126236808f000101160048618806f06fc2808033861e3d02005c159003100060058fa300c20ffc000400b8016371c030804523f20b1a000c00b1b8e3e6c01b8f730002027c7bd40019f3600dc7b9806102063e6c27a800b1b8e00dc7b992971f3e01247d187071d560274030843900660002024cf9b006e019c7b940379d56002c6e3806100064a741278f9503e600ce02480df0539002e019800b1ea601dc01b806f1e0e01840b992b31d5601840408085059900ce0378037001609ec7838b54801701dc70280371d560274019806f1e0e3e7c03d8f9b0016024c7d18707014e315c41381f5118a1fe43ff8f7b1dfe163c42787c9011200b42278f85072a408a053c00b08c201ec7cd80931f46018403b829d203a00dc7cf8e0509e2042c77f812d058d024e033800b80ee00dc0378f0701020a7400590c51f4502162a3936480173aac7b98c03108a1ebc03b803700de3c1c040901d053a01ec7cd8f9f00c20b1c072800a80f701dc030807b27160a7203dc06107fe3e8c03b8e051d5600cc01b806f1e0e3e7c62b80810ffe1f2403d8f85089e13c414785c680f73aac01b806100de3c1c03b8e05013a14441f84077806e01bc783806108de01240404067a566018201bc0371ea63aac19083651f4500de03083651f4600dc1638049053a0a942a38336806f00240338f731d56300c426880106ca22047d1882b006e093c1638eff077e10ba024c1c100920a94049807b2035019e95f806080cb4cd462540619c963aac1958fa3064a43147b2405f9d56392c1958fa3064a3d940ed875d09a10066230802c801b392c1b2832b1f45002e0968efe8013017c0058009003248742f681dd001a0e0c12591a9117e006c0da8084801b003400580090bda07740528003048207541c3800b01ee07c2006c00b001217b40ee822b003245e4870816900ca06d41ac4009801a019c00582f5044600a420981090012002c0158df308c2043a006c00b070600341c3926303c5006602f800b243a006424a80ad00c21c0a01dd2bf016d00363d280e3017a17ec01d855d0ab6002c00682f500ee2b745ed8b2123ca2ffa03bc2f50f1e029c5e88ac5008e2c2c5a286dd00ee4c62053c2f50182233436e80a6801b307c5ee879b001900ee2ae855b0016153c01d8b4515562bcc5a58b5707422d3a01dc4b30f4a03a428c80bd0016157433b80a700764afc1898362807712cc2ae80090076242c43783651569002600580030011035e7558e9b0e6e3ab2004c00b070e002205bc1a50ef9017e02f80b68013044423481150016088c06d80d70f661e94078855d0012002c8cb854f13aa14da08ac0bb0899002611180b70bda002c0f8905f03ba0022088d0e508c9043e07d802c80db0704036410d800636e2084cf45020e36e201cc5c30071041e94b80ea820b0d9445a947109ce2692080cfbf253e1db438a40f582a20ca2079c36b09f1029e00180a681e303c42f840e58e0e0fda045c2090115038e01d904881b700ec37d40d78076074a057c051124902b606b80b681370a247914061864602da017c59101b5007e3758051003e0c4c18c81510d61007e2ae8012802b0144954807f005e005418185a32802014418e801f04e624842988b54803f00bc00a83030b460144a00831d0b360bfc01d806102f60e4445f824718ce007a030c05100c2026c3be401580a204ac056801501860a7c13d4015815a006c017824b0b4242040958ac1048a014410a82df002902b623680af054a02b2057c0c300a202bc14a40ad818600bc0568ac100a209c2056c12b00a2030c0179081007602b413886150ad607da056c051015902be02880c304e102b613b826308822aac7a782c11c71007e028801f0ef900be009855b002650d42ae80510a9e11b40a8941b0a7e414400ac2fd1165004e056803b0396522c18e8013015e02b401d81cb29164f5c07a8051002a00bc13d805101c502be0098051015e09cc81180ad0396119c07285d101c609b2072c03b0cd24e8448f402f8076236a00ac03b0026465c49080f28027) (ReplayFast.packedGroup 6 0x7c127800d00160054008801906ca25d2008c00d04be3d8c0dd8010802b00cc12780150376007c006923d11b100ce0058025801a067c1b28522802b4e2c00a4023801a012a00ac01900160034291400b8016003400a81bb006d0056005800d0439002e020801f049e003400580150376269c0dd801f001a315c3ff884b185a236200ac00b003e093c00a801f008200f49be87ff1096003461684c0801711bc01181bb0016003402080568017014401181bb001a000400580d48047431400d4015a47a005200dc00d033d0056006804105050046006832700650036008800d0032006c00a80668037003400c80490022003400c801580be0df2008c00d003201049fa827a801f036406e80b8801b010400a801f004a0d5c028800d0da606ec1b2800f049e248424f90a3064a06b2007c017002a003c0128051001a0d94020937f210206ec76d8041007a007c11487ff109600441928e491b1e30b471e4011803e275c263400d804a0054008800d0036017419480f70082041402c401b802e003600a802500a2003c1698011049e09ac00d802300da003407b801f007201f44c083990ec6154ca0d402382564aac287401b9102007c020803d0c8611ac1148dbb1c761fe43ff832b2072212c7858c2b00a608bc0c98333007601a2008c0150082004424f83270a35004600b802500a2007c00780150082093c9bf8275210208e400d80f7002201b40068072803700ec02a400f802a010401280470036003c0118365065203dc08280168047011c01280150036003c011401b808e009400a801b06ca274402cc01f008201641938f75134a347a02cc01f0082099a00dc047004a005400d812b0376276403080588037007c0238025002a010401e832900ca2e5400d842280c301044c7801680b3010442a8016808f009402880150082093c023800f04ea0d94030812b255600040068df500b23d5a030c04104ea0d94194400f8ab20d0437b924300c204ac8fc800f01dd011e127802500a20054023812b037600e4955800c80d3007c0d280559a3e11aa023c01f049e005468f8039064a38f201cc01f098d009600a8039004a0054020856104f602343814025802a009401cc0670e05009600a8025049e054400f8039050a0152012c519034a011a00ac0250386009407b8015283a4d34035405f8682008a012c02500be0d94020841080bf009402f80678082005c173856b22a5017e012875d0d8a0104895827a80ab38f418f8f44804b1df400f8041004a271402a923d076e093c0208055138a426c02ec3bf294d0106068805d0082087202ec25d00be4a6402e405f80be010471e83251ead017612e80410651012e4de8fa08083037c0259299033e012c237804b00ba11b400c84390002001c48380550f6e1c1c6ed834908c2010202ec0670096032c02e809f0186147c237846d003200044048907012e015420f8ddb0b360b14145802d0b0e14ea033c1070095018e1438025156a106a02fc01f087248f202dc94506120c7c71b404ba18a037c21c801f0cf100e618d8068805f1d8c076402b87f24cec04740239242005e015855d00562aac00b803f00122bcc1028b4b0046044a015c017005e2d44044802b093a02a2017c06f01c1005e2ad8009070e005c555800906d604342b08089005e05c40a18593009500be2b08aab00120dac0a88e38802f000c56c801700c62d4200ecb9f00722af4017801d093a03ca01cc03916022e945d4801d0412016c011854f174d016e01f855b175100be0178091167500be127802e808f24e407b8360807713ec8408060805f00740178ba90ab62ebc004820900762c042a78ba700462e9201dc02f007315745d4402f809e002459d83690012007424e84f88047312441e88330fd20f3438d81e71e62139490c4019808a093c00c855b007600bc00f8051257e4a5c02f8461005a008c01f8b6f0aba153c57c8b7f018e0dcc07d80391b2d006601d801f00f60062017c0a5252e00ec01783a480770d942e79297010201e495f85cf0076067c9b883048077014495f81a1033d00be01d807508de069495f85cf00a20b2c1688345012a019c023807702fe0e7c11e81eb010a016c01791c2808f173c033834500a201d423782d10596069495f855b07b2021402d802f008d02160cf81ef099e14e203bc583010901d60d2801f258201d42ad92bf296e001a03ac01f00f600b2038c0b316a9011e14b82a2801301c4004804f17b601c4062869f00ee2d141b88bd70202011a038c0710aba2c2a038c04f0ab600fc3c880470116153c5ea8bd10e3606242444069863e38ea030c92f0c8601a200fc07100c2007a038c00100c200fc322804e80c31584189856102a2018471c80711c3e0c6c04c40718efa01862b082a500a24d3400080611c3e067c1de82ab268a38d2030d34d00a202641d683bc807f2b7c01f836b17b900fe60f803f0a56300201fc03f013630640278bdd0f3e027472d403f97ba00fc101804f0f3e1ee441c8c1f0aca2efc0308673106a206c464822b142e284c0388c0b1bba0bbc93188c7104a30049e881470e260cbc196818280c303e401f8203009e2ebc5ee879f0f7220e403a8061183e15944e38bbe80eb01d460f409d9802051404e4075809e2f7404d8c19069e01d404ec55d164501d60d1803f009e2f743dc883d0fd2)) (q (ReplayFast.packedGroup 4 0x14c057808310860084180903900524c22002c009000a004c027804d005a11a40098042800b00144d18005049e09a40048013009e01340168329000e028c230800d0bbe086400980010b6e008c1528027050e100c829901910861b7c36b8595007e210430e855b07b2003c005801c800b1df400a827b000a004c06480c3124500ae01e80230036018c00684b9109a014c0b892f2800b0014011401d81260072014c2d3031900260048ea8804f002474e402580123a9a011c0091c3d006e0048d96802b002474c401180123ab2007c0091d1d00360048e8680170b4c151400980260024005800d0082003c173802900fe17b48a9400f803e003c004923d0021003e004800f00324acc024400f8012003402d40098016002400f801b0376003402080ab00ad002600d81bb0012003401b400980360024069815080130b2c13e801b0376003406a8015044a010402b82610046006446c82270832211c455884d0f96094c1d68357003e002c004802507ae0a34015801d106a003c0134025801600240dd800d01aa010402b800102760d5c00f81c3075a00ac1f1883d0e6a156c3f4858d0c9a2a9430f840f0062349200dc01500360d940068041004a0f6c130835a802b005c005c041001609ec12780190022007c91e4011801a3cdc1848f448017) (ReplayFast.packedGroup 3 0xa007c001801b000202aa002c001049e007c002800700320d94135826f00223f0c004802b269a52da004c00106ca004400c8027003e03dc01184ed16f5001e0008007003e4e240124007800200140288357003e021c004804d005a1604017400581760052000c001008a002402780050036001c2ff8070800f000400b400580060006002856102a20002002c00503760002002d3d1002100060028365000a093c3be826f04d6004c00c82a50046009c0038329101200044e2800b09da4a0c06982bf0286003c59086df1081002e01a829700f200640118027001a001c0cf801b20a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27830 : (runProg 6 (evenMask 217) (s27830,get4 s27830 0) p27830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h96 h100 h102 h106 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7786,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R Z4565 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2668 u36 36),(R (R Z6954 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z166 u36 36),Z3735,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1026,Z4786,Z1026,Z1026⟩,⟨Z2001,Z6126,Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z7162,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3982,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1283 u90 90),(R (R Z5092 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2214,(R (R Z6375 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R (R Z4216 u36 36) u100 100),Z618,Z618⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R Z5378 u36 36) u100 100),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u110 Z2491 110),Z6712,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u127 Z3257 127),(R (R Z7541 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R Z5820 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R Z7040 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3795,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1074,(R (R Z4910 u76 76) u96 96),Z1074,Z1074⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6174 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2902,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),Z4046,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1303 26),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2248,Z6410,Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,Z4298,Z669,Z669⟩,⟨Z1490,(R Z5456 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6756 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R Z4670 u106 106),Z960,Z960⟩,⟨(R Z1894 u38 38),Z5980,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2757,(R (R Z7087 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z275,Z3848,Z275,Z275⟩,⟨Z1111,(R (R Z4989 u76 76) u124 124),Z1111,Z1111⟩,⟨Z2086,(R Z6228 u82 82),Z2086,Z2086⟩,⟨(R u113 Z2943 113),(R Z7230 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4104 u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1369,(R (R Z5237 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2314,Z6532,Z2314,Z2314⟩,⟨(R Z3203 u46 46),(R (R Z7500 u24 24) u88 88),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u110 Z715 110),Z4456,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1510,(R (R Z5636 u106 106) u124 124),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R (R Z6799 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7647,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,Z4720,Z986,Z986⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6052,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u102 Z2795 102),Z7118,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1168,(R (R Z5036 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2144,(R (R Z6294 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u26 Z2981 26),(R Z7273 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1399,(R Z5345 u106 106),Z1399,Z1399⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6625,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3225,(R (R Z7517 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5747 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2608 49),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3445,Z7726,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7807,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R Z4574 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),Z6972,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3758,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1046,(R (R Z4803 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2022,Z6136,Z2022,Z2022⟩,⟨Z2855,(R Z7176 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z390,(R Z4006 u96 96),Z390,Z390⟩,⟨(R u26 Z1290 26),Z5137,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2223,(R (R Z6384 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3086,Z7350,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4243,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R Z5397 u106 106),Z1447,Z1447⟩,⟨Z2505,Z6719,Z2505,Z2505⟩,⟨(R u127 Z3261 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z4636,Z887,Z887⟩,⟨(R Z1789 u36 36),Z5870,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R Z7047 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1082,(R Z4921 u76 76),Z1082,Z1082⟩,⟨(R u102 Z2059 102),(R Z6190 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2909 u88 88),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4070 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1307 26),(R Z5175 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2255,Z6446,Z2255,Z2255⟩,⟨(R u127 Z3162 127),Z7429,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4344 u106 106),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1497,(R (R Z5469 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z6767,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z966,Z4680,Z966,Z966⟩,⟨(R u102 Z1901 102),Z6008,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),(R (R Z7092 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5006 u76 76) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2107,Z6242,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z7237 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4118 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1382,(R (R Z5269 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u110 Z2326 110),Z6551,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3212,(R (R Z7504 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1514,(R (R Z5669 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u49 Z2551 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7677,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R Z4733 u76 76),Z1004,Z1004⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6084,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2801,Z7128,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z5051 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,(R (R Z6350 u24 24) u88 88),Z2151,Z2151⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7286 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4170,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1405 26),(R Z5352 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6647,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5761 u36 36) u100 100) u106 106),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2622 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7749,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7832,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6990,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3762,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1053,(R (R Z4860 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2028,Z6152,Z2028,Z2028⟩,⟨(R Z2883 u24 24),(R Z7190 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4022 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1294 26),(R Z5145 u96 96),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2237,(R (R Z6396 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3094,(R (R Z7399 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z645 79),(R Z4270 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1467,(R Z5402 u106 106),Z1467,Z1467⟩,⟨(R u49 Z2515 49),Z6737,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z4652 u106 106),Z940,Z940⟩,⟨(R Z1814 u100 100),Z5934,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3823,Z249,Z249⟩,⟨Z1086,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1086,Z1086⟩,⟨Z2066,(R Z6200 u82 82),Z2066,Z2066⟩,⟨(R u49 Z2914 49),(R Z7216 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4080 u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1314 26),(R Z5197 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6472,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3166 127),Z7482,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4432 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1502,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2538 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7592,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z972,Z4692,Z972,Z972⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6030,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2781,Z7097,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z289 102),Z3868,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2125,Z6260,Z2125,Z2125⟩,⟨Z2961,(R Z7245 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4138,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1390,(R (R Z5273 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u110 Z2377 110),Z6568,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3216,(R (R Z7509 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z731 15),Z4482,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1518 26),(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2572 113),Z6827,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,Z7692,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,Z3713,Z146,Z146⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4744 u76 76) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),Z6106,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2814 63),Z7136,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3931 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),Z5057,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2158 u46 46),(R (R Z6358 u24 24) u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z7308 u24 24) u88 88),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z580,(R Z4182 u124 124),Z580,Z580⟩,⟨(R u26 Z1409 26),(R (R Z5366 u96 96) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6656,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4542 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5765 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z7762,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4588 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5785 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2698 u100 100) u124 124),Z7026,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1069,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1069,Z1069⟩,⟨Z2039,Z6166,Z2039,Z2039⟩,⟨Z2891,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z404 u88 88),Z4030,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1298 26),(R (R Z5151 u36 36) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨Z3124,(R (R Z7403 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),(R Z4286 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,(R Z5413 u124 124),Z1479,Z1479⟩,⟨(R u113 Z2526 113),(R Z6752 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z949,(R Z4660 u106 106),Z949,Z949⟩,⟨Z1886,Z5968,Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3830,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1096,(R (R Z4950 u76 76) u124 124),Z1096,Z1096⟩,⟨Z2076,(R Z6212 u82 82),Z2076,Z2076⟩,⟨(R u49 Z2929 49),(R Z7224 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z455,(R Z4092 u76 76),Z455,Z455⟩,⟨Z1357,Z5207,Z1357,Z1357⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6504,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R Z3198 u46 46),(R (R Z7494 u24 24) u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z705,(R Z4444 u106 106),Z705,Z705⟩,⟨(R u26 Z1506 26),(R (R Z5613 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2543 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7636,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,Z4706,Z979,Z979⟩,⟨(R u102 Z1957 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),Z7106,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2135,Z6276,Z2135,Z2135⟩,⟨Z2971,(R Z7252 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z512,(R Z4146 u96 96),Z512,Z512⟩,⟨(R u26 Z1395 26),Z5289,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u110 Z2384 110),Z6603,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3220 110),(R (R Z7513 u24 24) u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z737 15),Z4498,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1535,(R (R (R Z5714 u36 36) u96 96) u100 100),Z1535,Z1535⟩,⟨Z2594,(R Z6884 u82 82),Z2594,Z2594⟩,⟨Z3420,Z7717,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨(R Z1021 u88 88),(R (R Z4758 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1978,(R (R Z6116 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z7152,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3955,Z353,Z353⟩,⟨Z1274,(R (R Z5078 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2204,(R (R Z6363 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z588,Z4202,Z588,Z588⟩,⟨Z1413,(R (R Z5374 u36 36) u100 100),Z1413,Z1413⟩,⟨(R Z2475 u46 46),Z6683,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3251 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,(R (R Z4558 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1627 u24 24),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,(R (R Z6950 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3488,Z7775,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7790,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z4566 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5774 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R (R Z6956 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z167 u36 36),Z3739,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1027,(R Z4788 u96 96),Z1027,Z1027⟩,⟨Z2002,Z6128,Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z7165,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,Z3986,Z380,Z380⟩,⟨(R Z1285 u90 90),(R (R Z5117 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2217,(R (R Z6376 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u127 Z3062 127),Z7321,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4228 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5379 u36 36) u100 100),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u110 Z2492 110),Z6713,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u127 Z3258 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z875 26),Z4630,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1783,Z5831,Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R Z7042 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1075,Z1075⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6178 u24 24) u82 82) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2906,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z424 1),(R Z4052 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1304 26),(R (R Z5156 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2249,Z6432,Z2249,Z2249⟩,⟨(R u127 Z3151 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4302,Z671,Z671⟩,⟨Z1494,(R (R Z5465 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z6757 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z4672 u106 106),Z961,Z961⟩,⟨(R Z1896 u38 38),Z5984,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,(R (R Z7088 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1112,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1112,Z1112⟩,⟨Z2095,(R Z6230 u82 82),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z7231 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4110 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1370,(R Z5245 u124 124),Z1370,Z1370⟩,⟨(R Z2317 u46 46),Z6539,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3208,(R (R Z7501 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u110 Z716 110),Z4458,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u26 Z1511 26),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2548 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z7651,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,Z4726,Z990,Z990⟩,⟨(R u102 Z1962 102),Z6056,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2796 102),Z7123,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,(R (R Z5038 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2145,(R (R Z6296 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u26 Z2984 26),(R Z7277 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4162 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5348,Z1400,Z1400⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6628,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u63 Z3233 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4513 u36 36) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5748 u96 96) u124 124),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),(R Z6906 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,Z7736,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3508,Z7811,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4576 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5778 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),Z6977,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3759,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1048,(R (R (R Z4849 u36 36) u96 96) u100 100),Z1048,Z1048⟩,⟨Z2024,Z6139,Z2024,Z2024⟩,⟨Z2859,(R Z7177 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z392,(R (R Z4010 u36 36) u100 100),Z392,Z392⟩,⟨(R u26 Z1291 26),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2224,(R (R Z6392 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3087,Z7352,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z630 15),Z4250,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1452,(R Z5398 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6722,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R (R Z7547 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z4638,Z917,Z917⟩,⟨Z1808,Z5874,Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z7048 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1083,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1083,Z1083⟩,⟨(R u102 Z2060 102),(R Z6192 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2910 u88 88),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4072 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1308 26),Z5180,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2258,Z6448,Z2258,Z2258⟩,⟨(R u127 Z3163 127),Z7442,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4356,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1499,(R (R Z5470 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6768,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7578,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,Z4682,Z967,Z967⟩,⟨Z1913,Z6012,Z1913,Z1913⟩,⟨(R Z2777 u38 38),(R (R Z7093 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3863,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5008 u76 76) u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2108,Z6244,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z7238 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z481,(R Z4120 u76 76),Z481,Z481⟩,⟨Z1387,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1387,Z1387⟩,⟨(R u110 Z2329 110),Z6552,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3213 110),(R (R Z7505 u24 24) u88 88),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4470 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1515,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1515,Z1515⟩,⟨(R u113 Z2568 113),Z6808,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,Z7680,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R Z4735 u76 76),Z1005,Z1005⟩,⟨(R u102 Z1966 102),Z6100,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2806,Z7130,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3895,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R (R Z5052 u76 76) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2152,(R (R Z6352 u24 24) u88 88),Z2152,Z2152⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z7290 u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4174,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1406 26),(R (R Z5353 u36 36) u100 100),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6648,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4522 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5762 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6920,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7753,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7836,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R (R Z4585 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1712,(R (R Z5782 u36 36) u100 100),Z1712,Z1712⟩,⟨(R Z2695 u124 124),Z6996,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3763,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1057,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1057,Z1057⟩,⟨Z2029,Z6162,Z2029,Z2029⟩,⟨(R Z2884 u24 24),(R Z7191 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z401,(R Z4024 u106 106),Z401,Z401⟩,⟨(R u26 Z1295 26),(R Z5147 u96 96),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2238,(R (R Z6398 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3095,(R (R Z7400 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4274 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,Z5404,Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6738,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R Z4654 u106 106),Z941,Z941⟩,⟨(R Z1815 u100 100),Z5956,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z7057,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3826,Z258,Z258⟩,⟨Z1093,(R (R Z4945 u76 76) u106 106),Z1093,Z1093⟩,⟨(R u102 Z2070 102),(R Z6203 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2920 49),(R Z7217 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5198 u36 36) u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6476,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3175,(R (R Z7489 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z702,Z4438,Z702,Z702⟩,⟨Z1503,(R (R Z5601 u96 96) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6781,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7596,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z973,Z4696,Z973,Z973⟩,⟨(R u102 Z1953 102),(R Z6034 u82 82),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2782 102),Z7100,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3873,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1129,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z6264,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R Z7246 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4140,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1392,(R (R Z5274 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u110 Z2378 110),Z6596,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u110 Z3217 110),(R (R Z7510 u24 24) u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4486 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1519 26),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2573 113),Z6836,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,Z7696,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z147,Z3715,Z147,Z147⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4747 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6108,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z2815 63),Z7144,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3935 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1239 26),(R (R Z5063 u36 36) u100 100),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2189,(R (R Z6359 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3018,(R (R Z7309 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z581,Z4186,Z581,Z581⟩,⟨(R u26 Z1410 26),(R Z5369 u96 96),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6668,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4546 u96 96) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,Z7766,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4622 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1736 u36 36),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7030,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3774,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1070,(R (R Z4867 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2040,Z6168,Z2040,Z2040⟩,⟨Z2896,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z405 u88 88),Z4032,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1299 26),(R (R Z5152 u36 36) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2243,Z6404,Z2243,Z2243⟩,⟨(R u63 Z3127 63),(R (R Z7404 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4288 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,Z5414,Z1480,Z1480⟩,⟨(R u113 Z2527 113),(R Z6753 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,(R Z4662 u106 106),Z950,Z950⟩,⟨Z1887,(R (R Z5973 u24 24) u88 88),Z1887,Z1887⟩,⟨Z2750,(R (R Z7084 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z271 u38 38),Z3831,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1097 u24 24),(R Z4951 u76 76),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2081 u100 100),(R Z6216 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2930 49),(R Z7226 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,(R (R Z4096 u76 76) u106 106),Z459,Z459⟩,⟨Z1361,(R (R Z5212 u36 36) u100 100),Z1361,Z1361⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),Z6512,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3199,(R (R Z7496 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z709,Z4450,Z709,Z709⟩,⟨(R u26 Z1507 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z7638,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z4708,Z980,Z980⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z6047 u24 24) u88 88),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2792,Z7108,Z2792,Z2792⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2138,Z6288,Z2138,Z2138⟩,⟨Z2976,(R Z7254 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4150 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1396 26),(R (R Z5317 u36 36) u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6608,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3221,(R (R Z7514 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z741 15),Z4500,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1536,(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124),Z1536,Z1536⟩,⟨(R u49 Z2595 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7718,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3722,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4761 u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1980,Z6118,Z1980,Z1980⟩,⟨(R u127 Z2840 127),Z7153,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,Z3963,Z366,Z366⟩,⟨Z1277,(R Z5081 u106 106),Z1277,Z1277⟩,⟨Z2205,(R (R Z6364 u24 24) u88 88),Z2205,Z2205⟩,⟨Z3042,(R (R Z7315 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z589,Z4206,Z589,Z589⟩,⟨Z1414,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1414,Z1414⟩,⟨(R Z2477 u46 46),Z6684,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3253 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4560 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R (R Z6951 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3489,Z7777,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7796,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R Z4568 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5775 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),(R (R Z6957 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z173,Z3741,Z173,Z173⟩,⟨Z1037,(R (R Z4789 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2009,Z6130,Z2009,Z2009⟩,⟨(R u127 Z2850 127),Z7166,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z383,Z3998,Z383,Z383⟩,⟨(R Z1286 u90 90),(R Z5127 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2218,(R (R Z6380 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u127 Z3063 127),Z7332,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4234,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z5380 u36 36) u100 100) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u110 Z2493 110),(R Z6714 u82 82),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u127 Z3259 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z878 26),Z4632,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1786 u36 36),(R Z5839 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R Z7043 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,(R Z4917 u76 76),Z1076,Z1076⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4058 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1305 26),Z5166,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2252,Z6442,Z2252,Z2252⟩,⟨(R u127 Z3152 127),Z7412,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,Z4310,Z688,Z688⟩,⟨Z1495,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R Z6761 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z7567,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z964,Z4674,Z964,Z964⟩,⟨(R u102 Z1899 102),Z5988,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2768,(R (R Z7089 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z277 102),Z3856,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1122,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z1122,Z1122⟩,⟨Z2099,(R Z6232 u82 82),Z2099,Z2099⟩,⟨(R u113 Z2947 113),(R Z7233 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,(R (R Z4114 u76 76) u124 124),Z472,Z472⟩,⟨Z1371,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1371,Z1371⟩,⟨(R Z2318 u46 46),Z6543,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3209 110),(R (R Z7502 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4462 u124 124),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u26 Z1512 26),(R Z5662 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2549 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,Z7662,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z992 u24 24),(R Z4730 u124 124),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1963 102),Z6060,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2798 102),Z7125,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6298,Z2146,Z2146⟩,⟨Z2986,(R Z7278 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),(R Z4164 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R Z5350 u124 124),Z1401,Z1401⟩,⟨Z2401,Z6632,Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1550 u96 96),(R (R Z5750 u96 96) u124 124),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2610 49),(R Z6914 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,Z7740,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z7817,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R (R Z4578 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5779 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,Z6979,Z2680,Z2680⟩⟩,⟨⟨(R Z190 u100 100),Z3760,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1051,(R (R Z4852 u96 96) u106 106),Z1051,Z1051⟩,⟨Z2025,Z6143,Z2025,Z2025⟩,⟨Z2871,(R Z7185 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z394,(R (R Z4011 u36 36) u100 100),Z394,Z394⟩,⟨(R u26 Z1292 26),(R (R Z5141 u96 96) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2229,(R (R Z6394 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3088,Z7378,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z634 15),Z4262,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,(R Z5399 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6731 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R Z7549 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z922,Z4648,Z922,Z922⟩,⟨(R Z1812 u100 100),Z5890,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),(R Z7050 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨Z1084,(R Z4939 u76 76),Z1084,Z1084⟩,⟨Z2064,(R Z6194 u82 82),Z2064,Z2064⟩,⟨(R Z2911 u88 88),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4076 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1311 26),Z5191,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2261,Z6452,Z2261,Z2261⟩,⟨(R u127 Z3164 127),Z7443,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4422,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1500,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6776,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z7585,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,Z4684,Z969,Z969⟩,⟨Z1923,Z6024,Z1923,Z1923⟩,⟨(R Z2778 u38 38),(R (R Z7094 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R Z1126 u88 88),(R (R Z5009 u76 76) u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2121,Z6246,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7241 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4122,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,(R (R Z5271 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2347,Z6559,Z2347,Z2347⟩,⟨Z3214,(R (R Z7506 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4474 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1516,(R (R Z5671 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2569 113),Z6819,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,Z7681,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,(R (R Z4740 u76 76) u96 96),Z1006,Z1006⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z6102 u82 82),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z2808 63),Z7131,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3907,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1181,(R Z5053 u76 76),Z1181,Z1181⟩,⟨Z2156,(R (R Z6354 u24 24) u88 88),Z2156,Z2156⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z7292 u82 82),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4176,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1407 26),Z5362,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6649,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4534 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5763 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7754,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7848,(R u65 Z22 65)⟩,⟨Z811,(R (R Z4586 u36 36) u100 100),Z811,Z811⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5783 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2696 u100 100),Z7017,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨Z1058,(R (R Z4864 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2030,Z6163,Z2030,Z2030⟩,⟨Z2886,(R Z7195 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R Z402 u88 88),Z4026,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1296 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2240,(R (R Z6399 u24 24) u88 88),Z2240,Z2240⟩,⟨Z3096,(R (R Z7401 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4276 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z5405,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6748 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z4656 u106 106),Z943,Z943⟩,⟨Z1817,Z5960,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3827,Z261,Z261⟩,⟨Z1094,(R Z4946 u76 76),Z1094,Z1094⟩,⟨(R u102 Z2071 102),(R Z6207 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2926 49),(R Z7220 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z5204,Z1355,Z1355⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6488,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3177,(R (R Z7490 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z703,Z4440,Z703,Z703⟩,⟨Z1504,(R (R Z5606 u96 96) u124 124),Z1504,Z1504⟩,⟨Z2541,Z6783,Z2541,Z2541⟩,⟨Z3325,Z7617,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z974,Z4698,Z974,Z974⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6036 u82 82),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2789 102),Z7102,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z294,Z3874,Z294,Z294⟩,⟨Z1141,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1141,Z1141⟩,⟨(R Z2131 u106 106),Z6268,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2968,(R Z7247 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4142,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1393,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1393,Z1393⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6597,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3218,(R (R Z7511 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z734 15),Z4490,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1520,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1520,Z1520⟩,⟨(R u113 Z2575 113),Z6847,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z7704,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨(R (R Z1019 u82 82) u88 88),Z4751,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1973 102),Z6110,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u63 Z2826 63),Z7147,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3943,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1242 26),Z5075,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2191,(R (R Z6360 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z585,Z4188,Z585,Z585⟩,⟨Z1411,(R (R Z5371 u96 96) u124 124),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6669,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4548 u96 96) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5767 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7767,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4624 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1737 u38 38),(R (R Z5787 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z7034,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1071,(R Z4885 u106 106),Z1071,Z1071⟩,⟨Z2050,(R Z6170 u82 82),Z2050,Z2050⟩,⟨Z2897,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,⟨(R u26 Z1301 26),(R (R Z5153 u36 36) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2245,Z6406,Z2245,Z2245⟩,⟨(R u63 Z3128 63),(R (R Z7406 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4294,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z5417 u124 124),Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R Z6754 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z951,(R Z4664 u106 106),Z951,Z951⟩,⟨(R Z1892 u38 38),(R (R Z5974 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,(R (R Z7085 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),Z3832,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1100 u24 24),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2083,(R Z6223 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z7227 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4098 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1364,Z5219,Z1364,Z1364⟩,⟨Z2295,Z6515,Z2295,Z2295⟩,⟨(R Z3200 u46 46),(R (R Z7498 u24 24) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z711,Z4452,Z711,Z711⟩,⟨Z1508,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1508,Z1508⟩,⟨(R u49 Z2545 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,Z7642,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z984,Z4710,Z984,Z984⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z6048 u24 24) u88 88),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u102 Z2793 102),Z7112,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2139,Z6290,Z2139,Z2139⟩,⟨Z2977,(R Z7255 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4152 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1397 26),(R Z5341 u96 96),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6612,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u110 Z3222 110),(R (R Z7515 u24 24) u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z742 79),Z4502,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1546,(R (R (R Z5716 u36 36) u96 96) u100 100),Z1546,Z1546⟩,⟨(R u49 Z2597 49),Z6888,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,Z7722,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3729,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,Z4765,Z1023,Z1023⟩,⟨Z1983,Z6120,Z1983,Z1983⟩,⟨(R u127 Z2841 127),Z7157,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3974 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1280,(R Z5086 u124 124),Z1280,Z1280⟩,⟨Z2209,(R (R Z6368 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u127 Z3056 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z590,(R Z4210 u96 96),Z590,Z590⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5376 u36 36) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2478 u46 46),Z6685,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3254 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1629,Z1629⟩,⟨Z2658,(R (R Z6952 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3491,Z7781,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7802,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z4572 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5776 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),(R (R Z6958 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z179,Z3756,Z179,Z179⟩,⟨Z1038,(R Z4797 u124 124),Z1038,Z1038⟩,⟨Z2015,Z6131,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,⟨(R u26 Z1289 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2219,(R (R Z6382 u24 24) u88 88),Z2219,Z2219⟩,⟨Z3085,Z7340,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),Z4242,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R Z5381 u36 36) u100 100),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2498,(R (R Z6717 u24 24) u88 88),Z2498,Z2498⟩,⟨(R u127 Z3260 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z879 26),Z4634,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1788 u36 36),Z5853,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7046 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1081,(R Z4918 u76 76),Z1081,Z1081⟩,⟨(R u102 Z2058 102),(R Z6184 u82 82),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2908 u88 88),(R (R (R Z7210 u24 24) u82 82) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4060 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1306 26),Z5167,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2254,Z6444,Z2254,Z2254⟩,⟨(R u127 Z3154 127),Z7423,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R (R Z4330 u36 36) u100 100),Z692,Z692⟩,⟨Z1496,(R (R Z5468 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7573,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z965,Z4676,Z965,Z965⟩,⟨(R u102 Z1900 102),Z6003,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2774 u38 38),(R (R Z7090 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z284,Z3860,Z284,Z284⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2105,(R (R Z6240 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u113 Z2952 113),(R Z7235 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4116 u76 76) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1376,(R (R Z5266 u96 96) u124 124),Z1376,Z1376⟩,⟨(R Z2319 u46 46),Z6548,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3211 110),(R (R Z7503 u24 24) u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z718,Z4466,Z718,Z718⟩,⟨(R u26 Z1513 26),(R (R Z5668 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2550 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7672,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z995 u24 24),(R Z4732 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6080,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u102 Z2799 102),Z7127,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z5043 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2150,Z6344,Z2150,Z2150⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7282 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,Z5351,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6636,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1551 u90 90),(R Z5751 u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2621 113),(R Z6915 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z7747,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3514,Z7822,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5780 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2686,Z6987,Z2686,Z2686⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3761,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1052,(R Z4855 u96 96),Z1052,Z1052⟩,⟨Z2027,Z6148,Z2027,Z2027⟩,⟨Z2876,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2876,Z2876⟩⟩,⟨⟨Z397,Z4018,Z397,Z397⟩,⟨(R u26 Z1293 26),(R Z5144 u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2236,(R (R Z6395 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3091,Z7396,Z3091,Z3091⟩⟩,⟨⟨Z643,Z4266,Z643,Z643⟩,⟨Z1465,(R (R Z5401 u106 106) u124 124),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z4650 u106 106),Z938,Z938⟩,⟨(R Z1813 u100 100),Z5930,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),(R Z7052 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z1085,(R (R Z4941 u76 76) u96 96),Z1085,Z1085⟩,⟨Z2065,(R Z6196 u82 82),Z2065,Z2065⟩,⟨Z2912,(R Z7215 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4078 u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1312 26),Z5195,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2266 u36 36),Z6468,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3165 127),Z7469,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4426 u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u26 Z1501 26),(R (R Z5472 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2537 113),Z6778,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7587,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3642,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z970,Z4690,Z970,Z970⟩,⟨(R u102 Z1951 102),Z6028,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2779 u38 38),Z7096,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3866,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1127 u82 82),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2122,Z6256,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7243 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4126,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1389,(R (R Z5272 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6564,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u110 Z3215 110),(R (R Z7507 u24 24) u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4476 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u26 Z1517 26),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2570 113),Z6826,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3393,Z7691,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z141,Z141⟩,⟨Z1016,(R (R (R Z4741 u36 36) u76 76) u100 100),Z1016,Z1016⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z6104 u82 82),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z2811 63),Z7132,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3911,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R (R Z5054 u76 76) u124 124),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R (R Z6356 u24 24) u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7293 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4178,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1408 26),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6652,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4538 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5764 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6935,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,Z7758,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,Z7852,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4587 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5784 u36 36) u100 100) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),Z7022,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z4865 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2038,Z6164,Z2038,Z2038⟩,⟨Z2888,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z403 u88 88),Z4028,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1297 26),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2241,(R (R Z6400 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3097,(R (R Z7402 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z648 79),Z4282,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z5409,Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,(R Z4658 u106 106),Z948,Z948⟩,⟨Z1885,(R Z5964 u82 82),Z1885,Z1885⟩,⟨(R u113 Z2744 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3829,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,(R Z4948 u76 76),Z1095,Z1095⟩,⟨(R u102 Z2072 102),(R Z6208 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2927 49),(R Z7222 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R Z5206 u124 124),Z1356,Z1356⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),Z6500,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3195,(R (R Z7491 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u110 Z704 110),(R Z4442 u106 106),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u26 Z1505 26),(R (R Z5609 u36 36) u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2542 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,Z7626,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z978,Z4700,Z978,Z978⟩,⟨(R u102 Z1956 102),Z6040,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,Z7104,Z2790,Z2790⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1142,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1142,Z1142⟩,⟨(R Z2134 u106 106),Z6272,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u26 Z2969 26),(R Z7251 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4144,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1394,(R (R Z5276 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6600,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u110 Z3219 110),(R (R Z7512 u24 24) u88 88),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z735 15),Z4494,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1534,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1534,Z1534⟩,⟨(R Z2593 u82 82),Z6882,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3399,Z7707,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,⟨(R Z1020 u82 82),(R Z4757 u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1977,(R (R Z6114 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z7151,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3951,Z349,Z349⟩,⟨Z1273,(R Z5077 u96 96),Z1273,Z1273⟩,⟨Z2198,(R (R Z6362 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u63 Z3025 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z587,Z4190,Z587,Z587⟩,⟨Z1412,(R Z5372 u96 96),Z1412,Z1412⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4550 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z7768,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4626,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5788 u36 36) u100 100) u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2701 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1072,(R Z4905 u76 76),Z1072,Z1072⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6172 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2899,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1302 26),(R (R Z5154 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2246,Z6408,Z2246,Z2246⟩,⟨(R u63 Z3136 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4296,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2529 113),(R Z6755 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z952,(R (R Z4668 u106 106) u124 124),Z952,Z952⟩,⟨(R Z1893 u38 38),(R (R Z5976 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,(R (R Z7086 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R Z273 u38 38),Z3847,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1110,(R (R Z4980 u76 76) u96 96),Z1110,Z1110⟩,⟨Z2084,(R Z6226 u82 82),Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R Z7229 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z466,(R Z4100 u76 76),Z466,Z466⟩,⟨Z1366,(R Z5236 u96 96),Z1366,Z1366⟩,⟨Z2312,Z6516,Z2312,Z2312⟩,⟨(R Z3201 u46 46),(R (R Z7499 u24 24) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z714,Z4454,Z714,Z714⟩,⟨Z1509,(R (R Z5616 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u49 Z2546 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,Z7646,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z4712,Z985,Z985⟩,⟨(R u102 Z1960 102),Z6050,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2794,Z7117,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1167,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨Z2140,Z6292,Z2140,Z2140⟩,⟨(R u26 Z2978 26),(R Z7256 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4158,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1398 26),(R (R Z5342 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u110 Z2390 110),Z6619,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3223 110),(R (R Z7516 u24 24) u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z743 79),Z4510,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z5736 u96 96) u106 106) u124 124),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z6900,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,Z7725,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3733,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1025,(R (R Z4774 u36 36) u100 100),Z1025,Z1025⟩,⟨Z1989,Z6122,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z7158,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3978,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1282 u90 90),Z5087,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,(R (R Z6372 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z591,(R (R Z4214 u36 36) u100 100),Z591,Z591⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z5377 u36 36) u100 100),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2479,Z6688,Z2479,Z2479⟩,⟨(R u127 Z3255 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1630 u24 24),(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,(R (R Z6953 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3495,Z7782,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27830 ok27830)
