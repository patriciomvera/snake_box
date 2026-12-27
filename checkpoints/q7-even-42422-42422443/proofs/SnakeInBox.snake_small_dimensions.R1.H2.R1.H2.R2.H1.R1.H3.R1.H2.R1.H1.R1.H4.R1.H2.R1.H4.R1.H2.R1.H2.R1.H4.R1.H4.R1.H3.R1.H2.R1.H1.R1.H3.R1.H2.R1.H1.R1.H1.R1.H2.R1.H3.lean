import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33717 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408159) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 7315628045) (lf 13288333382) (lf 7315628045) (lf 7315628045)) (node (lf 15638257831) (lf 7305649320498383061004) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940485) (lf 3227987) (lf 9731940485) (lf 9731940485)) (node (lf 12684976269) (lf 963853888912949272) (lf 12684976269) (lf 12684976269)) (node (lf 133605361377491) (lf 127550328922160) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 8117477200926966628372) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772715033) (lf 102266258800686) (lf 31339772715033) (lf 31339772715033)) (node (lf 136354475983060) (lf 107762072190996) (lf 136354475983060) (lf 136354475983060)) (node (lf 8121147495) (lf 101162317971504) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127537679366701088780) (lf 963877534318641198) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6778691653) (lf 136354475212896) (lf 6778691653) (lf 6778691653)) (node (lf 794719) (lf 115460666966066) (lf 794719) (lf 794719)) (node (lf 139105067049149) (lf 9002956971651933814852) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 100065222246416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297806) (lf 16375513183) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66527500509225) (lf 8117396131735627300876) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222791) (lf 3318163) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 116558702215196) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 1044942872669577284) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 882795691481890852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893331) (lf 878294296514854936) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 12214403126) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 108862657576996) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 945870276460675120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730837) (lf 15033720928) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768159698950) (lf 963886874261880904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890896033) (lf 108864268189756) (lf 123709890896033) (lf 123709890896033)) (node (lf 909407) (lf 8560280153176907939914) (lf 909407) (lf 909407)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 1008885487811231760) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416017) (lf 882786897200971796) (lf 5436416017) (lf 5436416017)) (node (lf 1117024664621449384) (lf 936825695555420172) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 114359947894926) (lf 3260781) (lf 114359947894926) (lf 114359947894926)) (node (lf 63225878470707) (lf 95668786282536) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832803989) (lf 1004423677276291154) (lf 14832803989) (lf 14832803989)) (node (lf 16443662547) (lf 9002920925262728740900) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261038684137005076) (lf 10469269532) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1126002723126591642) (lf 136351925076026) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605909) (lf 114360350015526) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933496) (lf 7674728341350577111096) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319063) (lf 1008913531397734458) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 8855419053356566134862) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 111063962566726) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 990907373990936658) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468516) (lf 6715398552731947221016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1080987069898670224) (lf 1099000915631702052) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389533805) (lf 9002758786880050085908) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 954855485617012776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 107761535320076) (lf 14430134423) (lf 14430134423)) (node (lf 13724936103172250566740) (lf 9002920926362240368678) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550643867) (lf 878301994170105896) (lf 12550643867) (lf 12550643867)) (node (lf 12617973920) (lf 138552290541646) (lf 12617973920) (lf 12617973920)) (node (lf 139103322218715) (lf 11945787440) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 8560235109484052758588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830161) (lf 1135020368882270286) (lf 6509830161) (lf 6509830161)) (node (lf 5436432397) (lf 9298240000213807661152) (lf 5436432397) (lf 5436432397)) (node (lf 7852564517) (lf 13959528528) (lf 7852564517) (lf 7852564517)) (lf 3293461)))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1106053) (lf 1106053)) (node (lf 1315073083908046852) (lf 8855121781696298680336) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929432590) (lf 13959422032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781927) (lf 747674507178983436) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 12617859212) (lf 8855401009271242670104) (lf 12617859212) (lf 12617859212)) (node (lf 8043744303020015894674) (lf 1099000916571226162) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946281) (lf 8117504222524730900500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822122132367603810436) (lf 878294295977984016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639145) (lf 117659421818926) (lf 12416639145) (lf 12416639145)) (node (lf 136354475983000) (lf 115458653700116) (lf 136354475983000) (lf 136354475983000)) (node (lf 7986667575) (lf 936856480001851440) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 12214255651) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125358554259650) (lf 138555109113976) (lf 125358554259650) (lf 125358554259650)) (node (lf 1843423) (lf 134152364916786) (lf 1843423) (lf 1843423)) (node (lf 1139548161054572732) (lf 1044942872938086468) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3440943) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 116557896908816) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465225) (lf 1004393985764278284) (lf 5436465225) (lf 5436465225)) (node (lf 136905372803303) (lf 7674728317161321299980) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 130853629149326) (lf 131951865233436) (lf 130853629149326) (lf 130853629149326)) (node (lf 12544308438262509879316) (lf 909835982755938374) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507124957392) (lf 7305757420083579682852) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 13087473688) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 119858981978166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407790235) (lf 120957285662756) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872496543863466164280) (lf 990907372917112880) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117414157133615939732) (lf 16643981379) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583311200390) (lf 981902372551442504) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 942183) (lf 120958896275516) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 9003056054142271029322) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 7896161305839299887120) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192777) (lf 1004423673115541524) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742795) (lf 8560280119092047478796) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 11274879016) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 1099000918718709842) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315731) (lf 936838889694953508) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715631349909) (lf 878304192388087836) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685107357) (lf 14362001480) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605853) (lf 11140956198) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 909828287046959160) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 119859854393416) (lf 1269903) (lf 1269903)) (node (lf 6107521035) (lf 8265123246295321624660) (lf 6107521035) (lf 6107521035)) (node (lf 1990819) (lf 127556637229126) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 1098999263142969436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476787339) (lf 3490121) (lf 11476787339) (lf 11476787339)) (node (lf 127555698237604) (lf 102264782405656) (lf 127555698237604) (lf 127555698237604)) (node (lf 50033618231379) (lf 1004413778718703654) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 990873288056373268) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669491) (lf 1116985074618269736) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 115458116829196) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 7453367404769078444074) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 963877533915988008) (lf 12550627467) (lf 12550627467)) (node (lf 1507488) (lf 131955623329876) (lf 1507488) (lf 1507488)) (node (lf 139103053766813) (lf 13288128560) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 8117459212916736180292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813469) (lf 1135023667417153620) (lf 15100813469) (lf 15100813469)) (node (lf 7315628107) (lf 9932627988) (lf 7315628107) (lf 7315628107)) (node (lf 15638241445) (lf 14093746258) (lf 15638241445) (lf 15638241445)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1597573) (lf 1597573)) (node (lf 1315106069256880132) (lf 8855139796094808195088) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967751) (lf 14764703807) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528037642343) (lf 909804095509233676) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3154239495) (lf 3408215) (lf 3154239495) (lf 3154239495)) (node (lf 26941189349415) (lf 756690504137375772) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 122608163848252) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 9002956945263654748180) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954848893111279748) (lf 878304191582781456) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 136901614297257) (lf 138550143057966) (lf 136901614297257) (lf 136901614297257)) (node (lf 67626072694859) (lf 134150351650836) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130743) (lf 107759387836464) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 13087752250) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 1116992771199664182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1843297) (lf 111063023042616) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 9003002008747719229510) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 131951059927056) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412361) (lf 1004410478438940684) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506789388457) (lf 9002893890470824935436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389081661512728588) (lf 3162467) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 62125695688745) (lf 1116978477548503068) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416787) (lf 122608834936902) (lf 16443416787) (lf 16443416787)) (node (lf 8255348851) (lf 7748515306650433257508) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429905047) (lf 927848735823216664) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 138550679928886) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 93469628776486) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130805) (lf 120953527566384) (lf 16712130805) (lf 16712130805))) (node (node (lf 778273) (lf 927848737836482614) (lf 778273) (lf 778273)) (node (lf 44535120453701) (lf 1008926169741606984) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 108864805060676) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 945870278205522000) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 9150566924451595370512) (lf 57728185999397) (lf 57728185999397)) (node (lf 101553901350691461298454544) (lf 1099000914557960212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943819) (lf 1098955282677858316) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570453523) (lf 3178869) (lf 5570453523) (lf 5570453523)) (node (lf 1089971177395601554) (lf 119858042454056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 127550597431391) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 990882085223497764) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278484) (lf 981891931620196380) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139100906021021) (lf 16643981384) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389402717) (lf 103365502009386) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 7453367414664683094076) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826959) (lf 136352529055816) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212802) (lf 9150666041026793046100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315726437) (lf 115462277578826) (lf 7315726437) (lf 7315726437)) (lf 3375377))) (node (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 117657945423896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 1044957720237375526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449731119) (lf 7453367392674450538516) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046451145187346) (lf 3416479) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135801968418983) (lf 8855392010868080934952) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150809) (lf 134149814779916) (lf 14430150809) (lf 14430150809)) (node (lf 9298276040563618513108) (lf 9003001993354556440618) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 139103053717661) (lf 14764703792) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419804) (lf 8560199085085080240196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 1117010368419266646) (lf 1319057) (lf 1319057)) (node (lf 7315529797) (lf 14966620196) (lf 7315529797) (lf 7315529797)) (node (lf 1099005867796758692) (lf 134155183489116) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3326235)))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 8264898028930557345808) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405532717199) (lf 15571083368) (lf 131405532717199) (lf 131405532717199)) (node (lf 57731139051561) (lf 801717706734059532) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11745239183) (lf 3539287) (lf 11745239183) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 100066027552796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158341) (lf 945863680263340100) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225344864161882050265136) (lf 1044916484659019796) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3691192343) (lf 1008895936393117712) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 8265069182209072152622) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 97867541135396) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 990902974870536240) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 13826023502) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687883271) (lf 954876376337989704) (lf 56630687883271) (lf 56630687883271)) (node (lf 106390194929471084095471648) (lf 127555697705016) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 9002947967751213940810) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 837748700360425488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412305) (lf 1044912086343999500) (lf 53331750412305) (lf 53331750412305)) (node (lf 9150666052579048063144) (lf 909804097791148044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697059469) (lf 3178857) (lf 114908697059469) (lf 114908697059469)) (node (lf 1369155862660497448) (lf 9298113862040845713436) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 134704470319301) (lf 111057922941002) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255332435) (lf 7674755351953225105444) (lf 8255332435) (lf 8255332435))) (node (node (lf 1261025489527685140) (lf 1008913529116033048) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001260109995) (lf 117660227125306) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321755) (lf 103365233573926) (lf 6510321755) (lf 6510321755)) (node (lf 16712114409) (lf 134148204101680) (lf 16712114409) (lf 16712114409))) (node (node (lf 188431) (lf 107214866546746) (lf 188431) (lf 188431)) (node (lf 12101532530700077023300) (lf 8043735292514105196622) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1925351) (lf 120959433146436) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 1044949470007853136) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402149) (lf 9297861658262689251352) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353681) (lf 909817291058266148) (lf 132506252353681) (lf 132506252353681)) (node (lf 15772246187) (lf 8560027921910960783380) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 3342709) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 138549740404776) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 93467883945996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187077582389332) (lf 882796790993518630) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107389979) (lf 11274616867) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 119860592590926) (lf 516155) (lf 516155)) (node (lf 6241820701) (lf 114360618450986) (lf 6241820701) (lf 6241820701)) (node (lf 16846315707) (lf 909830486070214716) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830097) (lf 1008919579315667022) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 9298239994716249522262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852630117) (lf 134153975529546) (lf 7852630117) (lf 7852630117)) (lf 3490065))) (node (node (node (lf 15944059559941) (lf 3244369) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772115115) (lf 136349643374616) (lf 15772115115) (lf 15772115115)) (node (lf 133605092925651) (lf 990885382885965866) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194287) (lf 8560172037099036901396) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986675685277846) (lf 9298140890235679752232) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711950549) (lf 9932505108) (lf 16711950549) (lf 16711950549)) (node (lf 1135041812513980628) (lf 882806686598234160) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129237020685) (lf 13087653934) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 131956025983066) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520860) (lf 103366038880306) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852565098911132447113276) (lf 936856481880997956) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 1135026965952036954) (lf 319523) (lf 319523)) (node (lf 7315529741) (lf 1826864) (lf 7315529741) (lf 7315529741)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)) (lf 3473693))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 14966898758) (lf 1695823) (lf 1695823)) (node (lf 16040911047) (lf 7453223273088327909388) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537279629) (lf 3277139) (lf 10537279629) (lf 10537279629)) (node (lf 12684927117) (lf 1116976278525247512) (lf 12684927117) (lf 12684927117)) (node (lf 120410953375891) (lf 7248535600) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040714415) (lf 909808495837659156) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136297) (lf 11677532206) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159665344664) (lf 108861583835156) (lf 123159665344664) (lf 123159665344664)) (node (lf 8121147479) (lf 936852081955274800) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5704818693) (lf 138553498501216) (lf 5704818693) (lf 5704818693)) (node (lf 778331) (lf 120958225186866) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 8560280149878373056580) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 102264245534736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125265038) (lf 16376389748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 108807751488355205487820840) (lf 828739304498331660) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706439) (lf 3375457) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 107759388057668) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507124957392) (lf 936838887815643172) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 113261912113206) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 111061680865316) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 990906273405468720) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730829) (lf 15033983072) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 1008922871206674504) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101206689) (lf 111063291478076) (lf 15101206689) (lf 15101206689)) (node (lf 909375) (lf 990902975944425546) (lf 909375) (lf 909375)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 1080943082922901520) (lf 31338833174565) (lf 31338833174565)) (node (lf 7584096337) (lf 891794096455729172) (lf 7584096337) (lf 7584096337)) (node (lf 1925227) (lf 9002947933666353479692) (lf 1925227) (lf 1925227))) (node (node (lf 114359947894924) (lf 3285391) (lf 114359947894924) (lf 114359947894924)) (node (lf 11289920813158002606098) (lf 783718698971414568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443416773) (lf 1044950569250971730) (lf 16443416773) (lf 16443416773)) (node (lf 16443662515) (lf 7748569349845961801764) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 10469531676) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 115459861659686) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 8117450199120411656248) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 6107553867) (lf 9150566958536455831630) (lf 6107553867) (lf 6107553867)) (node (lf 1925315) (lf 114362497499206) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 9003002015344788996178) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3342663) (lf 10403029131) (lf 10403029131)) (node (lf 127554691580068) (lf 7600842268271616311320) (lf 127554691580068) (lf 127554691580068)) (node (lf 1080987069898670224) (lf 1004400584578973734) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13429788193594314408036) (lf 882786895388868628) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161436819) (lf 3449251) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 981877083783888936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650887) (lf 108861046964236) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028083) (lf 9002947947960004640806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698127515) (lf 107213658587176) (lf 14698127515) (lf 14698127515)) (node (lf 1540280) (lf 117661971955796) (lf 1540280) (lf 1540280)) (node (lf 123709890977949) (lf 12348489776) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 990895279363031100) (lf 2072701) (lf 2072701))) (node (node (lf 10805813401) (lf 1008922875703066708) (lf 10805813401) (lf 10805813401)) (node (lf 6241738821) (lf 9298276037806919712880) (lf 6241738821) (lf 6241738821)) (node (lf 6778560549) (lf 134154378182736) (lf 6778560549) (lf 6778560549)) (lf 3326229)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 1315106069458231330) (lf 85771570872336) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114912858300615) (lf 14966980688) (lf 114912858300615) (lf 114912858300615)) (node (lf 15503777959) (lf 801717702841729036) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973575) (lf 3424597) (lf 1140973575) (lf 1140973575)) (node (lf 103365502861452) (lf 8855446045267516456984) (lf 103365502861452) (lf 103365502861452)) (node (lf 8929188018558074372242) (lf 882808887433527356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 8560226080294565445652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954848893111279762) (lf 9663963152) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416639129) (lf 123156980039726) (lf 12416639129) (lf 12416639129)) (node (lf 136354475966616) (lf 120956211920916) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712130803) (lf 945863679390810160) (lf 16712130803) (lf 16712130803))) (node (node (lf 86322065875085) (lf 12215148598) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 7600896327959819272246) (lf 116561454579844) (lf 116561454579844)) (node (lf 1827035) (lf 103366441533496) (lf 1827035) (lf 1827035)) (node (lf 139104999932092) (lf 9003056050843736145988) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 117657408552976) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223439) (lf 1004396184787566604) (lf 6510223439) (lf 6510223439)) (node (lf 132506789404841) (lf 8117450174931155845132) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 26939175854093) (lf 3490145) (lf 26939175854093) (lf 26939175854093)) (node (lf 130853629116558) (lf 136349911810076) (lf 130853629116558) (lf 130853629116558)) (node (lf 12544308438262509764628) (lf 945864779774967878) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175136976) (lf 7674692301558441803812) (lf 16175136976) (lf 16175136976))) (node (node (lf 14429642899) (lf 878301993096364056) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 127554355527716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259417144) (lf 115455969345584) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 1080981565829988424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 942187) (lf 127555966140476) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 1098989367538319434) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 9298122862643030704144) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750363153) (lf 1044916484390510612) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315742763) (lf 990868891083964428) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 113260972589096) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 1044956066809110620) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 9002947946860493013028) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805780629) (lf 107212853280796) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 14630469704) (lf 16980091067) (lf 16980091067)) (node (lf 6510321749) (lf 134151559610406) (lf 6510321749) (lf 6510321749)) (node (lf 8389615675) (lf 936849884811231288) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 123156241842248) (lf 1826971) (lf 1826971)) (node (lf 58829979607051) (lf 9298140914424935563348) (lf 58829979607051) (lf 58829979607051)) (node (lf 1597603) (lf 13288439878) (lf 1597603) (lf 1597603)) (lf 3293443))) (node (node (node (lf 13624270987) (lf 3539273) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 10201137176) (lf 1400875) (lf 1400875)) (node (lf 63227757764691) (lf 1004417077253636134) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584210991) (lf 81371108605972) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944596496389) (lf 3219847) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107859607) (lf 1134999473396187176) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 120955675049996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 8117450191423830261802) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 136353669906516) (lf 1597507) (lf 1597507)) (node (lf 139103322218709) (lf 13556596784) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366077) (lf 9002902928456405270596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805780625) (lf 981902379597906006) (lf 10805780625) (lf 10805780625)) (node (lf 6241738765) (lf 9932890132) (lf 6241738765) (lf 6241738765)) (node (lf 16443547845) (lf 134154512400466) (lf 16443547845) (lf 16443547845)) (lf 3473689)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 11342749829) (lf 92368640737296) (lf 11342749829) (lf 11342749829)) (node (lf 114912858267791) (lf 14764728412) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500754985) (lf 936825693676109836) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301985295) (lf 3424599) (lf 5301985295) (lf 5301985295)) (node (lf 61026184060971) (lf 7822176177757792567324) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132995625029) (lf 891820484734795844) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722499121) (lf 8560280123490093989908) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 107212047974416) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 927837185985019950) (lf 136901614297241) (lf 136901614297241)) (node (lf 67626072629275) (lf 91270471270436) (lf 67626072629275) (lf 67626072629275)) (node (lf 16577880279) (lf 1098986069003108400) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730843) (lf 1335368) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695248) (lf 114361557975096) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056879) (lf 7748569370736682729546) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 136349106503696) (lf 127005875298439) (lf 127005875298439)) (node (lf 62127843434569) (lf 1004413776973873164) (lf 62127843434569) (lf 62127843434569)) (node (lf 136904835899561) (lf 7674755338759085572108) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849072140) (lf 3260771) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 8043708243428550230044) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916693) (lf 1004417079669555274) (lf 14295916693) (lf 14295916693)) (node (lf 7852679251) (lf 8117450188125295378468) (lf 7852679251) (lf 7852679251))) (node (node (lf 7896026202252887867526) (lf 963859940656201752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 12482838586) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 11140464678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 1098999263142838320) (lf 16712130793) (lf 16712130793))) (node (node (lf 221207) (lf 963877534855512118) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 1080983764853276744) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 111063828348996) (lf 1990885) (lf 1990885)) (node (lf 137455464202462) (lf 8560280156475442823248) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 891803995751956615) (lf 3178821) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 57728186064937) (lf 8855446040869469945872) (lf 57728186064937) (lf 57728186064937)) (node (lf 132506252353743) (lf 1004393987374891044) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943787) (lf 738671705970737172) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3228021) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 123156577386536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 81373255860236) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 9003001990056021557284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 16912449608) (lf 1548445) (lf 1548445)) (node (lf 6510321693) (lf 107763548586026) (lf 6510321693) (lf 6510321693)) (node (lf 16980599003) (lf 8117450201319434911804) (lf 16980599003) (lf 16980599003))) (node (node (lf 999887088542466190) (lf 138551552344136) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 981897982089117834) (lf 8855419057754612645974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852597349) (lf 120959835799626) (lf 7852597349) (lf 7852597349)) (lf 3408145))) (node (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 119856968712216) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 122606687453222) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194347) (lf 7674728321559367811092) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981044251920580612) (lf 3441021) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 9150539916047970631720) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950551) (lf 90169885884436) (lf 16711950551) (lf 16711950551)) (node (lf 1135043461982863588) (lf 882803388063301680) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944730714125) (lf 11677319203) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 1135030266232520916) (lf 15570108464) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419772) (lf 909834884116725828) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15100813457) (lf 1135024766928781398) (lf 15100813457) (lf 15100813457)) (node (lf 5436383245) (lf 11140849702) (lf 5436383245) (lf 5436383245)) (node (lf 7047274567) (lf 15570141288) (lf 7047274567) (lf 7047274567)) (lf 3375389)))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8855193839290336739344) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 884831) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528037642313) (lf 7231952416195958210572) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892722831) (lf 3359067) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 102265050841116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1004418178778546244) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991998988336) (lf 9003056024455457079316) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 5838675991) (lf 5838675991)) (node (lf 136901614182553) (lf 8855419035764380090414) (lf 136901614182553) (lf 136901614182553)) (node (lf 138003542139091) (lf 101166076067876) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 1044946171204288560) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719763613) (lf 14228676692) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217821735768226848834) (lf 963883575726948424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12987084341976450596896) (lf 12348915768) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007711) (lf 8117513259410799607882) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 927820693310603280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434513) (lf 76973062479884) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080992019110461608) (lf 9002920912068589207564) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114909770817677) (lf 3211625) (lf 114909770817677) (lf 114909770817677)) (node (lf 11216124826914795094032) (lf 8043744272225569259548) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112149942421) (lf 122609103372362) (lf 117112149942421) (lf 117112149942421)) (node (lf 7718199347) (lf 7748542328248197529636) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330428900450345598996) (lf 1080971123154092056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126003273486450858) (lf 119859250413626) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057755) (lf 107763280150566) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 846774593728774194) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778263) (lf 927848738104918074) (lf 778263) (lf 778263)) (node (lf 1477224663142154308) (lf 8043744299713359953998) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 9003056057440805912656) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 5033271307) (lf 3342661) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (node (lf 131956429430990) (lf 990882084351082532) (lf 131956429430990) (lf 131956429430990)) (node (lf 1126030764498567338) (lf 738671709997269012) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 819747495990444072) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 9395634188) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681428) (lf 7748515307749944885286) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85232590957988797898440714) (lf 11275624488) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516151) (lf 123159127523406) (lf 516151) (lf 516151)) (node (lf 68725718556701) (lf 120957688315946) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 7748569363040101335100) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830173) (lf 1080977171206242382) (lf 6509830173) (lf 6509830173)) (node (lf 5436432453) (lf 9298167939321234718810) (lf 5436432453) (lf 5436432453)) (node (lf 7315693637) (lf 115462680232016) (lf 7315693637) (lf 7315693637)) (lf 3522833))) (node (node (node (lf 1946296333) (lf 3342673) (lf 1946296333) (lf 1946296333)) (node (lf 8633913991695749628042) (lf 138548666662936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 122606955888682) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943823) (lf 882786898073387028) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986675685179542) (lf 8855446054063609479208) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101239449) (lf 97866467393556) (lf 15101239449) (lf 15101239449)) (node (lf 1135043461982748884) (lf 891813885987192880) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 51131384569877) (lf 878301994572759086) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 136354072559706) (lf 1728707) (lf 1728707)) (node (lf 1135028616763703452) (lf 107764085456946) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792886373586534460) (lf 9002947964452679057476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 7315628101) (lf 12348809272) (lf 7315628101) (lf 7315628101)) (node (lf 16040927463) (lf 7453151215494289850380) (lf 16040927463) (lf 16040927463)) (lf 3490077))))) (node (node (node (node (node (lf 155659) (lf 3473695) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 8043465042451602014224) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 13556768842) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911015) (lf 7674584201973245181964) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3293523) (lf 10537246853) (lf 10537246853)) (node (lf 12617859236) (lf 1134990677303164952) (lf 12617859236) (lf 12617859236)) (node (lf 133605092909203) (lf 14966161456) (lf 133605092909203) (lf 133605092909203)) (node (lf 8855513644349823500462) (lf 9002920916466635718676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670533) (lf 3539327) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867253227672) (lf 111060607123476) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8121147447) (lf 891820483057057840) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 1116999921649516590) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 136355548954736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778327) (lf 127555295051826) (lf 778327) (lf 778327)) (node (lf 139105000128732) (lf 990899677409542212) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 9664266256) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 1004384090159480844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 108807456308923179341512744) (lf 7305793435686459179020) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892968591) (lf 3408225) (lf 13892968591) (lf 13892968591)) (node (lf 96218677297294) (lf 119857237147676) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135043605) (lf 122608700719172) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175186152) (lf 1044925280483147812) (lf 16175186152) (lf 16175186152))) (node (node (lf 12282175639) (lf 10939990040) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 116560447045686) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 114360215797796) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 114356457701424) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6936696433977169445004) (lf 16107724912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 1080980466318344264) (lf 118211393151111) (lf 118211393151111)) (node (lf 1013431976714698912) (lf 114361826410556) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 115457138689183988937637950) (lf 9003002010946742485066) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 1134986279256653840) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223377) (lf 1004413777510744084) (lf 6510223377) (lf 6510223377)) (node (lf 7449976939) (lf 8117513225325939146764) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 100066832859176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14295802005) (lf 115455969452114) (lf 14295802005) (lf 14295802005)) (node (lf 16577880275) (lf 8117504231320823922724) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893333) (lf 13087506460) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 13825065032) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369947) (lf 120957419880486) (lf 8389369947) (lf 8389369947)) (node (lf 8389615731) (lf 882806689282687032) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826977) (lf 113262784528456) (lf 1826977) (lf 1826977)) (node (lf 7181295691) (lf 9298140911126400680014) (lf 7181295691) (lf 7181295691)) (node (lf 1925283) (lf 115462009143366) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 1044956067077619804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 3424585) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468516) (lf 8264925054926368129048) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131956429430928) (lf 1004403883113906214) (lf 131956429430928) (lf 131956429430928)) (node (lf 1957999) (lf 936830091722620948) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1008898681950765096) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 111060070252556) (lf 14430036119) (lf 14430036119)) (node (lf 136905641320661) (lf 9002956955159259398182) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550627475) (lf 927848736896958504) (lf 12550627475) (lf 12550627475)) (node (lf 12617973920) (lf 119860995244116) (lf 12617973920) (lf 12617973920)) (node (lf 139103053766869) (lf 12616958000) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084845) (lf 9003056046445689634876) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805813393) (lf 1008922877850550356) (lf 10805813393) (lf 10805813393)) (node (lf 7315480645) (lf 9396019212) (lf 7315480645) (lf 7315480645)) (node (lf 16443580645) (lf 120960372670546) (lf 16443580645) (lf 16443580645)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 702640711539064848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967755) (lf 14093639762) (lf 131405666967755) (lf 131405666967755)) (node (lf 9076870068535266164902) (lf 828739301008605196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3490133) (lf 3154255887) (lf 3154255887)) (node (lf 12617810060) (lf 6420223628153316507676) (lf 12617810060) (lf 12617810060)) (node (lf 8929206032956583854226) (lf 891816086688284732) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926084186217) (lf 936830093601931284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 954846693886673028) (lf 9664225296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622839) (lf 131953073193006) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 127553281785876) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 990899676335603760) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 12214362166) (lf 121506572230805) (lf 121506572230805)) (node (lf 125357547602052) (lf 963870381587365942) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827031) (lf 107764488110136) (lf 1827031) (lf 1827031)) (node (lf 139104597278908) (lf 1098986069003436100) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 119856431841296) (lf 127004935774343) (lf 127004935774343)) (node (lf 7583965263) (lf 122604942131212) (lf 7583965263) (lf 7583965263)) (node (lf 136904835915945) (lf 8560172032700990390284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44533509398541) (lf 3514795) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071952929991475342) (lf 138548935098396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832804051) (lf 1044943972181205062) (lf 14832804051) (lf 14832804051)) (node (lf 1990771) (lf 8560136017098110894116) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 131953610063926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191345281055680184474) (lf 11006738468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710125199416) (lf 1098993765584617520) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 270363) (lf 878304194132918326) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 1117010363385823304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 12617351228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 8117513262709334491216) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061861) (lf 8265123208911926280208) (lf 31339370061861) (lf 31339370061861)) (node (lf 62127843385361) (lf 81371108990996) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449960491) (lf 9003001976861882023948) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422773267) (lf 3506545) (lf 3422773267) (lf 3422773267)) (node (lf 837769598262853778) (lf 116559507521576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 120953527591004) (lf 134705007206549) (lf 134705007206549)) (node (lf 16309182643) (lf 8117513238520078680100) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416393365) (lf 927848736091652124) (lf 12416393365) (lf 12416393365)) (node (lf 12685107357) (lf 15033172040) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057749) (lf 11408900138) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 8560280143281303289912) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 123158389325896) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 8855446078252865290324) (lf 129207314800843) (lf 129207314800843)) (node (lf 8929278100447367282850) (lf 134153707094086) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408135))) (node (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 58827831894059) (lf 113259898847256) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 1004418176765280294) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449927759) (lf 1098959680723877908) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 8265069178910537269288) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 127552744914956) (lf 15101255893) (lf 15101255893)) (node (lf 136905641205973) (lf 9002920928561263624234) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698373275) (lf 1008913530189774888) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 138552693194836) (lf 565315) (lf 565315)) (node (lf 123709890928797) (lf 13959299120) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329235005) (lf 7674755369545411149892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319065) (lf 1008923977362178134) (lf 1319065) (lf 1319065)) (node (lf 7315480589) (lf 14966489108) (lf 7315480589) (lf 7315480589)) (node (lf 16443547813) (lf 127558113624156) (lf 16443547813) (lf 16443547813)) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 756683907067609104) (lf 15369314469) (lf 15369314469)) (node (lf 131405532717255) (lf 14967079004) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528037642341) (lf 990868890009862156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731956875) (lf 3473751) (lf 9731956875) (lf 9731956875)) (node (lf 26941189316623) (lf 9297915703657241051164) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045651) (lf 909834883244310596) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129454063665) (lf 990873289130475540) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910035) (lf 927831143100301328) (lf 1677910035) (lf 1677910035)) (node (lf 12416524441) (lf 1008901980485648430) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 93469494558756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 936859778536783920) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 1597512) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 9150666024534118629430) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600452128) (lf 115461069619256) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056863) (lf 8117504252211544850506) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3162419) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 138548129792016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523123217) (lf 990868890211549196) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905372803241) (lf 7748542315054057996300) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389090458612408334) (lf 3309923) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 62125695639569) (lf 8043735265026314502172) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785989) (lf 1004423676739420234) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679219) (lf 882795694166409252) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 963877532842246168) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 97867675353126) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 127550597431344) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221199) (lf 981891933365026870) (lf 221199) (lf 221199)) (node (lf 57729796874311) (lf 1117012562409111624) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 114362363281476) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 990906274479308880) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 10920940896786848227364) (lf 85772107743256) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 123709085573265) (lf 1004410480049553444) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846250187) (lf 7231862348601457147924) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403094675) (lf 3277173) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 131952670539816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 90169349013516) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867109) (lf 1044925280752042020) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 3959660571) (lf 3959660571)) (node (lf 2072765) (lf 116562057658446) (lf 2072765) (lf 2072765)) (node (lf 68725987057693) (lf 108863060230186) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 882808888305942588) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 963883583041880142) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 9150566962934502342742) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047258181) (lf 127556905664586) (lf 7047258181) (lf 7047258181)) (lf 3440913))) (node (node (node (lf 15944059559947) (lf 3490127) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452171) (lf 123155503644696) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 1099000915765919782) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194343) (lf 7748515297854340235284) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046450943836164) (lf 3473789) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 828762948696850582) (lf 8265123222106065813544) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101255833) (lf 91269397528596) (lf 15101255833) (lf 15101255833)) (node (lf 1135043461982863572) (lf 945853783786012720) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 18143888187405) (lf 11678277678) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 138552827412566) (lf 1614019) (lf 1614019)) (node (lf 1008927827197329564) (lf 884784) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658288700) (lf 9002920942854914785348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1843361) (lf 1008926176385433690) (lf 1843361) (lf 1843361)) (node (lf 7315628113) (lf 14966636582) (lf 7315628113) (lf 7315628113)) (node (lf 7047274535) (lf 134155988795496) (lf 7047274535) (lf 7047274535)) (lf 3391773)))) (node (node (node (node (lf 1597579) (lf 3457321) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 95667175669776) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297862) (lf 1826924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528037642281) (lf 7453313345080875483148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222795) (lf 3391835) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 10469572636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 990899676537126980) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991730552880) (lf 7305676355290286866468) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5838659591) (lf 1080953530431176720) (lf 5838659591) (lf 5838659591)) (node (lf 1116994424628641944) (lf 8855446057362144362542) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 138003542139083) (lf 103365099356196) (lf 138003542139083) (lf 138003542139083)) (node (lf 9150697582724241866934) (lf 111057922768944) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 981897974504865864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 134152767569976) (lf 15101305041) (lf 15101305041)) (node (lf 974959) (lf 945866979670638666) (lf 974959) (lf 974959)))) (node (node (node (lf 882795696851353733) (lf 3359031) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8486322024707295297670) (lf 963849490866438160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223433) (lf 122604942622732) (lf 6510223433) (lf 6510223433)) (node (lf 1117020816129425576) (lf 7748569336651822268428) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 87970662170764) (lf 3178861) (lf 87970662170764) (lf 87970662170764)) (node (lf 1369155862660448272) (lf 9298140883638609985564) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14832804037) (lf 1099000918181838922) (lf 14832804037) (lf 14832804037)) (node (lf 16577896691) (lf 8117477209723059650596) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038683667218452) (lf 1135014318682636312) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126003273486450842) (lf 123157785346106) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555816989) (lf 108862791794726) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114361) (lf 9003001997752602951730) (lf 16712114361) (lf 16712114361))) (node (node (lf 86441664369572614215221262) (lf 963877535123947578) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857751474246) (lf 9298122896727891165262) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1892547) (lf 13154222148) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 1098992666073202768) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 5033385995) (lf 3162439) (lf 5033385995) (lf 5033385995)) (node (lf 128105521160357) (lf 756688305114120216) (lf 128105521160357) (lf 128105521160357)) (node (lf 123159329751184) (lf 1044925280483532836) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584194667) (lf 7231871355800711905300) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 837761894499958824) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134471) (lf 101164465455116) (lf 14430134471) (lf 14430134471)) (node (lf 13724918087124272316500) (lf 8117450189224807006246) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537361555) (lf 11274838056) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 8389369885) (lf 127554758180906) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 8117504244514963456060) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214797329) (lf 1080977173353726030) (lf 2214797329) (lf 2214797329)) (node (lf 6241787979) (lf 9150666044325327929434) (lf 6241787979) (lf 6241787979)) (node (lf 7315693605) (lf 120960238452816) (lf 7315693605) (lf 7315693605)) (lf 3178773))) (node (node (node (lf 9731940491) (lf 3162451) (lf 9731940491) (lf 9731940491)) (node (lf 12684976293) (lf 819738699897421848) (lf 12684976293) (lf 12684976293)) (node (lf 133605361361107) (lf 122609103093808) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943791) (lf 9002893894868871446548) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 9298167911833444024360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711852185) (lf 101165002326036) (lf 16711852185) (lf 16711852185)) (node (lf 2023543) (lf 909828284765110320) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 878304193596047406) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 1135030266232471708) (lf 108863597101106) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067245789) (lf 8117513256112264724548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 6241689613) (lf 13154115652) (lf 6241689613) (lf 6241689613)) (node (lf 16577798375) (lf 7674512144379207122956) (lf 16577798375) (lf 16577798375)) (lf 3522845))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8264825971336519286800) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 14966931530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781959) (lf 8560027917512914272268) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3342675) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11409850508) (lf 8043708241229526974488) (lf 11409850508) (lf 11409850508)) (node (lf 8929206034056162730178) (lf 122607492759602) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 7748569341049868779540) (lf 1974385) (lf 1974385))) (node (node (lf 702645114753925252) (lf 878285499884830736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279021593) (lf 116559910174766) (lf 66524279021593) (lf 66524279021593)) (node (lf 136353804877976) (lf 114359142055956) (lf 136353804877976) (lf 136353804877976)) (node (lf 7986798679) (lf 909834881834975280) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663780156267462668) (lf 1135014320159031342) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377182341) (lf 138554572243056) (lf 125908377182341) (lf 125908377182341)) (node (lf 778319) (lf 11946262578) (lf 778319) (lf 778319)) (node (lf 139105000128700) (lf 9003002007648207601732) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 113259361976336) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 738667311078342668) (lf 1712209) (lf 1712209)) (node (lf 108807751456828358694338600) (lf 7453367388276404027404) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130853629149350) (lf 123155772080156) (lf 130853629149350) (lf 130853629149350)) (node (lf 12544308438262509879364) (lf 1099000917779185732) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175186128) (lf 7231970443788607258660) (lf 16175186128) (lf 16175186128))) (node (node (lf 14429659287) (lf 10201096216) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949019) (lf 117659958689846) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855771) (lf 115459727441956) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515448) (lf 1098992666072973360) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117288054694580748428) (lf 16643981347) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 1117009263874179144) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 942181) (lf 115461338054716) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 1044946171472969802) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9666409167489918418951) (lf 3359035) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 31339370061863) (lf 8265069165716397735952) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965201) (lf 990873288258060308) (lf 7583965201) (lf 7583965201)) (node (lf 8255283307) (lf 945832894810177548) (lf 8255283307) (lf 8255283307))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 102265856147496) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416725) (lf 122609640243282) (lf 16443416725) (lf 16443416725)) (node (lf 16577880243) (lf 8560226089090658467876) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393367) (lf 878301993364799516) (lf 12416393367) (lf 12416393367)) (node (lf 1548475) (lf 14227767368) (lf 1548475) (lf 1548475)) (node (lf 6241869853) (lf 127554489745446) (lf 6241869853) (lf 6241869853)) (node (lf 8389615723) (lf 8117477220718175928376) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269911) (lf 117660831105096) (lf 1269911) (lf 1269911)) (node (lf 7181393995) (lf 8855446074954330406990) (lf 7181393995) (lf 7181393995)) (node (lf 1990851) (lf 120959567364166) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 9003056064037875679324) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13624254603) (lf 3457353) (lf 13624254603) (lf 13624254603)) (node (lf 127555698237606) (lf 100065759117336) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 1004410480183771174) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 945837291111579668) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1080956277062434856) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 114358605185036) (lf 16577650839) (lf 16577650839)) (node (lf 139104664576213) (lf 9003001991155533185062) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698111123) (lf 954870334661230632) (lf 14698111123) (lf 14698111123)) (node (lf 1540256) (lf 123159530176596) (lf 1540256) (lf 1540256)) (node (lf 121510733455517) (lf 13153894448) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558125) (lf 7453376426261984362564) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319069) (lf 1080980471888609364) (lf 1319069) (lf 1319069)) (node (lf 5033730061) (lf 14966423564) (lf 5033730061) (lf 5033730061)) (node (lf 15638241477) (lf 127557442535506) (lf 15638241477) (lf 15638241477)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 7895909104260166680592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 14966997074) (lf 114912858300559) (lf 114912858300559)) (node (lf 1908841) (lf 882782497342357516) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3359063) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 92369446043676) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1044938474623066172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129722695761) (lf 8117513229723985657876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954848892909928580) (lf 13087408144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107875993) (lf 136351119769646) (lf 101717107875993) (lf 101717107875993)) (node (lf 51133398278219) (lf 9932996628) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 1044942872669356080) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186381) (lf 13087719478) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276495052932) (lf 1080963973643829302) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827023) (lf 108863999754296) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 8560280150977884684358) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465169) (lf 1004406080392364044) (lf 5436465169) (lf 5436465169)) (node (lf 136905372803301) (lf 882782500026875916) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035244966473436872716) (lf 3539297) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 26941189333009) (lf 963856087936204828) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295916741) (lf 108858899685446) (lf 14295916741) (lf 14295916741)) (node (lf 7986913395) (lf 7453367401470543560740) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 107212584845336) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 136351656640566) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 134151425392676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 1044956066809086000) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270359) (lf 107214598111286) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 1135024762163740744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 134153036005436) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 8560235120479169036368) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128485) (lf 8855419019271705673744) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 122605479493652) (lf 62128917192721) (lf 62128917192721)) (node (lf 7181262891) (lf 1044912086612508684) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570256915) (lf 3539313) (lf 5570256915) (lf 5570256915)) (node (lf 1089973376620322978) (lf 117659019165736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 1099000919389798492) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 8560280132286187012132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416458905) (lf 963877533110681628) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 16107044936) (lf 16980091067) (lf 16980091067)) (node (lf 53332555767837) (lf 101166478721066) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 990893080339775544) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826967) (lf 131954482479176) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 9298167936022699835476) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876069) (lf 114362765934666) (lf 1876069) (lf 1876069)) (lf 3457287))) (node (node (node (lf 13624369291) (lf 3408207) (lf 13624369291) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 116558433779736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 1004423674323501094) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449927727) (lf 8560136008302017871892) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182728842672787832836) (lf 3391869) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 8855364989270316662824) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868629) (lf 9396125708) (lf 16711868629) (lf 16711868629)) (node (lf 139104664461525) (lf 8117504234619358806058) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8043618171440365453450) (lf 1080971124227833896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 139103322218653) (lf 14093533232) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 8117477227315245695044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813465) (lf 1080981571400237142) (lf 15100813465) (lf 15100813465)) (node (lf 6241787973) (lf 11006631972) (lf 6241787973) (lf 6241787973)) (node (lf 15369543845) (lf 14764834908) (lf 15369543845) (lf 15369543845)) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 7600815242275805528080) (lf 15369281669) (lf 15369281669)) (node (lf 113813078204559) (lf 15570108511) (lf 113813078204559) (lf 113813078204559)) (node (lf 66527500738601) (lf 76973062094860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731956871) (lf 3490135) (lf 9731956871) (lf 9731956871)) (node (lf 61026184060967) (lf 95667980976156) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995624981) (lf 1004413780731969604) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225898279995991999184976) (lf 9003001981259928535060) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1677910023) (lf 963877532305375248) (lf 1677910023) (lf 1677910023)) (node (lf 16711622825) (lf 1080959575597318190) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 11006246948) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 945866977925742640) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638221) (lf 13825761358) (lf 103914654638221) (lf 103914654638221)) (node (lf 47833655336967) (lf 8265123232001670463546) (lf 47833655336967) (lf 47833655336967)) (node (lf 12987084341976450695200) (lf 120958627840056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 936859780415881290) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 7896026197850478526480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192783) (lf 1004423672578670604) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465828) (lf 8117477196528920117260) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10035389090458612408332) (lf 3342691) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1369121227842846736) (lf 8265096193911231774748) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 134705007206611) (lf 1044946171204460618) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896979) (lf 9002893903664964468772) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759301653) (lf 981891931351760920) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393259) (lf 116560715481146) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 101166210285606) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130745) (lf 1099005860212703280) (lf 16712130745) (lf 16712130745))) (node (node (lf 778267) (lf 1135014320695902262) (lf 778267) (lf 778267)) (node (lf 57729796874309) (lf 1080987063388209224) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 115461874925636) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 9003002014245277368400) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006739467) (lf 3260741) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335525) (lf 702645109585575960) (lf 101716168335525) (lf 101716168335525)) (node (lf 132505178595473) (lf 891802892548751396) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846250155) (lf 7674584206371291693076) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3309941) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 136350717116456) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 91268860657676) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867093) (lf 1098968476817391652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 878297596123529256) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 117661569302606) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 111062083518506) (lf 8389369941) (lf 8389369941)) (node (lf 16846315739) (lf 8117477222917199183932) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214830105) (lf 1008919577168183374) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 9150666042126304673878) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7047258149) (lf 13556875338) (lf 7047258149) (lf 7047258149)) (lf 3457297))) (node (node (node (lf 1946263563) (lf 3539279) (lf 1946263563) (lf 1946263563)) (node (lf 15772016811) (lf 131951596797976) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 882798991828877354) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 8117450179329202356244) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046451145187332) (lf 3506557) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107986675685277862) (lf 8855419032465845207080) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711868569) (lf 93468420816916) (lf 16711868569) (lf 16711868569)) (node (lf 1117027414004498644) (lf 97863783039024) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537050976269) (lf 11677491246) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 123159932829786) (lf 1630403) (lf 1630403)) (node (lf 9298167940976811344028) (lf 16375513136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672121417788) (lf 8117504248913009967172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 303139) (lf 1080983770423492698) (lf 303139) (lf 303139)) (node (lf 6241787917) (lf 14966669354) (lf 6241787917) (lf 6241787917)) (node (lf 7449927719) (lf 16375513196) (lf 7449927719) (lf 7449927719)) (lf 3440925)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 56628003266567) (lf 783705504831881232) (lf 56628003266567) (lf 56628003266567)) (node (lf 8191291231262545068174) (lf 16375513151) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129453998121) (lf 7674674273965792755724) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706443) (lf 3490139) (lf 13892706443) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 113260167282716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 1004423676336767044) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279994892218925104) (lf 7674611236765148987428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 107763145932836) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 1098989367538040880) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 14631329882) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 1008919572671742024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101304993) (lf 107764756545596) (lf 15101304993) (lf 15101304993)) (node (lf 974943) (lf 9002956974950468698186) (lf 974943) (lf 974943)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 981863889644355600) (lf 1384489) (lf 1384489)) (node (lf 7583965257) (lf 1099000914021089292) (lf 7583965257) (lf 7583965257)) (node (lf 1117024664621465768) (lf 8117504218126684389388) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 936836693155233932) (lf 3244397) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 122609506025552) (lf 16443482325) (lf 16443482325)) (node (lf 16846332147) (lf 909817291930681380) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261038684137005078) (lf 878294296783290396) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1126003273486385306) (lf 131953878499386) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6241869909) (lf 111061815083046) (lf 6241869909) (lf 6241869909)) (node (lf 16712016057) (lf 7453367412465659838520) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319067) (lf 981891933633462330) (lf 1319067) (lf 1319067)) (node (lf 1477237857751474244) (lf 8265123242996786741326) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1892515) (lf 134153572876356) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 8560280157574954451026) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 5033517067) (lf 3211591) (lf 5033517067) (lf 5033517067)) (node (lf 101166412513444) (lf 95667712540696) (lf 101166412513444) (lf 101166412513444)) (node (lf 131955422773392) (lf 90167202013220) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727060930661) (lf 7748380189865518874644) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258007) (lf 927833887450136616) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577650899) (lf 103363488743436) (lf 16577650899) (lf 16577650899)) (node (lf 13724936101522781798484) (lf 9002893904764476096550) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361547) (lf 13087604776) (lf 10537361547) (lf 10537361547)) (node (lf 12685090977) (lf 136353267253326) (lf 12685090977) (lf 12685090977)) (node (lf 123709890978005) (lf 11409391658) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 9002947960054632546364) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830169) (lf 1117005970372755534) (lf 6509830169) (lf 6509830169)) (node (lf 7315529803) (lf 9298239996915272777818) (lf 7315529803) (lf 7315529803)) (node (lf 7852564549) (lf 127557308317776) (lf 7852564549) (lf 7852564549)) (lf 3277077))) (node (node (node (lf 10537246859) (lf 3195219) (lf 10537246859) (lf 10537246859)) (node (lf 11476967565) (lf 8855256894083166552088) (lf 11476967565) (lf 11476967565)) (node (lf 120410819158163) (lf 122610311200816) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911055) (lf 7748542319452104507412) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 103364025614356) (lf 16711950489) (lf 16711950489)) (node (lf 8121147507) (lf 990893079265738800) (lf 8121147507) (lf 8121147507))) (node (node (lf 85835946946058649289785356) (lf 107214061240366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5704851525) (lf 131956428636256) (lf 5704851525) (lf 5704851525)) (node (lf 1826911) (lf 111062620389426) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 945863681135755332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351843) (lf 5756068777307456864272) (lf 1351843) (lf 1351843)) (node (lf 7315431437) (lf 14966882372) (lf 7315431437) (lf 7315431437)) (node (lf 15638257863) (lf 7231862344203410636812) (lf 15638257863) (lf 15638257863)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p33717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d02899c5e50de544c60768b6aa25f030402482388feb16042cb88a511e21fd41ac8155205606140448073017944b646886dca25704ec894c8a70fd3238c3f45127846a08ec30282a8a24b0abc15a8b0f170a448e33c82a8900320040de5121805a0e1231cc5e50c72447e2dd86f2912f210c45688969083238c420511d8092074a88dc6790d4944660f580c0a22f08d411b80090b5e086272ec6dd070a216446b4ca79cba329a88ac4c10215444e0f68366a2231f8446b510f8c1218043a0510d80a2182c1d7510b81420274011438586da0e1276dc5bd002e08e272fc711024a0be272ece5d1cbe129476d4e5d893a126472e51098132405a883c1550305441624e8f7ca207076c45781830ffb21443fe510182b21d342348514a1ff07ac0a8459b8b02166a87ec58d0b12140287dc6010c7943e633a86730b9943de09282f4a1eb229c470c8e311c143ce3008638a16b0f941ff8e3a9dcb3a5c7c3849b1f853b7e3d387849cc30db401680f3216a0e12653ce611dca126c76f4c5198a2332424d8ca69e5b3c4c736849b1e5943c61bc86590b9943be0df81c702a143b632580590b5a09bc45b8825909e2092875c1c5039e0542874c58d0b121412873c58b0b1a121a872c6090c0a1eca161c1fd0585438e3aa833c89170dec24550e186ee17fc1d54f6b9ed63dd42028f7aa1bf08043008236a1bb023414e50db8eaa0cfa86cc5d50c4d435e15390d58d0219f42e650d183f6016413850a5970a2dec8528b889c6f38dc8688e2b07ca392a868ce3721a20f8c71750d383fe095c17c823ca1a30fa471bce391c6e0fec71350cf87ee0fcc1f08f6ea19b00dc08350cb9a9235d41248df2a1931edc3ba50c787d60f9c7c250c583f6017c138485991422162861c5ef00760862860c5ed0de542fe065802b093a40b485ec7df01e51f8645087e0a1770c1c36e50b98f0642de25f86f4a16b216c3f1c84f0fc542ce1fd83fd19dd42c685884a3092e37aa858cde5093a37c2857c5b90b761d82856c5b10b661d827f4c60b1fd110862c4845501361082855c1f506c942a60fa8366a14f19ac1ae82b3011a0a6a852c7b70e9219842a287770d36428e47788f1118942861ab8366a13f16043df844f0b3142760f88366a137177432581fb00b240dc1379099903e202a84bc8350fb9425683c87b2a12707cc83a50918e6a1eca847c05f04dd423613a827707ad20d64748834a11707fc01b82189d6f3adc2f085dd1f193ade75a85d91d6d42268448f790bbe3ef2844c5d90bb63dea843c0e3091d0b861ad82e0a10b0b947f4508380ce0f4a840c16302be0f4a413c8fd104d41fe2c08599030241f6452907b91e21fd283cc7510e9e173283bc1f120eb026406050738ca21a1211cc201047141c603383d49fd308047f450679e4a0f9478a4e41861a0da2719ce331ef2419c7b64e339c660f9c1f28e409c673e5c1ff8e32a0df19541ea83d100361d5c2e64dcf9b6a37841f28dcea0db179439d8638a0d706d405940c383e2030a834c1570a2d419e1f683e51c51419633582b10d3940262c780a52011418e03383d6a0c31d5c23e852ea0bf36d482ecde107fe339a82dd05b1ef20ff4720505b87f610047144e3f9c7e3ed41ff8f76915722b4455505983e2030282bc3550f0d4156018900b0045414e3a68159065141463ae904f8ce61eca826c58b0ebe1eca825c1f506d1412636680e305a1411e04c904583e202f2821c4a5019203d2107c5d7041d0e7e2fc8045073d410633c86a6a07f223c47e87e4a07b1f0c429503b8b6a16bc1d550398ed2128c36f503783ee00a410848bf91b622fa81ac76b0dbd40ce38d813105f10e3600e800b071940c6365875f05a540be24e80cb01e940b62f08210a057076c0de85970ffe23f4451502981ea1f7e40888c30fbd409e39787b2a04b046c3819023827e4086395901f8fda22b4472501d898e042a80dc6770d4d40660e181c105561eb417d50178cf20aaa80ac35b02321c1417190138e5620f447e88dc82231d4c297410b8222003408550118e661eca806c3792019403e300825b05d6013411d500d8cb201c41ea500b81aa034c0e950098d0610827efc58f0d06109245dc2051fbd21862c7842090bb228443047c38f8621721c7c375071d207e474881e9107049c0e947c98f92220a3e2c7c5117520de3e4883690bf1f1442f500786ea13141c5500586ea17bc1c650038f6e1a72800c5e50bce3ada1c7c5eb071d133e1ba85e707190e3e267838e9fff1eec3934ffd898a3fde1ba838e9c0f3fdc6ff85e71c0d205e47488169ff70dd41c64ff981b212cc0874ff78bd217bc7164ff583be160422285991fe702dc7f8c8a90faf232c3eb4fef825604bc0114fed825a04a401141238b16026c04b802308fe14bc296865507a90486091812100453fae3a981630a5d3fa6028823a9fcf079c1b34fe5908e23f44764fe381ae0b4237dc27505511bd637d85b30de93f861fd8ddc9fbf035c36182d09fbb057c0b183d69fb73f6c7a483ff1e7d3f6e1f683e71e893f6610080170b7a08f27ebc1c3039206aa106c1f704190b1e10085bb058e08f27eacfd5148e2edc2228a42948f10f42208429148d3f5621f8fd3888610b45cf4fd1809201340e94fcf84ae0a321c8c03507213f36018810e9f973f2c679802919a53f2e013802b19a9) (ReplayFast.packedGroup 6 0x2d445c483bb21861d140a684fb0dea2dac40ecd671aee129467c474585062b5c4d48a3322aa030a1ddcd1706162cbc17f814d09ea2dcc27d811f0e1233cc56b86f516d634bc84684a51a3e136444c884505c6092469582558bce0e22063c35f05fe2aac5c4831d0aba2d4456b8a791556075c5c4834304aa2e043dc913d114e228c45287e910ca211c44d907b118604fc0a081130366046c063811701d603b40c28b7316d61c6c8ab84eb07260eec1a187450eea1ad4194913484ab269c8618b5115ae29e455581d71712456c851810b16d603b473481411cc616743f58e65103a0edc12a50a3a1862d4456b8a79171235c41a19159084e075c2af8b7b02ae1d248518a3300f6061405b915d8fae1fe28add0c315ae29e40eb8343135228cc8aa85a522b22dac07681410fce41ec0c48073018545660eb834309da157c5b98b7b0236055c3a4813f0fca1f9c44d907b115a06141e083e100e638ca8aac343214644b63a5913493532b5c15782b5161e2e1433c827d0d4a0a9c2f490fa934f29e455581d7171245545c087b90aaa44f445388a30fd2226c09f81410366046c06380ed16e62dac8ab89a71a511f263e48856934f2dac85c84bd225918661a382d2877726a44d385550f7210f403b83bd07761f0430c83ff11a21b743bd512d9a5e349c68f86b308e2177c43e912ca2af119c23b8b7b0e9214528aacaab1712157453c8aab171245540858b6b01da33ca8aaca7903ae13b45b9811b027e1f9444d8d290b3a12f42af8d251a3e2dec3a483db1159428e213845908aa2e145af87b70c3e1984334869721461dda8a9c77722a3230c452514fa13e3fc405a485990b2200a412c825100945362f48218a297202445151498f9a228a8a3c1e706d145160038802a28707b41b44ff3889e3fcc84f5141837a22c2893c0b30d3644963ed88cea20319dc21150ed8bbe3972827c34306d2412c0ea81c303e22e0451987b90aaa0abc15a9125161e2e141358347168241040aa874b084e413a86ec08f0169434e33b86a8a18f1ee485fc5552279423e24c8e62a11b33cc24e8d2ea0ff11142cc506f818628ca834c8c90d35416e33c82a6a09f16641959043909a22ba81cc0e30d9a0b4a816c7e9027d40ae3ba85d90eed1fd60ed87f482470254091501583f643b271fd0d3047124162c0902a92070804893490183b641fa2cbc7bd0b2d23fe2ec903891fb178481a48fb860a4052478d05b1c7d23be2c1910091d70fb486348e98ea2413a471c35d21b9236e0fb90be91ab193c84748cb86f24232456c58320d12286015902c841f07dc107489f86f241ba428c02d208508260fb820885370d7414d427183f609c2137c1fb04dd16662c0859887370dbc1cd42e386b60b8a111c1f9044508860fc8220853b0d7414e429986ba0a6214fc35d053d082e0fb820a842307dc10842c583fa0b12238c37308e10e761b7839c87430dbc1d0446d86e611b223ac37308e911be1b9846e8a2f160c28b44078b0e101a3f8c8510fe12136428884c908b2144422482d90a220b23f7c8510fdd1f6e42887da837b22b40de488d915a22323fdc8ad0ff521d6456887490d322b444f47d9915a1f62427c8ad10d11fb645687ec82b7213c0ad4815909e205241dc84f1075001e4508006910b228444247cb91961f2a464c8cb119121ce465887290cf232c433481d91962072445c8e31115224e471889290cb238c43248c391e223ba44ec8f1113922264788888909323c4424480991fa20223e6c8fd0f99226e47e889a911f23f4447486d91fa21b2423c8fd108d20f647e883c916f230c46a487991b621e2419c8db106520c64758830900f23a440347c191d21f0243ec8e910f91e9648087a4916b24143d248b391fe1e92458c9030f49202647d87a48b5b22cc2d64807916216b2402c8b70b59200e45a85ac837b201c0de47ff900a06f23f8c80903791f3e40181bc8f9b1ffc0de415b8fe2056a023c7cd008d1f2e3e78046800f1f2c00347c78f8e001a3e0c7c1000d44fe0fb85d904210cb61ac832c86530d64194432b86b20caa28ac5830a2913662c284d889b7161426d44098b0e1022239c37308e544f62c085968b2716042c945958b021652088c58b02210e461ba8390a1e3080c87850858c16421284fc1e1213d431632790c4a1030de4840508386f2420a843c6cd210d418e1bc9062a06f177481b5031840a40c2829c35920a541c61bc9070873f0dbc1cf50618b16418289dc0351ff53ff62f38ffc9fd715a47f550018bd24002803c039200d08660ff8218884b163c212452b8b1614aa1c5c37507150e261ba838887b30de41ec43d386f20f4a1e8c37907a13f8e1028fe2883f163c20f441d8b1e1072211c58f0845121e1bd84868477080411d4237840208da11ec20104790b3610282cc85a30814168448f86f6123a244c37b091108d61008234875b0ddc1d644eb8b1a13aa16ac20505a90b3e10282ce85a70814169427b840609ea1d7c377075d0eae1bb83aa874f0ddc1d343a986ee0ea21eac37907a90f5e1bc83d6891b0dec24645338b1614ca297c58b0a5d14b62c5852c8a63162c2984fdd86f23f722d2c5890b4944361bb910c9cbf0c4c72f50e786f6439a89cc5ed2115430e0ff90c2a143079c8505049840a412289bc035099d403e100900e871f00e41c75135868e)) (q (ReplayFast.packedGroup 6 0x3c1a896cf0d07ce3c62893c65704f53fd64518827214e09ac1444b51811a19ac89340b7816e031c85440b79fea44b456b8aab1702154c519807b03b2031c1b38363038607140f6831d016e2c3c33c901705520bb43d9917b168246d45c487531196446c3078b5108ba10942ca8393114e46de43283bca36b07648d891b3868a460a05bc2af016e1f5c45485949feb44b456b8aab1702154c519807b018e2e1415a87bf1fea444c53c512d970211945558a33018e0d9c1b181c3225a2c3c80b825b223544b68378a79018e0d8c1848b2f02320d6c17f8367037e154c046912d171246cc0ab815516f62d043a990e321b61e1c3c590490d86159429986f7201a103431886a4a36716040ec87cd11461652896cb2f02321ee48d142078aa6427c45488c90fae229483d88a3108e209c3df807b0cc2081c1598b0f014a1a0c8bd8b41068a44b2103c1d9040e02cc34d8345011202343328b4122f62c3a8d8c5550f7216628d7c0c70a6a14f43c5875316f546b68bd87a9067d44b62aa8155225a01cc063828904d6429c5878273168205548d5c74b065546a629990490679469e2f58ff691071634441486790ce22a28d2c89309b5031e1a980c68d3f02240da869ea34707848d0c59b225204fa8cfc0350715467610d8262a3371fa43ea519982aa465e0c2907b114a16528cac81510b5464e7f8859aa32307340a8518f8e9a0f0c28b518d8102030a8c5c0930811031e1aa80c6a0ff1d7c299506f83da0c541b440c7971241bc5c08aab018e41fa8c4c08100fa008a8c3c5330a6211dc2be47f58506030a063c0c703e20da418a8a7906122cbc08c8347168215543dc83430fe941fe5558b8920de2e0483f8a32a30b047c26d507f8aaa1ee40ed8343068e2d0483f918382aa15540ed88a520f601ec0c2517f83d602f2837d06f15562e242ae917ea30300c404342cb8eb20b2a1a0c09701810b2e0b282cb068145fe063834320960d1c17f831506122d0453c8b2f02aa075c08c917f146601ec0c2902d0fed45fe063904b062a29e41848b2f0232075c1a38b4102aa0d641a18459018601cc0c286a720821fcc33b8b0f16be161c04987cca2fb02648bdc273055141be5c28b89155645ec33087b70aba031c1a181f506d20d1c18a8b4114f205543a581d70eee23dc3fd818500e601ec837517b971245ec555516b8cc21edc2ae81570e920f0c3bb916b0a2d45ee33087b70aba031c1a181f506d20d1c18a8309168229e4597835902aa1d2c0eb81190eee23dc3fd818500e601ec519845516be161c0de8089017945e63fb91778fd204ea8b8c77722a71ff447c513588822d42835c1590e9a0caa5b9c18522ba02ca063c355018d2dae0ac8516915b09ec14347e784d60a1a16fc12505f5031e1a982df17022e248b880c68f27454c2cc4207a0d60612063c551018e081c3dc8aab03b61e4a16fc35505bd1f4e300823885bf0d4c5c48aab226a07d42d2853522e20d0c3f38a3303b201ec16f87d3016d0b7e3f38a33226a0b7c56b82af22e51f9e555913522e235b45a881f506d20bfc89a85a522e2031c56b83430482093c1a38b4102aa1d2c4568a7903ae1f9a456c30b20ee350486f8dde8fcf14d43f38b6b06fe03b41df81830ffa21aa3f3c5350abe13b45bd8b73023604fc3f287e70fd6226c83d8867115a06141f383bea26b45c416f84591466114c5af808f226a0d4c5555175823604fa89ac3430aba076403d80b10fa71f4c83d818502aa44d22b7c1e90ade16928b9d041161d45c616f842716a210a480d8b5ea2df182c1d6516b90d223da896c1db22d542960b6875f0a61226607681828f2722642cc42df86aa0b7a34fc32b04d60aa234cc69f0f261a6216fcad7170a2d4430f843f06862e243db866122e21a7c46288c3225a2aac16f8b810aa21ddc3a5834916810b7e5a88ad7170a10fc30f8b8922e219843db869f119a2314461912d15561f644638865068607a416f87770f3245bc85242df8a6a155c2d28b6b09f629e416f83bf14660ff40ee80b6a25b2e145c486610f6e0d0c2ae912d0eed45c633087b706860ad41588a33161e02641a9834715562d042ae81550e961ddc47688f5108e2324195869704d61994154516f8ac63cc28b6c099055145ae84f9169a0fa06128b3c099224545962f2863ca2c70fc47075161830a41f42cc40c786aa031a8afd07b0fcd456e8aa859aa2b31da46ba42df884e116422a8b8516be1edc30f86690aae19845b5869709da231c5b98865072a0ef2063c35305be031c8a1515591562332851d12501690b7e5558b890aba0b7a827c86d0fa10b7e5a88ad714f22aac0eb80c71712413c16f8b810f7244f445487d706d2070c0f88a330896345c05a808f011a09f45af8b0f07771a0c15442dfa096031e5558b89018e0b7c2aa855b170213ec5b542df818e0c2c597835f15562d445c48ad707762e043dc81db21460a0c16f913d114622a441387d722aa28cc225915780f602da8aad047017a2c3c044809b043a2d7c4d4c67105390b7e14181db17121ee42c0830b165e0d6c1af8343135228cc89e9047017a228c587809b108e2d7c3388347168205543a587f506520b7c40450a395560eec5c081db17121ee444c913c934f17fc31e4899914a41ec451884706860d1c5a081550e960cac0c2874584d601cc14343bb818e) (q (ReplayFast.packedGroup 6 0x1cf485c529d8bca1b0439c86f6973f034435d8472858b2e7c4584005800a0b1294dc73d0de94a66162883b9076201294bc4c120d1425e064802d01e6425c1615295801a00640435035893a1acc81a46258be61a3c1da8624a52717cc31252918e7218da44ac85d100520963278825218921ce4398894a51f407c09d528b805e4a2c106528d8b821bca945c80d0f8a4362944c20704194a1e16782cd0b76005411e528580ca09ea941c1a305094a062ce8464a4ff16e411e527d8cb201c413d527ba48e23fa93cc64b100d49de12b908aa4eb00347fb52738b720f525cfc587012606f251dca3b148e2e7c2178a40a4e3182c028823ca4df004c043526d89ba0eb21cdc5f3073549ae28c9062a4d317ac1c452678b3a140a1c8c5eb072149962648388a4c71b04378439189920e42930c59d0a153ff601c8ffca4bf22fc331525d905a22d292dc4570181496601d85ef1fed42ee35a80c924b20b0c41c88350fc2234485d80f2a4b30c04181925781e6444436e52558d860b3a929c5e50ded1f7e01580f30fbe083286cc3b30be64362928c4dd249f17fc1d6524d8d760344238524b81b20432924c2110dba491e45b8810a48b16cc921c00d043149062f68218a203115c880523f86b21d2c40444858b760eac242523d840608041534485890a13aa91dc6350d491b1e36586c6a4731d2c3bb52378b3a117237dc02322161bea91ac02b041148ce03d81d9030948c62f5913aa45f07cc22c85a4a45b0aa4155827704521732915c7030e4546ee04991baa4531eb435252278e06046c26d51df83c2023c8ef859aa44b07b41b0522382da1d7c29751db8f72476a910c095012e008a90fc1550e960ca290ec1f50b49486e38c82fca433076445188a90f9a1f5c0b980b0a42f0d4c1b3521583c2112c2cd52138e12047c171521183e2483e18b8368a41b15540c2520b82361c0c26c52098c424092903c1d7240b15748abc34522ad480e6b18d99049e346a900c8a711522384464872b0f3a1a5a8ffc59b23f6211642288aea3fb12c4275505580ca080c82a516983b6055c29e916922793e8e1828fa2a3f70c1408c91f98e0a0b8a8fbc13109d547d60ef813ea3e71c0c3934fa3823247a2070ce3711d63dbc1ff8fa281bb038406e81d2a3e311dc28451ef8aa2154c29c8abc94b315442a98a58a3db109422d51eb8aa2154c2a58ab8a3d31ef48d0c1df2341479e184904aa3cb05840e951e38ac616928e5c683014a108a8d6c11f2359464e1a891ca96d71d345b54a3b8856111421e8a3aa2f3058487147998d861bda320c55d0cc21edc0ed844323621e643c9417d83b21edc03d817c8c7f18fc2d78640a2ef3fc4059422f814208bc15540fb81f6040c01147ff8ffe02ca8a4c1e1232602d23e7c581023645242cd417f82aa0d640ec917902fe02ac8bb87cea38b1a0c8e251e18776117a8b8d171030540c63d3903105f145462a69150a3bf101c8eec873115145468649151213d476e89e91510ee9476642288b4a3af123c26847938f721e4a8eac2ab044e08bc18e51d3a2160aaa8e7c37b06f214b234fc6650d3d471605282aaa35f06e405a51ad8e120b828d2c015020d44c6898813ea337046409f81552261457e8af817ea32b469443848778fe221da8bdc1c910c145ce1848368a2e31fec425515782aa1d2c8b88184a26b466c05851318fd21f3a834c14d02151e66454879920d13c0e8a9877486570cac78185169feb0d6442387cd0652044c15f82f89e0721a44254b89839214c2465c34711952e1613983bb814a0eea519c0071045031e10d860f04cd02de06380b7213a28ca5c0c1e90b4909e63ae8279067d2dee8a8913c96bf072406040b7a26a02da0c0c1d701da05048af818096a341ec0c24b4182da0cf2597d0671e112c3e2d885c10ded02de8e780b695af377c69282451a812aae076818094f3227445247c78bda1bda103d195070905f63308b50816f47145198aab02fa031c5c2836703da29e40e281bf06c642a45c0858122f602dc10388a7114621043e3917310da0bfc063835d011a0abc56b8309165e04643e6815702aa2dec5a0875f067a0afc82482e10a661bf43ce83c10f66101c33b8b5e8f8f45ec06390a91702081c45487d722ad081e8d88b89235e16520beca33018e42a45c087bf155645ec0be8b0f040e0ad456b88cb1682154c84f88a30f8e06e48898a7906c60bfc8d148cb84e60d9c0df81c323591f1e06390a9170216041ac81550f9a444c53c836302320c245974207955605f458780c721522e043df917b016e1f1c0398553213e3c8c45487d7016602240da808f12022d7c80482070d062e241549113119629e42b291308f8f02dc555807b1c2505f606390a9170245ec05b808d056605f403980b30fae22a484f91b1235e2e220bec2b31e06384c7fa817d213d045e2f4863c822b045c08a82c3106e1f1a8e8c26b235705548d5415f8106411a0aec15d02be008a05bc0b7239f07c40638366a3570d148d551cd823204fa0d5c163035521ae3ed886a8fff1f5c3ff486f913a21ba8e5c16121b547263d3878aa38f385470783e31c2102de05b91c5818e3f9a8e1c25921f544e612c9138a3830f9c78851bf8e261eca8dec3c3237719c420346c78d8e1eca14dc671053546e63e2880ca2f7031c0f090a9170144b689683fd07d6) (ReplayFast.packedGroup 6 0x19760e283688537024c14d46478c461662322c7b10d49189687a85928c47455434e45a987520e9c26bc0090b5e3fea247c0d9091d13560e28366858f16342c582c688eb035c86643878d82439a0d2c1a50ae90b1e06c848884c30dec84341738ebe05b419f411da25a471a048c1ed06320da203bc20103fe0982023c05122dd01062c0854d0dae165c87a8726800f100c2d48047000e010202dc2e5058e0b42020c03b007233cc06586b309220094005805b1a460f5c2868473110e1f8c020405b80760472020d02f02f2188a003c0470b52100c0488077000e1acc2488025001640dc26b880b02f221f4239850d07ae12f41f68dd2800f009404885a90bc2100c2488077070e07dc35983731142236c4058813102221f43f088b708e611c481786df0dba160c08d817502e605e43da87490e061ddc47988f7112621a426d851700b6001c02081bd097a304210fc0450441033e25e8d8280ef02442d485e1008e1acc2018491007200940058211101621f4239850d07ae34142878076812316a420180390d66032c2f080250422204445b84910bc21b7c687876900ed011e2d484030072033c02380cb1a0a0fac03bc4bd1a15011e20185a9019e1acc248803b00720094004804719e634140fb85e100b602444058076812316e4321837310fa201c3e0847109a60e6423a4077a06e343a023c4030b52033c01d80770b521784201804703fa190c3598491004a0dcc45088db1016204c408883510fa201c3f088b7058611c481786df0dba0c1404881750f6a17cc81240478c4a13542f0803b008e087c06785b90c861acc2488043004a0dcc44388d9100a11c436e871f012217cc1cc8645041a08fc31e8df28c8b202c3e0805b1bad024600485b909a60eb40678dc107d60242312c4d50076011c10f92bc89ab00ec0678076843f07dc6964047819e00ec02381f700ef047469140478bb2190c3598373008e01dc4034047808e00942ec88d70b8200ec006880b1142345468c92bb1a3904761f5862280ef009406785b90d66124401d800906e621f423884d3075a01dc3e083991b821354048c4bd1b8d01de02d8d2300ee135a023c0250bb2235c32186b309220dcc0fd8091008e201a048c1fb10162284048404780b207ec40f90d1008e09ba067c03b019e34b4048c03b0c49011e1b9887d0f8211cc238811d0122087c1cc90531092011a067c645057e009401c84910cb2190c359837303ee178432382110196033c405881117d62fa46878cf7103e201c45b88fd2136434436f86dd0cde1d2c3da87011166212419446458072191432380d1019633ea323c4910bc2002401286b30cb2084440888b70dba1b7c3da81f70c860dcc405880710fa16e423984710b06134c3a483ad0c8e100432e84bd1ab5197638381f700b2426c3e0835d0cde0474048821f07321f2c3d246479abe372c02c83990f81191601d8d2d0c4b1004311c4bd1a5116a601280391a22032c01d8d2f080612446fb84d702f212f46f844d7a05240da26ac49d0d66032c0bc850f205e11cc43e87dc88eb0eb4681446b910a20e2201c04307110e5e3a9852a870f05dc814821081df16e411c40578cb20f5a021c035007600e4012800b0012119c2d785cf0b6217ac1c385e72562197424e80cb1bea37dc858908d1842308c6788c1f206e202c409880f0f861f8445f80570b5616a435b846b0d720fe46f1859d07da37641eb83d50a3a102c20684031b9a0e84021804101de05c40ba81730afa06f43b1868881df03bc09a92c680af40dc40687c5101621f406580571bc60f7c6ec83d707aa143423a84d3075a37348e58625047e091411c8d4a80af40dc40687c510261f84405887d03ee307c6118c2101960dcc2ce83ed1bb20f5c1ea851d081610342868dcd08ea17cc26b84d509a6201c28085030c8a191c38f813501de05d40b987b30e6e367412886270c460e5c34687c11162015c0de52c98b3a116a344c6630d1a1a24458465d8cba3432963d2b50f6519761b98d0f19e6344466981f70d6612546859037101620343e292c9258e0fb432e8d04a58f16c41f68d0507ae0f5428f92c6a593093c67c465d8b9e1a3c68392ab1a0617cc32e8806a58f2fb42e783f91a0e4aac207859d1a0617cc311871f0e42142c67e92c5829e051c0e952c38ae6058c2be52c182c614ca95ac50b0e1e140a958c00d00164ac495a52bb865e0b4a95ac5b30b62343c6798d1119a61acc81b880b1022207c43e88b711fa33fc95a8cfb173e14341eb83ed1a094ad6169831f065e4aec67b52b18b62173c012800b01964ad435992b11a5a3354960888710fa1f8c4688d2d0d6640bc36f88ff02e21d8c694857d0b3a0fe469252c188e614341eb83ed1a454afe0fb8887257b205445048d7a06a05dc46b87e1205d4aee32590d0a5730b9411d52b599e237dc2d985b1004a00340058d2f206e202c43e92b51b122e7c28683d7256f0fb46ec52b5819634bc81b88130fc203d40bc8df102ee36bc0b882d307da0fe403d834f1bb2378c514857d08aa0f52959c1350a054abe07986dd08e204d495752b18d66032c0fb88db114204d4405881110fa22dc23886dd255f134c38f8506a55b1c6c8fb52ab8b6216bc20583ab00260f52954c02f04214a9e0148ce0a54b2024951c8dd0e554a862f086b5041a0b0c41a880aa53f)))) (q (q (ReplayFast.packedGroup 6 0x377c1d98dc298570edc1d88dc898531b1c1694be98b1e026c0e94bdf896247da49ac53d227924ce49989350b992e665cc83fb07ca3d5a5cccf5307d23d4258ec65900e215a41eb4af786aa427246bc67b0b9922ee159808d089e45dc84f485780de147c1eb48558f521e1241cc1db030520960ed81848f5f1ef48f9466f805619ba3d5c6b5058513361d99120870f238439342c7856a02d2132c6c30de5098601590290419073e2f68257043106963de9168818b2c741b78bdf039e1ebc30780c5034a07145f68c2918a60b1c0fb85d718da09841c3882518ca0bec12888bb18c61aec1328c6710720834639880b099a201a132c60f018a07146298bed034a30a41638c6d04c20e1c4128c6504a21ec42c5916f22220e446348c6b0d4631bc63982650a1e1a3c57b438798ea126424a8c67183e31ba130c60f018a2fb40d28c29038a314c1638c6d0bae07dc58e836f17be098463a86b3070e319c1d98839070a214c40384cd18e50e1e63a82c718da1eac2c584c522de307c6348c6f18e61e145f442618c1e03140e28c5317da20946328251098e1ec48888c6b0d4631cc132868f15e1031658e80c504c2235c63385d5076639841c38c751732031458e88d718ce0ecc30788390baa0e1442a87c5039e1ebc09a90e90e3e1cf486c8c6505f60c0459243879732031458e88d718ce0ecc30788390baa0e1442b88b7070e31b413086b31cc21b7409a8c3e9733031458e88d718ce0ecc30788390baa0e1442b88b710b61f8c1c38c6d173231bc25f8c750d6616248294b9991ae319c2c5858f07c631a48418c73080230a246bc60f2222235c25e8c6f18d60f74634916f18520fe463948d7818a2c742c78c2b18d60ed43468c69080a2e621c3c0c5163a183c46b8c670baa20e41d988d718ce16342c5837b210e318c1308589070e12c463a86b51cc230dc72e438791ae319c2c685890a020e1c873871f18ea1ab472e42618b1a162c06580c918da09846314839805a00bc0e28c52899307dc450909911a9031662780c4878b10b457640c589922ffc41c85d703ee132424880e7163a0dbc5ef85890b1a162c2c784a518a231d41bd90870912439c64480c5003200542dd86ad0b820f6465e83c505860b5c11d823f188a4a2a1e2c837078a16b241cc4c90c1e20e46278c4918aa12946304c498922039c2c6858b189231f42528c5118f631d263ec4910b1a162c6338c9b18f7095c244924521cd312624880e71891313e41c8491256120e6264849b17fd132641c84910b66439c2f584c918f920e6248858d0b1620e462784c9981e12742648c22907331ec24880e7107231f663e8ccf093a330263ec4a3092e332263dc4910b1a162c627d275091131262c4858d0f5e43ac3a08504988b1c7c2804c3f8e3e43a261bc71f185f04d428444cd8c8619242668c68985b035c0874c2b8c1e4442612c6210db92bbe57d843115dd30460bd876d0cdd300e12b90c297eb491c1064bdf8bea17cc58ec58d0b1e300c8868bf4963700bc94448258e7a053426390e8878b162c2c783c7078a2d62266c58b0b1e019c1ec41c5838a2fb2247c19f0b12162c2608574838b123c0e2819f0b12162c2ba84c1091d071624781a5184a13040e2865d099a068483444cd8f5616242c587870ae507160e284cc8ba307847f9457783f6174493c448f8f56123c26ac3550f15123e60881a5091e19742bb828309a915de60c87b103a216242c58c37187a1da43b78c3f185e17b413e9277055230ac3528c2d18520a443488b1b0a762c72247cc11034a30643d881c50d4a313c2bb848f097630da2bbc1c50b162f7c3488c3d09770a0c1b3448f989e16342c58c490d2230f42bb828304fe45bc6488c7b197631140fd837106f6421c25d848f190e329435683210baa2092624c5891891313e2c5858f185a321463f83e9210631f2624c53917c1311665d850f198d30466248c4f034a30942c5858f21060fa462241a5834a2fb23e5c4b7070d069660e81a50f9630423fec7fd116930461ff8bfe8f97131434645778b1a163c2fa85f30aed06966088bed09824aec65d8cb10f561f2c3c381a5193d32c62c4858b19614aee1f68c06a5530d0c1b3512d81ae041a65ac0290bae093c10644cd899a0d9a658c1a10ae9327e1f38ca48aef32c48868c72899b06842c4858b099a15da605c3b7181513262c4858b099244b40d24c1197da32d464f84c5182142c63f2813e90ef21dc203448f8b1a162c2474c118f5e30448584cb5a55220e41c78c9f996a4aec1f38c9ea5770fac65a52b1870e303a8aad1550d3532d665a83fd192d20e641c90b0a553131c62483eb1889471e2f192a8a2df162c2c79082834b0e442c481c50396162c1c781a4a25b1e0c2b9466f8d6619bc8174c1f897a307a888c7b121a316242c786a508b542c62c4858d0a05426e0ef87bd227a423687a872aa0a7162c81786df0d7305c435c50058d6a1b7a67bc30720490b1e25982c6983f1eac2c4858b0ae615d40d18786982305343a090fc97d3143c3b48bca91af12bc2c5858d0912439c2d99274907343ac39e90fc8fbb12f41c444bb89760b1a3e5c5890b1615ca3d2c58b0b1e01c432c83d88aef1e0c2bb47078d860b4a35cc7630af100ee01d90048d6f12fc3c3468d8b16163c1e983d1001616c47fb468991c21caa337d1110dbd) (ReplayFast.packedGroup 6 0x1aaa9c8c0a703a54e3e2a885928c4b1894886538d8f7a4752437ccbd10de33029c5c5332713071c2754c65823231929c3c0ed152d4e0608f9380a70b29ac5368a7114ce10a49c1c093232b047c8ca51538dae29ba0c1d15303054e062149194a6ff1164355537d959210a4565537b960610a458253798dae2b3243bc35d168a2c845a58a9d0b0e024c08c8876a6ef30ac5644b7b96f648e28cac3950e1246529b2c50926ca142a43bc3c302ae075c43b5375849e09046a353738f7246829b8c0cb04c14dbe90b8262a6db12bc275536b8f5a485c11e804d09d54da61fc83df07e23dd48388e30a6cf082c692530583ae4092344c1db0d113b8e7bd8ecb1dc600bc1209304a6cb11dc956530d8f6a1b5c986536385223baa9b0c59d1be14a3e94787269feb05543a58ff4a6bf0c249aecfa314414d6e382923ea6b319dc22e4387870e23ca9abc45d0d554d56058915d030d4d4e3de859aa6a31f94667534f80320054053534d85fe0d8a895d12b0b294d2e09882fca69314cc256857c89b3047c26c5347955203b45b4502d823240b2881d1030b314d161868740a68741f489e5341953203b4592533f96fe4cf67d18b2ca1cf186c873533b82321eec7d191f50d2a484e3f688e52219421e2249086a3b30d6c38491d92425225e5a48b212416225c8fd53398e062c9a99bc7d7016146568ca8408a66b07945f4533382364c8c81fd03f027d421e0ef9086a663039c268532f86fe1564715532382364c8a996c1b312014cae6ef824f1a490b8608c82e0a6530afc17053278a6214ac0b3848aa64b1ef49905323872a1c0c26d532183be47fa98fc7bf0b354c7608c813aa6371efc2c9515f83ae457c09d531986fe15640768e76a62f1584298531590820b8a989c1b908114bb630d92eca623402c09951b1806246c2987c705060a1caa843c7bf210e166a986c5570ef54c2e06f81d2a613407c09f4fdb8f7e11248d04e1d9fb6388c70d83e51c394c1e2f285e71b7d4c16106880f10660af28f8cdf31baa0fb46764dc1a3e2142a6aacd5511aa3702981cdb31aa636fc2648d00874317e41d0530182da059424652ff9baa0f946dd803507160fa425e8deca5fb12f480384af1d26032c7df52fb9bee132468752f99172205c10f52f782620bea97ac20d25e7203c41982b8a5e3428437a52ef8982477a976c7bb11f54bae017820ca4bf497c40752e983c2166c95ecff10161087e2fc821ea0270b4419e4fa7a026484a7b8c83d05c53b562ce8e3711d63e9c7b883fb1f4106b606f92bc83131cfc76a4187830e06b40c441418b021ff46d8413d828206bc09e52e78366060a972c4f902154b8e22f921ca5c30eac05082a4a5bf4b44028868318914b762698508a5b7142c28484ad09d54b6605b8a01060a288296bc0b7165a0c1453b52d5809a08ea969cd99049234da768c2471a253afe25e838a9d7b3af475f8eb507c63b42968c05104714b3e68982491a552bbe5778ae6a36f01348db50218e0a408466752cd8e0a0102965cdcd1bea0ecc6df52c7809e13941d652bd86620b4a945d2a725154aee341845aa56328845008a25145e02dc38281df0f7e186c8904e9b9cf230dc74d52a78d2a1a4c74c528b9d1a1a44745521588b603028c1d18324294a263828119228149e680781d2a4eb1ef442ec1df0b35206e40d885d073d491e30d80b6a36f0bac11d4ed58e7a17c2764cec90d2646da764ced50d2a3b22922c3e51a4548b62ce8784a43f12f48cf52178822483602883aaa36f1a447634871a36e21c28fbc4af2559219e433859aa3c71ef489051df8342042a8eac1db22414736895859aa37b0d2c16951b18f6206748d1d00b020d463e0e680bca2ef13e4231516f83e20da28a5c74d22954486846859aa22f10348065111897e142a344c6890b354436382872a9d7b3af475983e91d5d3af61f283fb1d791a2645387050d114406854836703e21192875d0f50b35439e3dd90e6a1d31c1495250e78e0a1a5c39590d991c2231a84cc0990549421e45488c90d2d414e39f863ea0530a8c3424ff3837e072405e4feb9f1a3eac1f38e509eaf10348384f5383ca02f23d5c0c90f553d462d985af05ca4ae400a82d48247072409146fba47a1bea72ed0d5245937263d486a68f9f077c3e74dc581424752608c497182101063da8040890b00542424dc38872477a6d8c1db2419333e0ee91cc82fb111c0be4cc98896468a49ac1db126922ee0f088ba998f00ac10644cd8baa1332660c093237932f60ac918e996307fc88b45978b02165a64fc7bd11f530fe0968c3e97bf1c6c5ef4c1f8722307a64dc02f254d32461a2921e991307a48f14c8783b646c246ac1fb11a922860fb88a0990b026c8804c718b163faa062c0c518e126864cb89a10862264a337c49d0cdd31fe901824d04a634aa63ec0590c9609ba63dc51907ad043e805810e98eb17ec2fe87b298e7079c90b42e18e0a0b82637c25f0bd2099a636c06500c20aa2635c59923ba1022634c019001a02ec0cc808698cf058c2974c65860247d2631c7ad0f521b3c87c4c618b7a16d431b4c559bce0ed46e24c53809e0ea2628c01502561212627c65107b1312630183aa988b012c0e94a53887a110421f8a52987f08ac17d4c37893e12947494c2b986e30ac6da83b51b7530de6158db0844317d41104c2b9856)) (q (ReplayFast.packedGroup 6 0x4ef4a098b8d10ee1a1413182690b621714329821b050e0a1405c80dd2312013411581d302a60d0c89d808300e60bfc233941303e619948d88af7016e277c2769195270a1eec44b861b25da4f624efc66513be3f5c73c8a9d25da2a6273cd0b922be04649f68e79164142e69a080ed25da2d1a7ebca6714f629ac76ac66121cd277e9ed8a7690ef265c4ef8997042a084c7fd81ff171a22cc22a9413277a167421381f320de1ea433287ad1fe602f40e68097012a4884a0480e301b214c40d38fd705fe095c17e909d068621dc57b80b7232a42e48fe48778b3a13b405b8455279e1bdc42a81f3017a07343d682fd1fe6069c3d48095281214c4a0984270cca47f443b8ed527b547f653d8a6d14ee29cc8b58a549faf1eb49fc8e3f04cd2e365c688b3132e11549e7859d03e641bc7eb86850b7216c43298287050a020403e80b9227646c48fe850709a22bdc3794fd7971a22cc4cb8455277a07cc83787ad03fe3f5c28384eb039a04ac097918901793f5e4cb8213042a3fec459845528264f3c2ce81f320de1ea433284ed1fae0a0c7f980bd18e64eac2978095189e02dc2139195270a42e676a887790ee2c0a7ebc7a90f621e2c86084d11fae020c05c91a29faf1ea47f980bd05123f5c04a865308ea505a5c6c8b3132e1154a0981f30c06012c9b780bd13bf0a0c8544997a0de1eb4284850b132e01f45c6867b013642e44ef93c9083e13ac23b83d6a3fb4ab48fe49dfa13a265c05d90b9171a19fc4ef807d0102020c837850b0a1222cc9d5834723fa138423d847702de2fa28fec7ad09d64dac13193ad18c216dc7f750b9971a026c2089058971b277c4cb808120de142c28488b30f5a4ef4a09868508b6098c2e293c9171a13ac23d922120b12e360288c4893bf265c4e8c283213926863d486e70f0d11e63d68478932f22cc4cb82870ca61a1404d9044932f4fd4061906f0a1222cc10a845b01861eb404d8411017a070423cc4eb08f20dec46b4993823604645c648b3a83e19dc03e8081010619d4343906f015208fc84e81f122de4eac57b82bd068e0a0c17f8831101a277c3559059279244dc318825b0392012c4d0922f217222cca0e89930852265a459c0a90d0e0af4418880d2792268491791150a6a1aac30786770cca4ebc283855f1dc62e2c4e888b313312e2e28385350cee19949f882bf23fa02dc4598b610f6a2d5c2c287030e56237441e923f05c22e2a459c42916921c0c5908b4b16662d4c1ad87b5116547f633293849dc70af4418880d21123b8c69288a11a0d268633b87ad0a12142c8fe942113425076844936693bf19d422c86a104c64dbc10093fb1fb20134a0e49d193be10a44e842c9840a17341649188a79307049e454218f5a13ac23c837b21f1507e9fa80c30d421164837941f2089507628585090f5a11e48fe941d09d5507e28585090cea19dc3d681cd009611e48fe84eb06f6507625790f9042a17c29fac20303fe0a1a342c68528264fd2a0dc7a9283315943c5541785120cf413d54158dae3e1a8cacb4f161a2d740499194a8271ea43d88c75275a50462d88684a81f4b3454c540d93b210a44e6540b9622462c5b053bd8b7a4ef29fdc7a90f624feaa04c65107a946565ae8b71232a2cb2a03c61b1bd950163d48787097e1e2a9d7c7ad275d500e3d8940180c601840e953ff888a10ac50b53fd943210c450b433181be0cc4166404b80960eaa989c00d0599136e38183952626136a9fdd0e504794fe62fd860504cd4e169c28a5e96bf06fc5af53f78ca241c29fac60504c547f68fe8508a7e7006408453af89d60dec33b87b10f5a43e47f78c51275d4fc625f84ad18c54fbe36b8aa0a7db2b349d58b24a7d70c149e653e98ad648ba9f3c7a906961e1c1b386c3037e438a7f2cfe524714f96819903909d544ae2a7912aa7c7289433b8a270cca13b49c08a2aa7c319dc50e8b1115fe2c1454b93cd160e13b458193a91611452e2c0914b12694f7e1828afea2c3154c8b05343a25e0bf26d8c555268636c29dacaff276a2c0a9eec30521cd3b5630d8ed4a7b72cb45548b8716d24f363da93cca7b32c8c9cd8b26a79b075c07686d727994f5e0768acc88f311e4275532982324ca295dc679257524163dc8555120942369a98703211930fe3d68c3f206604c4624917309d54f5639f86aaa42f180c90b51dd88620e542cd91dd23154f4e0498431232948b63d4922ca7a308040ff825ea79f16ec2e086849167161c65e874d11654f3608c8705251d4f2e17c82f7025a08e29e4c1cd01814e7e0ef935321ea1ef49cf53c7837e0d9a9e2c23d04bd4f0e0938500a78303b41bf93190b3a39ca9dfc1f32777026c9dd53bd8b861a129ddc45501814ee60ef8040a76f03b494753b5887e439a9d9c031020d4b9e0eb913d114e22943f4907b25ce04ea9d8d23f0e960d1447687749167227445953afa442074a9d6c5fb0c6d4eae184916e91af19fc46b45138a26101a9d4c1dd26654e9e3da86d70e4d4e9617f904aa747153c0768595225204e29d0c1f5241d39e630d837f1cf14e6e9cd9322a2e708141bd86cd0b9940661849173044a40629cfd321018e44329cec74d02b214529cdc7032733223c951447988f2142a9cbc435011e46523c8c20304024262396c11b23d11ca639687910e514e563c186f4a71f1ee49c75393a6b2) (q (ReplayFast.packedGroup 6 0x282c05b8a23146a28bc89acc91208642fa44cc55b113142fe3da90be94ff211c8e848778d0a21dc1a1834706aa465405b913514fe4cee596933785662bfa53fd33715522c3459f8b8702aa3f943f98a7ea66f0c141598665275d46565008a21232a28c2909c6612471465605b92d914161eec51a8a1d14463f9446e910d0c3628927f2c83d108e47ec14891aa96333f948d54877a1524d3443b915310ee44d443b80b7088a484c99e48778d0a28bc34291950d0a02dc9ae8a00867731cc19d43a5811e023458c433b874a1a1493788770d0a0cec33b83a526ad2f2e2ae85470ab22f2a958c26905d6098a846d19d11f528de7bd859d1f0d0cee639833a867f3ef42ce8fc886771a141d2833b067e49bc8a98877a09642a4184828310ed0cfe342833b145e42a4141904b06120e94958433b867e11141d2908d06760bfc19f81e120de19dc05b87bd00e6166c45487d7146d44768d98b34a0af2a649ad8a9a867f0cec1d2833f13ff109c355433f874a4234639833b016e16441d286850f5244740ff828304fe1aac1b389ff03aa06fc19f807318e6282c5118a35068a415a88ec30920de02dc1d286851402447451052e983c24d4a531ca97236a2c02254c54b095128de0f080b123aa023c0468a6293ff084c4ff8a36867741bc19d52bd8f520a0c3c3433b874a0cec84651d58f7a166c8f488a903724cda19dd1d505fe0c2419d9134a56349bc43b433b98e602dc1d287a9088a07849a988a71082228c2c09213161a2cb4554835d011a046488e82e10f9a0a0c13f82bf02aa0cec59f521385664cec57f51d58d0a02dc500935f232b110c518518391861dc288ec7bd233a4c8251bc6731eae1ea41418213042a1e1c3c5808721f2018c51b50b98f6242e488e823ca11b0d8c617c28304d128de4d086c10a6615d2312d2bd0b310e9683783a5209628dc3128a74971f45740584a37816e1ef484683a506c60d541a3834320de31cc3128a6b14aa29a48c18a7a8c4b0e941b1828318e617ec3428b8f146e0e948258625185d28de84683a5209628dc8a9cb0b05662dfa51bd08d074a0da40ea836306aa0d1c1a18c7300e602dc3de8a37170e2cfc8ca8aa8946f0acc2278a97160228dc588513594be0acc53b508d874a412c3428a2f0d0a01cc63983a506c60d541b481d5016e0d1c1a190578f7a282c51191951469408e3de908c9dc74a549d94c3f81c612325c7d26f278929fe2ae9232946f15548cc43a1808a0e82312c5fb0c6219cc33b8c3e874b1a1411f82ff04b609741d286310d4219dc184831518e628dc312921d215207d488a834706aa29fc27680b7171e2c845338b23268210d46834b8f971e2d1c54e8a6b279a2d4a5c7c5350c1e01cc38286770cca2e3c53d8a5514da29a43da91530b0e4ec25c7c67703ba4f84667808d0fd61fb43eb88e50162443421a87b516c129fe28392952846500c166801127e1189663986770c1e01cc2858b8f016e18945338b2b14ca2c82312ca7f153a2d145a68b530f7a10e42aa862494ff1c1453f8aa714ea2c2c5ad81d9199e023421a9134971f0d54a024b8b8f7231aa51bcc730d420bfc5c7921d21520d5494f80b7146e2e3c8548355068e1a8490e8c73222a07d4343860f0a0e12f42af942328063b8c0088b8a971f289434382bd1062203433b86a1148e378469285dd041529fe0f08a7e951715b45c04a7f8f7a112c8904a038f7a10c48ea49ff803a021a344c1bf0b490e96639868880a70e94029468993be0bfc30786650d12280c184831514c202dc53f89ff14ed29fe15993ae940741bc17f86850cca0c248548a61068e02dc5018a3789da2804503ca21141628a49e68a34940702dc51887bb146e23745108a2b146a288c3828585247d1a264ef82ff0c1e01cc3428a0306120c5453080b70d12281c81189fe8d131a245358a7f089e27fa53fcb0305662e3a344ca6508961a22532c7bd089633240dc92e894070bfc3428309062a280c5174a618f52415a501ca31144a112495849ff970e2cb466787b52425061e3fd81868d131ef434481e10b36229c470910d14fe0acc53046898f7a27fc3448a02946f1cac8868703146d281e5328a8b0566281a8c7c28506ce01940df918ea8074a5493780870266500aa11c00f0036021aa10c36903820beaa0fc695193d49be004926ea83b4a541694b8f9f462e3a993c5b3264d5036a069411885610f44e2538b8f521eb49c553f987664a4a9f6c4d10a152dee2aa8b7aa0471eec5958b4d154e1c1408c861b03ae408a985c7b101b64c2a433caa716162e0c5ad8b2b10ce2cf29edc1f30136115405f53bd80da3f5a433c1d706ba05543a587050b0e0b121dec86707794ed63498fc4a75f4ed43308b10a6df0ddc9b753ad8cc23f221d7c603075d4e663d4878728361bda8fed1fd0a651e4e3308792a70b4e1434a86911bc14e166ef86931be54dbe1bc93bd26d7026c20f520b8e064e6490551fd8a6211fc2be51b1812e014a8cac1551b61463e3d48281067a3f5a85cc04d27f52e4e381870517253f5e329827a9cf32fa422d4b8d82ae055459d49df8bca4eb2456c00b042622b24cbc603074d22ce0e0918e912f025c09680528feb16bca0846859166265c0f9868527922d7c0608be9012e504c84e93ab0fea21de9fd82628d0b265c0f988b320de08fc3d8842708aa) (ReplayFast.packedGroup 6 0x1cb63df872ca11f46b48474e7981863fcc4598e78a59f12bc7fb50298c0a40a2950cced0496335a8ffcdf304963522895c1db01da44aa122cdf31a5a09146a44ce399c60ecc6764bd18c42187c5e851fd8c361eec9cd51dd99ae091467651d5824243fa8d6d375259d081e8e385e3005e081a8d4cd6b099233e28cdc5e11e7145168a28d2b1a26092c68d5145a28a09441218d46a28b45146cc51999b9e0f6c1f88dd6a32f181411c5145848a34da02fc04503f2017c8a251618d661ad46c05155a2aa340468484991a2145568aa84a5093637aa8aacdbf093a36da847cd73211e345a88ecd7304a2345a876cd711ace0f8c6b550c59e5a12742528f0aa11f091469950578d661b7a824cd671ada0ec46b450438aa63fd60ed91969fcb4ab42844e8f9ada35cc1db8d669ccf4f245af80c117d2012a71bcd731ad20ecc6b34c6b8a16140409384ea987f10f421f89fa971b19ec831936a97171cf42854b41882a41ca59ac02d094a43b2555c6cd187d298e0158d00940f177410649a18bb63ada4a1c3df07e23c1a4a0c1db233123ae9e18150915b142c9b68508891303742444877a63e186c31148678c361a72402ce8f093239da3e7c4eb0a111ebe06492a08eef423c733472da2aa1652342c1d7155511ee285847b0a1115363a5815503051216139834f0509060e0c187768813321c82191aa874b059c8fe439f897a496219dc7bd21d61eba02ed06f00b90ca63d8865304f64ef403481d2857f15943c2429f83c20afa0adc6d70a9a476a02ecc7300b9033671b80e111d610041fe8f7280bb21dc02e833b06aa0a2414f90a90f5213549fa86770cea19cc80680cd1fae056c00e857513421732066c35506ce06fc1b1830921524f9c06690e300420b4215fc07b22c103369fa86750ce61ea41a7829f0f0e03342e6415b86761ea414f878705124e649de86c10a6503363d4878b13421b0c5a0857480bb033443b805d02b6479c8548343068e297c52a867706ba29ec05b86650f6a29b45338a690b0e1574382874b02aa1ff4919429f842a0a32066c0cd02b7017443b91e72152412c1a382ff053e056c05b82bf0cee19943da8a9f1532161c66790570fc90afe556815b8d0a21dc33b805d053e0cec05b82bf209642a41a3834303ea479c0ee82ff0cee19d433987ad27ea22b40ad93e106ba02341948587074a0e7c58f8b21131e05fc9d485cd02262c9c2428409086a041c6834409884e01ec2ae9354873f161c08c93cd02fe0e7a1d2c5870f6a077433280ed073e05543a5928916424d049d484ed164d0e7e5998b37275213b459c4329966a2c8c7f29350857f412c17f90a9068e479c0ee8b1116c22d0c598835d011a161c8cd429f8d0a21dc33b805d23ce02dc82582ff144e288450e8a0701264f8a0adc675042a18c414393bd2172098a02ec05d14ea017443b867702b60a7c2178b5a853f0174553887700ba056c33b83a5170602dc0ee86650f5a0a7c17f830506c60da45ad8b0b16560d0c1a381c10b0e0d7415f429f90ee01740ad8b830cee0e9405b81dd16b6161c3da86650f5a2c2c1ae829f06120d8c1b48343068e070415fcb3d05f205543a582bf20720ca44258875037a102408d8393255a2dba14fcb0b06ba161c3d4866516560464433834706ce06fc19e82bf20920b844218875037a101c0ab83c10a662dda0adc05d0d0a28ba02ec87700ba033453d84450cee295464388a7108215543dc81e10f5219943d68a6d2366023c6358a6907260d1c1b1836705fe0c240df81c114ce0cf415f9049235a13ac53840cd8d0a280202ec29f016e0e7c22288770cee1cb40ef9353114621b43de85810cca2a5c54f835d011a370c2048393019a2a64182805c819b19943d6830906c60da41a381c115360be491f90390e064ab4551405d928625040ef9353114e238442088a30f7a160454c90570e0a046499082e1221a0c7c40487270f9a17d435a80cd0e921d1c36a805d02b62012396c1df26a6228c43688470f7a21dc33b87a90cca1eb439682ff060a0d8c1b48347037e0704531835d011a44746e1840907820e4c5c587cf05f12e2e8d98b1e8e5b077c9a988a310da211c3de88770f5219943d6872d011e370c20483c107263e8c5c5830906c60da41a381bf0382298c17c835d0f9f0afc81c8c91255a14cc59c8b8d0f9d2e2e33287bd1b860f043d491b307862c7c594834702da46a2396c8a7108219dc3d491b3166a0d1c1b18367061206fc591932906790e7e14f8445155a02dc14f887703be4d4c451886d0f7a19dc33287ad28162d845888393011e0d741cf82ff060a0d8c1b48b31068e07045a182f902aa40e43e792ad16e90e7e0ef807b23a90a7e34280b7146a282c43b8687047e0af441787c3103e077c2c086770d0a1eb485f88a3053e0bfc96c8363143a289c1a1834701263fd4511429f8cee2874513842b0126077c3de90bf114621b441385550b0219943d68b8b080e4774396839f23fe0a7c51090c506120d147fa51dd87261ef40ef86650f5a4d7c8ee836306d24e7c515834703824f9451051d1a0724ab2111c045044521de6398876a32b046c98491f2a26b130428548778d0a1eb443b830906c60da4825834706aa07540e082f9057e465489a8a9705662aa289ac0b7226a2e1c5bf8b3f236642fa89ac2b31622454c89a8b00a32b))))) (q (q (q (ReplayFast.packedGroup 6 0x205446883f510f61314623487b80563092337cebf07ea316a228d43508a2179c3378bab084e1aac347887a975719bc2f3842719061aac34a887b8b0a16045d58bb709da467a43cc0d7021919be2f7866f18be0fe4613466f97ca21e41fc8c828997105c0254451a86a179c2288c390bce0fe46684451a86a17bc2f38c5d19a216c4610845102e20fd41ef8ccb196e49ac0cf81a31986312c647876b0cdd1146a1a80350bde179c62e8cd11842161c2c08c810d2632d404380a908a221ec40a88a118960fd466584cb233d32d603383df196d21e62c385810d2a32d40568878a87f0fd4651543d87e23332a1dc3ef19991f2624c83850f9250e62c185850d6611b2a1bcbfd076e305a612cc25041d50d65fe83f118350e6e2c38585073550ce2c18585019611ba43cc45110f2203aa18c6bb058550be3df8598a85b1dac2ec8662a84f158490e54258dc61ba446b54058e221eca67bc1dd19ed015e0388056a4f3014493c53f18c5e18a42e653e78e1e1d02983c6770b4a070c2114fd19fa208f2104c20922354c0e0dc80b0a4f3182c1d552499a56347c1d98d20a41716e42d8863ca2e31b1c167509796a6213c5a34e838bc249225a4c15522e246aa55dc9ab109e266a104d3e118e608223fdd279202d0ae674a8e7b07c63a0a04ec013013a08ec80b42098cf2487422982090b620ee431885e90bce502c825873f0c1e42a415c94270ff5213e36b80b68ff71d8c33c921d08a616c41dc85af245e4f9c983904b051e162415382a903920274050823b06160bb406687b3252a021c46593b3004a42b429684671d7a173c108880b103e02dc36b87fb14d629bc53684ed14e20e546aa47fb8b9e0844405881f016e1ed436b82ff2416213c2768aa3169215749818d550ff6425a427caa10aba4c0c6f787fb87ca374a1dcd00d280a0f5215cc2090c62179c2d7904b243a48bc229873f05fe19e415c83b90552028411d830b019a4f3494a93b3016e28d45a98aad16c229ec98c93a916da13b45ba43b9a84e42a215cd0a90cf2509c1534209a43a114ca05904b0e7e183c33c90a90b124f8c9f89017201a09f40e481cd284a16ec31e823f20de50a4283906104120df4a134209a43a42a41aa8453245e412c17f828f201a0d0c3438c730502082415c83b90aba151455243b996fa151c55642b9857202dc51a8b5316c24ea453d42b9884e02dc3da87030e5623943fd87ed109e2aec1dc82b9072a29b255dcb4b153a28940ab92328573046c1ca9375144d08265ba8abb019a401c7e58209057250ae7988f1907da3852104c831101a08246944abb8aba151455d46c58d921b143d954298e261ecc36484eaa84b1624854921d0cf2412c9f8873f08a64034a1287b318ea18f4184871d09da0e24a13c28101995096854921d0cf2412c9f8873f27c6405c1aa81cd0392114c806923d066e195c3b08281239e14b42e690390c56486c18e84fb071203329f3d0a9209619e42c486bd22361cec2f293e6a80b02741545307a60e446a979ccb5049e4bca983cdf7280a4c1c6df913707123fec6788007095e37aaa02d3e12809502e87085ff0096014480b540587f637c2a01c60104754fc615382a90092096c30093e3061a08ea9f3c6f30dee1dfc3d98c7509da18f4184871ca7cb1cfc4d346bd8d7e1af43d953e384b643ea9f0c59d20814f361aa90a8a57317b437c5097876237842d7823b25720b5c6c386b5212e16742298def0b620ff4677907107c6375a84bc5090a0204d40a68491212e343a4d4c09313512d662c6858b0b1e2d5c5ac846916a94f1622c9040a787186c9dec8670f3a1caa385c70d0e1617329d8d09d0502459a9d7c34321514e7e0f9836886270c4c16f539b88a6434a8add15b20c94e668258508a6eb077409f536d8f7e0784227859a95e30d5c84e4ae195e22b829afc3a7132e4d7630387b2a6b731d431b5355a6aa18fa9abc14d2095497602382ab0d06265a915c61b15a92bce10082ac918f186c3358af32455219e3dd8866853b161c1ae867124ba0a7226dc6690f76186c34e88c7119a224c26d4875824a054226dc87509b54d5612f86010c6d4d4e2dd804a9cdb39b47868f33094a39a28accd7722b235c286cc2e501c92bce86c869c95e32bcc30d8af0a6a30d4c84e534d9ae20fa46b5533d8f521a9243bc7bb089221da98bd285050921a6317862920f11f7e315863120f103de2f1849b01961f7a078c0f7000203c2323c7bf03b6191a203c3c30cd21edc33085450e921a5c466886910ea145c0da8406a5ef17ec94852df894a081a968c61f0d3119be2f0866ea06b176481a417d856605f2814c65320514a663a9931685c30c14170518b8ce2462a628c71318a145e638d92f6a18b182c9684f578ca23d5a7a5c35122f13d060fe9298822b046408a4efb9df20ecc77d4e398c0a4b7a719c4111891389e7198e3907e20fe41ef8e269c3f3d2c70f83f107f2386a70fce1f07fe3d027a5cf4b1e8a0fcc711401b8d060de400d94089ee707cc2d249f787de0f7478349e793de27dc23489e69c7338e41f083f31ee538e671783db1c71006e00d90d49e5b2b9c2218ae4978f10fc57d4aef887e10f42148bc68eef43143bb8f2c878b2bbc22183c49cdb4cf4736849f1cc54cf625184a11e25315662a8ddaa6531a840615321813202f28d6c605046d) (ReplayFast.packedGroup 6 0x160c20b8585177613cc2768451084e108223bc5ff074d10862b786f48837106c213921d082d106e20b841508a2161c2c2855f24d2106c2798739286e2e6a20dc4170ac2157ca1a416b82d62f0220cd06f0c79105e20a8a4a86c307c41b0441588a2106425f8451082e106c20a8581084219dc5e644178832129c20d841508a2160421384770afe12fc4f186a311ae320c1e685cd0e2e105c64946a38b02106c20a8451083212fc21385e521a62f322bfc37b06f20ddc62f44778832106c20a84510b06160425f8bc88833160c2c0841b16ee129c213841917b213745c44419894e106c23b81c90832105c3d384df0a5d11de1e684a708a2109c64984770f4e1ea435f857f001e16dc7fd8c4c8aff0de422885cd0bd6313223bc57f08a2129c351842719260f341bc84770b9a17ac5024477883610542c0847713c51a8e360852f038e4c2223bc4a70afe109c23b852f038e2efc612459fa46a00ac06490bc894f323c20dc451147a12fc20d84150b0a109c2538a49013607cc06044a78b0a105420d80a91741106e51e8451097e28f4228859f09e64e541b344158836109c20a84a70e3e124435185a503de141a351c6a3094e10542c18585084e158480d8bd3087e2ea24e5c8f311c24e9a446c0ed11324a3c3afc34305fe42aa351c41b0e3e50ea344c16d0ebe0cf2274c3192449129e20a8c8e8837105420d8c8e884315fc35e441b882a1244228857f0b0a109c20d8c890842129c2748507189610fc5eb867721a61af42f285610de113a620a84510b0a109c27f8739087e434c54444a7882a11442489269026a141c39c94368843114424892690da21e6c0db81b10f2a16145d68aaf09fe1cf454080ed094e10845d78561141d129e44c83432155106e20a85830b0a2f545d48583082a161421384510e72434c21f8bd2882b160c20a809b09d2106c25384f3149e2ed2253c5830b0229342208bb0883716042c184e908362ec427484150836160c2c0907e8837106c21384150386169429a871f09d2073422886d10f3e1e54344860f0e4623944468b4b094e0ec460044a78bca1b442bf84a708ce13ac3d3901b26b51a2620a842709d2434c5ce441b882a070c21385a50e3e13a404d849108a2160c2bf841b09c61af43d9877d0de217943518a3e89d310540e1849108a2109c27484f30b4a158437a44e99396109c20a841709d210741e683790e2e15fc22886bd013612442288581084e49a434485cd0bca2f743518a41088e2eda274c7a709d22eca20bc09b039a15fc21387b3186a0ddc1d184170b021a248bd8756986b13ac291841c9397105404d81cd08a21eb420d841909d60dec3608c3509e6272a61ac7ad082a073420d84eb08a21b041bd84190136072424889cb253245ec37849cb8cee16048bd89ca984b32042114a05a87e30d220acf03140a12442289269197230fc3988739189a0f3c1bc8451092249a42c08677082a30945ee8bb7287e328461d4c3f88a212449348cb91e0628142c0850b024e328c33b8c3f13be2efc5db851927e5328e5028cb9084e108c2718c4da87e50f261dcccd0a322efc7f78cc51946126c1f98c4d006230ea781c4f309221144a1386f49133156c7818898a84f28142139426a87f0fbca1f543d8afe1ecc28e8c34a8771244a1ac6f508a12d2e2c18b4a940b114424892690b0628145a550218bca1bc2649c67f0746108a61fc4510cee10544ef8bdd987e0edc1da8c92940b12445028bdd08a240849298c16a0430edc5fe4bdd8b0616045ee4a058b0616048108a0517bb13cc5bb4a058b0611445a5857f140a1af42c18677087e2f72502c4510d8215fc502812726132efc35e4a058b0611445a586c30b821244285930920c64f6c50253098b064c2417f830520662ca2984c4510da21e7c0d881bb0f2a4c2439350218922306c81085b307114fce650943b194532861f8868f194145ee22885eb1973408465c83db194540861ef83f119292f060b380229767072420b853294a30c148104a0588822812527c44114a128fe5278a3f1765293e220843f149d2e762c38583178210fc5ce809b147f111c51f4bc18b0e160c5e08bb301361104527507f813611045264cc3883a107c3d68cb7839a13aa65ac1c90a6532b63a985329397235c4e58919089a27ea647c5850b022dba5c4c41d083e1ea45c44bd98a5614b43d4917a977b05b483f4a4b8b02161c5ad46899396110448c4421884e1a242c38585175e2ef421f844117b2108452546898ac21a2494c4c83883a218426e83a303921d5c2994c8189c61eca62fd38b08391d5e3ab875b0b9931762f084950eda415a61ad43d193928f6213921c941f160c2c284270b4a3dcc0f48a0f175228f455783cf00f6156461a9181188d283e2c2844106fe283c2ac8c9c9897109c0f785a4987f32b41d88ca09873026c21147c98bbe1f225d0cba1088229225dfc7ad082a13aa5dcc5870b0616045df84ed17712e8e2c08ba2979b2f3421f8ba2984f002c9f94c25987e272a2f7c5fd0e261732228d4350bde306c228943507ea0fe47fd8035186921ee01a8067010d19be07681828bdf11443ee44218cee1082228cc21286a114460d85ef0bce305a2f7c3b50b5e17bc5d5838b001230049368c0c8bdf17bc2e78043071619bc75f887a975712bc606487b89221acca1c888710fa)) (q (ReplayFast.packedGroup 6 0x6f43f9898f0b8e00841698f6906ee0dec956901926f207644cc8991133a257c05b8587011e0d640aa811b060e44c2425c07303091fce0de88cb121e3da44d5899102320d6c0ec853502aa0d144cc8587011e1f343f99232837b243c7b481bd011e26620dec90f0a6a06f449492ab131d19b61858125206106f67b4866d119606f40aa89908cdb16042c2858713b224c427a89d4837b0b5c46581d91ed2005c2de884d115e24a404881bd0cda513c11d94528cdb51444cc8b9b134506f61ad87cd037a1fcc4258991135623e41ad8f69051e0dac3a58345030a46ac64882c1133202dc3da8705272a40ac45a866d202921361ad82d7119607642e380170b6a170c2de837706f621343f88113023e513411d945328aa24b449991ab09d609ac3d682a6a8ab005c16b85bd047602442da8011043216f431e9448a8a716d42de801112e224f404882190c7a423aa28c11f09ea2672a27d06f127951368378928a8970de41bd89b9177a2722a24d08f12bd33160b885b5003a00441aa8b4b06ce070ca2490172236096c10c8cc4a89305c400e8011010e511c7b4837506f21184713544782e200740088087288b0dd41bc8890a8871ef42c9491392260dd41bb8463185550fe639943e86af079c1ab8364a8830f947ca543f803a0044a1ec087272125ae4b5853d12d9251e4a392ad129d50ee1bc837b239e14ac0e487a9055150de1bc837b072d50d60e19122a86301ec0c2542784d610222b1c56327e54e561a292388a1f143c6f3536d83c202d43eb88a926d93da6341837706f202942124f6786ee0de433b84249c4b0dd41bd846906fe3df2684c677083907be3d38c6a83d3266c0108375002207a40f7894f09ea04246848e251b72126c6854e25892e124c68041ef929648bc00e837500220ddc1bc939503de16942298087129a0dfc1ca8e251ed20fac7b3539592960084008837906f60424684846912a214ac3a989550aae4e52684c37506f634246f284a11b6d4fce0b191ce83d307a41b3539586fe4e529dbc5570a7e27e29cac3751b714e461ba837901993f7e0528fde82231c1c81c80df02214e0e1868362a6f30c3438882f9038239029a5c6ab245a1a92988c5af0b7618a444e472d88861984396484583be42fc42282e0a6133fa48e252d5894e0aa2955c1ed06160da2529ca531e594a660f88be8a51f471462482aaa51b1ecc291921296330d1458c52738a4205ba92bc1f11c81287e1588a1ea44f42a423252138d8a12328edc4f10af947461a9828ca37f115c35541af8e0a06ba1dec7bf0c360ef28c2c1db0a7a440a438c871231545ee31083bca2cb026c22b80bea2b70a4456043378cae0cdc13d51218a46134285ec119060a47d283fd4012721320e6418366a07f1b0437c4f71959a0ad45144f03a68e29da728c3f107be3aba6bfd1c5281235fa725c5b1251938be384811b207e46126bfd00d054d333613b8284998b021c1464cb98dc61ba42e64ca396fe11145184ca1a38a4032137c70f04431c6c18e40038522192c110800304dd324e0ce93b2991f0d54889457f8a1a15fa644c3a50af12f762e08bdc9907070c155442f885e2bb2640c09b012a0f52613c07f184d317e33c805c84e30a340328284800b0c8400282709637178c58d4c4d823640fc91343af8cee0eba625c0990555100e201838a987f026c33b845710c130ee0ed853d0b31101e2168406986b187c3df844922b5309609292d497eb1c6c9a54aab8a322aaa5eec27721ad122606e8519095a12245dd84e10b822f72077c3d717a603ba5eec85703a52f6632a851d07ad2f56205927897a7015c1dd83d2979b01ac20783d2978b16ec2d98636831b147c0c685748087010c1ff8d7a978708ec86f804905512f06955840b1ff6002400592730755033e20583aa8087010c20080ce977f179c3ee404387da10040214bbb8a321232021c389071616c46c18d7f0016010c63d8d8086271c441894bb9862a489253fc55d030a1fcc53f8284830b05541a28184976b47448194bb3852231f25d8c58d237d2ebe2dd85b30c792eb61aa836697531b1c16a4ba18d66032c92b4a7986b604643f848898daa197c3b844aba27a12ac44488a48a2f166453c8516973b0d1c8544b9b8872321a5c4c7550f150a7e222829e96970d541b14af38f6e484a354d1ad21be1aa2559c5af0b761be2121c2431ac5188e159866b0f7e4db42278622890f146c2434aaf8b72170416993ca95134de456c4a4b9496394471883f11c852a1e55592ac949f265405b8999264626721fbc3f707ea38ba526c0d12861292e52583f307fe3ef2525cf8d07f23dea524d31103a528fe2df85b70c6d1e7e1f8879e947b16bc1d64a0f8b7216c431b4a0584062bca4f1c6790f65269e2f389a6913b43e435248919c4e1674066488d8032002c083479f86fa23c41f983ef1c951e6e39c91648f2b19c49c141af8f7a1884181821d221a448446e81af1ee11a8e2f08bf520ad1a06065849d0aff1acc239454188ba082422f44a7a18a029493c44518aaa076c8ed44218a8223ba20dc34b21c5105e0e08368882b227444841bb8dda1b942e641b78d021eca0d8c4270b0a1e540dd81b1036e160c2c3879b0f3e11443688415082e106c5dd8bb909ea13cc5438bc308422acc9db82ff243a22348558783178910862c3841b082a) (q (ReplayFast.packedGroup 6 0x1674818936e93630ddc1bd81c709d606fc95489b30202141c4d8944505020a0ca1d922f18c241bc76d9448936724a4080837706f607ba4d8c37506f22e647ac8f5507c63d8a4d7c01d002205c40438981820224a40b8857d272125fe4bc898f043a257a4bdc1011335252e3dd89f0835f02dc080837506f60dfc0d78f7d08d227540de89e718c2186c7c1493786fe252a23cce2908f238f2498c01d00222bdc0434929863e245e00e85c302be09ec00e801115ee2eb41aa81e7010e0a22489c1c31759172e23484d8885710ac898456f86ee0dec381870528d907be0f785128ad71bdc3c3451386f20dec29992c30a55143e2528e35033e39fa23cc4991c8510667e08f8509323f220d7c37506f214fc1e1837f1edd041e6dc8dc7076637b2080c0b702024aac23c4101820e143c4d1847909e2271c0808379089610c4224891713aa30fc4f74101820e11e427889b3138e143c4d1837506ee106461581011ed226040d7906f12d10406287845d08f213c408389d50202143c4d187bd08b615bc4f585390b26228c436889b198232f44c089bd0cf245f223cc101020e143c4d1837706f615ac95685130b9624a4489845d08f22eb2489c56f084e3e8c4da9275114621b41bc8c3f136233040af897a8b97040428983770ad60de41bd8cc3255a143c4d187bd020e15bca0685cb0c1e244c93a88a711462384436930f136a26c4660904112f5244e3de8937126214e42c988a310da3304a3545cb8d56144e1bb837b0ad64ab428789a3020215bc1bc8c61149e330c28989b706ea0ddc615892f1f4626ba289c7bd0b020dd41bb8fd50b96244c61588a303c224bc4e789c912fe26bc4e2886d02321c14334808f0f9a144c40445cba4ea4ba448344798b9616d41bb83790382070c23c842494a3077c8e64a4f8a1e040457b846490b3175426685f310b115ae284850f820e04042b7837506f215ac27689eb0a1e06f44ea83c31ba636cc1fd8dd68a1f041c27689c713de186c080856b09da271c630856f06f2143c6ea49dd8cee1a921b2c1ed06aa0d92083c107191e04024dbc9b728ce273a4dbc4310892277249acc5f0d4923961bb837928c5041e0838928918f1ef449a488fa252165a3f5c35906ba25f22b7c565286d041e2b780110042041c4a287eb25ba04041ba837906f615842b5899f09a21b444ca888f121e4fa47b989a518c2115430d854713320f0c7d0488fa8e226647b481bd12f2269415988c68fd7040421387eb134615ac90e47eb884e0ddc1bc8445111e243a2b7c101125226dc3f584270ade268c4728445121d2396213856f13460ddc1bc888fa6d650423f5c11b020215c42698a51134615bc4ca87eb26ea243c9f48455134a47f44cc47eb932a1f943f587ed111e23244728a4f1ed206f422a8979134a243c3dd82b32785294608d837506f61ef40ef833b239a1b4499849b785fe0d5a463c7bb118d040608089aa834b0ddc1bd8703136d040605b946528ae265427d89a328aa1ed40d28a51128a040421e938f114e23843958621062a257a528d4550f6a15540ed913d114e2384395862120de257a0d2c4f1133a161427d89a328ee51543da945906f20dec17f8101128a15540ed913d11462024a3a890f2366264403d8bbd28a206944cf410189e226742c2899528ee51641bb837903c60404528899f087a4e3c451886d10123304332899923221092a32d477016e51543da85c70b6a1bcc1bb837b1252057c4bc946528e60c147f2898ea8cb24a4a2c802106ea00441bd84ed133a161408d8c73020e251426881d70b3a51942af8999133e055c162546586ee0de49b59465288951ce49480b7134651cc284547786f20dec3a59476a8e71604a2a87b528b20ddc1bc837b255a263c4ca81191992243ca399475101248fca3bc74913222ef44cf547586ee19ac33889a5190a2662a39c7e5217951561bb837b0e061c14a2a5407860e02da20cc5b50b7a1062528c56727e527c630d8a5092ff0d744bf450f86f627c44f789eb0c36143ca03547183ba4e94999546f88b21a9a883c345220d26de38289b692f70ddc1bd897b255a26024a3c37706f61c0c3828946858b19c4162546d93d64ab44da5183a3062292a35c15f124551a68de8364a8cf0ddc1bc8427086e4dac4e25465803a00442b68086a8c7026c21254618e961d244df4d3d848234f21cac3952315517e146945d850e0d1c13d49858566057c49180911309516e1bb8c8500f6246a45dc07b117551661ae945782be25e20e5c1cb0f6551564c79453a55a2672975c5e325d50bde38882f6a8a30d0c912497f82be25faa27c969072a2592111c5f9044551363a089f38f4e1e1a4dbc9b7255a27caa1fc35b06ba25ea898c53910dd32b61bc837b1959331613d828897370ddc1bc8d08837b0ddc1bc867708a610720afc1bd02be2e6c0f8836703e2005c2de9131241e390411d8cc5213144c605b83430b8e16d43798011004240c408388cb06ea0dec4a289ab132224a43a587b502aa075c89884d1208e01cc9d889a50cc214d48ab513183ae26ac55d8899133540c600b85bd255641bc11d9099213a3316140904697372bdc0de45618ac250da499c503256a13aa0afc15f037924b62e3802111f30b447a5484d810647420dec1bd18e62512163c1dd058d1fce0f3920e837b50fc4878cc51196) (ReplayFast.packedGroup 6 0x3864bd810101c2047629a8419286e06ba070c0e1034a04720f7c37f289506963a985b50b8e04041c1856a823b0dec070810106ee07ba070c97b00be02dc08085c70b6a0dd4070944b08420dfc3788573282a27e2070c18701c225ec02f81010b8e16d408e89c1139a0dfc0d28755052e15d41a8856a852f27341bb8c85003a0dd4008837b1c4a27b4956892d12a6021ca2d932e834b25ec05b81010b8e16d41ba86f10ae650544fe411d8b06061c0708f67039202241bb8c851ed225ec02f80b70202171c00b85b5003a170c2de801106f61ef42c988a311521f5c21086f10ae631ac28086fd0f4e4ab411e943f023a01cc04381a513865184488827b12fa1b5c40481e101660a4c77841a58b8e00841a69012823b160c7b4837506f206942888809023a11a436b8499130e0a5c76e44699f0e0f9c72644218a0a245c1c0c755069e1e1a070c479133211a402f81010b8e16d41e189bf0cda10841c080b70ade1ef42c988a711c225ec4fc93a705fe45bc070442180be26fc08085c7004210842ba40e180be26fc00e837500220de4327808701c1193e0f1834d06cd11e64fa83c313b111a6080850a884323e42b94187830e26921b5c3e71ef50c7e1ba837b08f106be4d98557035e25520d2c37506f20dec7cd8f7d07ce39120c3c97b00be04042e385b5030e0c7c0d2836b286e26fc29f86f708d1069618f818712f6017c05b81010b8e16d437881a513850dae29a831f030e25ec1ba837b06d61ddc21090a100be04041ba83770aea167482489b88843039c05b87bb00be0dec2b08c71195a27044a48153037e0724221890100e601ec05e891086d71e0c1b593c719590dae08090a108410c7e0c381010b6a0de41bd8bbd06d6193c3af831f08421e647a5431f8ebe193c16b837b06f22ef44bd81010b8e0dd43bb831f0aea3f8c7a5475f8c9e0dec1bc8bbd12f604042e385b506ea1bc42b9857b0eee067ca22464f86f60de45de897b0202171c2da864f0de24edc234464f8202171c2da83818dee1d541a7878886d7061c1c0836a88d30dd41bd8f331e521264786438186f60de45de897b070211a44cf45058202171c2da86f688430dd41bc857508423c1c78e83f10b3a419a210c37508423c441ed859d1e4910861ba837912860f942ce8f0887030dd41bc837b1e163c5c1f28f2a86d7263c1bd837728a5069636b86611e71061e4bd805f016e04042e385b506ea0de41bd81870e061c141b58bbd08424edc37881a50dae19841c08fab1f1a1dc42b94421830e0dec37e810106ee4f34635436b86ee0dec4de92ad1359061e05b87bb12f60dac0c38421088614142a585930a1a229c470851300be02dc3dd872b0c36512a289c2ff16950e0e02f83828a0b061c1b5810106ea0de485089310aea0332210c15f13062bdc159891a8833152c29f89f487070d3c4c8418786d602dc3dd897b0202171c2da837906f61bc40c38bbd276e15cc1c089fd0886164c45388e107061a4455d872287070dd41bd841887031b5c9d641878b8e16d408086f1016e1eec4bd805f06ea0de44e089c30aa21b5c3308fab1f1a3f240c385730e86144a1b5d3cd12f6017c05b90a920960d0c17f836b068e270a1b5c66113964c3218fc34f2151017e02f897a85ab0de47d541878aa20f6c1f29183271d017e4da85c70b6a040449486f1063e02dc0108017003a170c1b583750b7a0ddc1bc837b0dae155c21082d502be09ec11e805f0202061c494857d136a02dc36b85c70b6a1bc41ba83790a0a3fac85a8f7507da38c20c3c0b71252061c4da8421128a0c7c01085c705aa155c36b85b502021bc400b801d0b860dac1ba85bd06ee0de41bd815f04f608f43af805f9f4a3f0c7c38f911e7a3bc477386bb01a20e041c185f90c9e017a3afc37506f21674713850583463f9a210c9b50aae02dc36b81870b8e16d408089290de20dd4210850527e624dc7c345058a0a10841bb837b255a26d42ab80b70dae1ed43a581870b8e16d408089290de20d643368563129e16143af88090cca0dd41bb83790b3a10744a689371ed519b61bb837b255a0404280450588420ddc1bd92ad016e061c080802106f2251c2b192c10cda14123b8c3e507b60cfa210c37706f64ab44da80b70dae1ed42e385b5020224a4378899d0842267a3afc6d70f6a1d2c46e88ed23e61d7c3ba44218aae1d2c1ba837906f611a42108f811f3e226c1f288ed0ee1231e18293b8835f14d49f993b6830f06bc1a2874b125205c408089b10af626cc2e385b50de202dc00e8011030e231ca2289b7010d231e0d78345016e1ed40aa810113ca076c6d880731301061e3da837506f20dec36b8fa51f863e1c3ba83e70936061c47b41af925205c408089b10af626cc1ac80b7034a27e40d789fd0f7a231c8a588a30cca226c65e89e111ca26ba0d7c10113d205c40108375002206bc084893d2632274a0d7c10113d227e427a81af13a526c64d8874b136926ce2ae855913d126c64d9837906f626c43d385330a5606fc29a89c5288d26c64d989b1239e511c29a81f3138b4aa44da89b7816e1ed44948101273e2aec17f877511e62384a2a8726936b24a44d549b1936226d400e801102e250f24dac01d002205c44d8808713660dd41bc859d1c4d26c61bb837b038e13ac4d9858b136214843d981010a0e26d422c8b5e936b)))) (q (q (ReplayFast.packedGroup 6 0xa8c14348ef8056239635a8e82918f032435a8f408b6f16dc2df863c8fd71cfc8b7466d83b619b23cfc4270f3d090e12082428f1f077c61a42bf8ea60afa364c5e525ed121e36484868f13130c934477b8b12278a3bcc453260d06c60d88c088ee30044147801b22151d7e1ad92888ebb0c04816454d868a1532378c1db220518960f086248cdb1ee45bd41fd83ae4e8a08ac1fd0229193e1be91988c8f2e3461c45cb8b0a47622e3c1d7217d170e30290b88b7b0c1466745b5835e345a2cdc3530a0915be10e8d328adb070417e41418f7205022b5c3e91b71158618b83628357079c0d5443b9fe21ee42cd401b92ea08041019099003510e60ff8201211d0c9615282dd83860da200dc2dd12ea158400d843b08c10b7621c895b12ea48f41018201054a070c3d487b120b607fc2db920f26b6098a16dc32505b60b748a0443b8402080c82d443992ea0804101905b12ea15843c8856b0ada10ec48e843913b515b62db85bf047e07fc100863b15ad15ae4ba8791003627ec48c82b51ada10ee00d89750ac210ec2b589188877006c4ba8561089e10ec4eb456b886e24522b1d1dd19a9158605286831409150e0ff85b7040216fc31d873f04bd105620a88ee8037080c1008975054a48f40e1905b238a1e442e485b70036144422f81ff0b6e080c00785a50ada3fdc9418e268a23508c9fa450f89c60eb220bc41705e914160ff8203050911e618c86f488d300440619119012e4622218c77b0f1e1de21a4c34902e510863de910c883300448ea44058d0650221bdc4dd008d0de601685df21750dde04d925a86eb1cc43d9436b833e0d460339180869b178c2ea8ea483df07bc4fb8f1907b63c320f7cf151e460f8c78441bd80221d643ae93f0834b45846c486bb1bd5061e299852d0ea615f20afc1310e364b6a070ce111e0e0ffc78e401d9b3e0ecc6d5401780221b943768e5c8023057c11f85b50b7a005c343863b002200744d1899509f2069430f859d01c1057e008801d13464e844af4011830e057c0088017132a243c4bc861f0c45061e008815f037a005c0c3801d06ea0ddc4ca890f12be25e431183171df506f600b890f056625e2008c1bd047e057c76d8010837b0074908895e81c30dd41bd8de71b7637b4249899a80430c5c5a54017934a038400e831702be007407086350042005c2de823d04cd004600e85b500220d448b740e1802e038401085bd047606f41b5801c837b061c1ba83791b1a36441f28d9a81c3005c01085bd047625bc4b080e11212258c0de8427086a2e6c4b241bd92c6061c00e81ef124204649ba81dd0fd2229c1a6896d09e606f44b4944f1c5d0d360c3859126e616544b88535214250dc4b5893e81c344244ab8377190a259400e837512c6038422c8c2b0e7e0d32070c963080a248408c8377190a259404986710b0e0d6c0c3801d12da47d40ef843127a64dcc3f287e912d225c43e688a709de2bc40a9859512ce32b4070440586ee32144b28671003a13dc27f896927a625b21c1c67127a50dae2da801106a31cfc10c908e804300741868020869b061c1bb83791b1e36442028d92863f363c1d98d9880430d8c1a3802085ab1c242e5429789fe11920d2c37506ee30aa0c3c01d012200740d29211063e057c16a8297030e0bfc1ba8377124624ec483866b089a483c5a5914703ea38dc49e891f1272183c2aa8646863f0074048815f063e3b6c0c389231242007416a818705fe0da469981c1043a0404495431f803a0b5414b837506ee18d471b42d5830e0bfc00e871f02be45bc0488363120e248c4c282af1276248431a834704ce00847ec4297830e24bc0f7c0910039061e0c382ff22dd07a69f38502835f090c69941a582be3b6c00882ff003a16d41b481c1020225fc10c8d131a6609344af418782be06940c38021803a171c01082d326f106964878979030e263c08c87eb05fe451c04682ff132225148258b4b02aa268c48289aa830f0bfc08ec34706c5040638882fa81c3038429b854f12a103864a9854313e9017e38288c6803b017c1bc837b030e03842138b9b003a14345de89bb0852512a00ec97b030e03842e385b50202108437881af023a00742138b9b016e0de41bd857b034a07a41f982971f3e07bc71d429786f20dec24c850e83d30dd41bc8f750dae278421489d2834b1084080897b030e03842e385b50de2109c5cd80b706ea0f6c1ef82970dae3e3200ec427003a0dd40088379219e07a49178b8107b6021c715411d81c2061c2138b9b281903864bd8101034a04740d280e112f6017c05b81010b8e16d41ba837906f6108437881e90ae615f45de89c30dae0b547cf8f75216a07be24d819f1d0907a61ba837906f63dbc7cd84991f490696070897b0202171c2da81a503de1bdc0f441ef86ea0de41bd81ef0b3a3dbc24c8f9a83df0dd41bc837b1eda12647c941e986f23e642ce8fa481c3061c4bd805f016e04042e385b5003a0dd4008837906f603840d281e90a1a2ef42b085630de2270c36b831f010e11640f78f7a83d303840d28187037a25ec05b81010b8e16d41ba81e90de20a5c36b833f07ca28da18fc37508d216741b5831e852f27e41e189e083d3017c0c380e1037a07a408085c70b6a1bdc1c041e9937e0f0c4dd41a5830e25ec02f81010a6a14fc2ac81af03d250dc4df835112a1) (ReplayFast.packedGroup 6 0x2d96a0f932496b31cdc1c64b35a0661422597c7df0f152bc603480a695df45e42844aed9be636f41d98dca8f9f11ec3e74ad7828a052c0e94abba01a389a528c9392475293e2d7823a9493355c6ad83e31aa5061e0c38574940b13bc02349fd838606a24fdc7a70e810ede6928d1f076e34aa0c8c1990322074a4fcc1e3110527de385858893930ba44e449f58d7a17324f8c6a508c927be938826293db163411e49eb81ae008a25cc5eb097240fa4f4ca29140203b450549e79f6a1a4479149e5816e4f7c52f49e38ce2370a4f0c90109d5276e3ab852a93b31eb4353476f82f61dbc55649d782de074a080c10105f617f431b476d8ede1db47de49d5850e0cd414645e18bc2331a4e9c7690d45273e911927c939b036c0e949cb8e0a26f24e4c6c705a105a6577816887b319541ec45278a4e072a2ecc5d92175271e3ab8530938b1e9431e41bd837a0e320b4cfd3169d05960b481650045270e9fe843508962bb24a1c6ab226e030a1edcb2f12863c741ed8f109383115c80d49bf825203924dec21d06063e9a4ddc1c3232126e62ff92c6936f07ac04c81d2936b0f343ad8cb5084907f60d981fc93670e340228e329363013402481d2935f07248408fdd0cf6108a4d6c6b312c505e60138179205d26ae39e831c934b38e496a90c4900b20144d28e91093e39d24d2c493092a39f2402c8051d2d268e3de930f203e42f24cfc06d03a52676388934493371d2c1a2845093330f541e986550a5d25261518fd692634de43d886c7126101160228948925f01144974937808a24da47cc04511f10dd60228374932b01148b84991808a468a4c7c04520fd261e022928c930b01149094983808a29224c0c045202125fe02292c492fb01145d44489808a12220dbc045036d246602294289213011461448e9808a4d6a3fdc0450ff51f2e02294008d8b011436246bd808a1af23e2c04526bd1ece0228fd08f630114a02410f808a043a3d2c04518e91b1e02286c68d1b01148f2465d808a246206ec04501b9163e02288e88b1b0114872458b808a42422c4c0451211123e02290268797011482843ab808a402a1c6c0450f65074e02281d286370bfc63f911c83a301144a483aa81eb131492c40c58b7616cc31d4045808a0e3460a8be707962ffc25e868d180e0fb460e4045808a0e3460a85890b16307c5f88bff0bc600bc0e88bed0636123c25f84ad1846303c065858d102620443f088b7018a03d22c6c38d182a307c5ff8045238e2fc2247c38d182a307c5ff81d117da0c6c0228bf10b12162c2ba8171091e204c8e3448f8b1216343f092b301e10c6e1c68c15094a126c61187cb181d07461c6848f1829071640687c52525031635c905680ab055c8c240458cba0e3460a8045097e0e3460a80450f96163c12e81c504ae031402a8bf903a21ec4155858b181e126c5ac8b65160e0a445fb87a50786301a022c58f008a16242c68503063643f2022cc2300aa163c12e8c1904ae03140e284910f620bfc1c68c15095a303c02290d11815011635980cb0baa00b41c280451cc22cd4429885b10fa1f8c4b1902f03ae313202ac05517fd163e1e590c317fd0f2e2c5858f0796420c60e83e5180d0f2e1e58be692f71acc2bb43cb87fe30721cfc5bb0ded01561c6839f1829011602281f901960dbc2c5858f099a2164429864310fa1f04239805507960f646034979834615e24b8c009234919160d092968a77255c2aa853b15491716300863a805300a474143eb8bc24012059c8a90fae02ca1eec11b14a10e361ee858b0b1e0e341e843dd87d616242c7845b07b90fae3d886a50c8a163c2c585c507a20fac89b8971197519162c7858b0b8a0f441f483e30c8a0fac89b8ca492eb255c5c145c5871a0fac2e2897119760f8c652497187f60fa464b43dd87ba0fd41f48cb287bb32ec1ee8cbe8b8b16c42e285c1226e22721f5c971187a0fac65d497188020fa4619438d8b62162c2c7908307a60e344b88ca5080230c24b8c3fb07fa30f24b7c7ad247525b61c58389001240ea4b5c51d224125a648886a692cf1ee466444d98e121362002c6b50bb21dac32586df11a2207c41a800492cb035c64949638196126c2384961895e0952132c5e50e7609924afc5510a8a2dda4abc55d154d25562008f1092a70814100830f21ed254623284228167078405948bb83b21574a18459b8aa622ea288c59b0a21253e36b80ed1a2125362f286f89293013c62249478146008a0adc1e102b525163c186c12602438a44ac44f03c2453a1cec895073911ce0658472927f138c0e5493d8ea61e1a49dc6a512731eb43a049378b9a23a431b472d8aa21cb2433c1dd2146219a40dc81b044524c632b85cc925f180c9ae44158f7a077c8bd42d5882a0b52008c011197124b60089310925700448e9492980222f720ddc01103751d5e00887568bdf00442f7489d802222720b5c01102d50576008815c8fbf00443ef4869802221a2385c0110e15248e0089424924300449f842c980220b2246bc01111ad247e0088c628df7004437d491d8022488248dc0111cb903ee00880fa9233004482a49178022435248ac0112311244600890f8921f004486b490980224252483c01120f124160088fec8243004409041238022048a480c0111fdd008e00880228b9b00442e648f98022409c32b81ba91ef)) (q (ReplayFast.packedGroup 6 0x7bc21380b90d42264465e895b068230cc8d88a03003e05bc6e084eb09a21bf429a847686831644284850b09c2240426889250a6a077c4c58595114e238421080b683df44dc83789c103e201f49e489d90d4e0d0496d805d281207ba501c16b004615e45c6495ba1c213740e884e3002a134493981ca8b871424040807d01061aac8df922904c602ec1009279120213ac6e08c6088d3048418a812108d2030c22b825d050e40349948ff304b6442431a860f0b220bfc2848353123e0e348c386fd23de11de2c880b72136280a234c121074a0c549fa81210b2214240f8904708571a9406184571fe602f42e182630426085448e8c5111390e9618b812195ee04820c4c50510d21cec3c34121a13a10ac0c485b71f1a07ac1a1837712b601cc041807d01020a04141812122ce437c1d284271866054c2db859108ee11a414e8db088d347bc23491ea88ef15f42bc846989e205ac23b91b0874b10ac4ad828122ce437c0c485b71f1a0a0c0f58377241641c4041859108d2372464483a523de0a745d8495b9f1a07ac21581892416183c17f80c322fe4c8421380951902517401d8c7312b613c4549853501992a4e05b87bd2886229c470910d26721caa528ca5119ca0f946774a5187fe0f9c6eb495b8b2215f4066406d80da09ea14ec29d1ae110ae4ad8a9313a23e345288a9300fa020409081eb09e20ddc84e80810b220a043559167267a30cc1a386a50f8a46b48d8908f02d610aa549ca511f1a07ac1bb917f1fe60254549803b097a12bc4cc852d213a3e340f593211fe6318c84783770b222ec61a3842a95273e347f9917f012a31cc0f583770b224cf43529409090129467c681eb06ee06242c8850114a200ec1c4838b233e25b414385b3267a48a40068ff318e631ac8069187091929467e189d114a12a367728bb1220a2012528cfc314a242741409167235a1a92528c6ab1f1a051c7e18c3302a61644041857d0172109c91481890a0207ac884908f1df63f4426e909d00e605341a182811fea2a4c546847914a13f468d88c6b01ba24527e1c5911f1a07ac1bb917f012a31cc2be86a5281203327c6c31d0313062439f895b83fe0804847895a83131cfc0c4491f850e411404a8336831331cc2c886a5267a19cc0c489d100763fcc8228c81090303341c1d3490af1062688d86a5235a42741a381f127aa115c2c8908f15923eac05c80811f1a06241c584ef0705062639e911b0d4a46b48478189113a247c215848107053eae4598fa786520a1a7d0c0dd1309329e19b828694a3329c3bb458f8fbe0e3203bc63500ee48a44968a510b1e00421a0c34121c11c5e38b838c9f3f21a42c54f9396be26c27c8c73f063919b61a2866c9f1b4c2c1664f87835e346a7becd2504823502121c679235906be0d78243049a34da7bdc86913013dd619982ce9edf26c411c4f6b87be36ca14ecd45048234a2049c7050f6a024c10e874b05393da628d85729ecf1af49294f638ea60e326e6c7a90f150b160aa82c4876b0ed46e64f599b6e29346bd4f558a121c6c4564f418b1a08da795cc531e553cf65fa90c525593cae862921b074d3ca60dd92689daf0e344c386c512d63b5a791c16b0a593c66482802303a6037c17e4f1781260a72785c4ef1e0f0e0c5644efb8aa6152c549431b8636480a77bd08f159110ae5638acb15a62b042158ad08e271c4c1e54ba989422ea2778c15f0a11372e6f08dcb076a37ca773c64f1b793b6e48089051d093b5e32a87609d4b0f547134e978b9a1c5436393ca9d2317ac7fd4383959e2b145608ad307062b2a26bc23709ae08d2742c5fd0e3939fe90586a49cfb1a9c339907107b539d60168e529cc347bc4ba4e5d8bba466a705ce0b00863bda718c71505f138be2f78c6a9c531804140905a9c4b073480782aa9b8f42bc6e084ea844308842844dc3829a097a65accb504bd36c67fa8a8e9b331e948364ca7994e2ec49b14d5ba1f6486a6abc7bb0e55340e3de87b517c1338e0f88e78999f2c345968b5d0f2a2dc2661c42916b93306583938714bd26862ef85e313423b5a65fc5e50efe23a265ec5e50d7a1bca501c0b714da29545358a0314e932ee033842499730a0c12f4cb58c021eca3acc2a304bd0f2e1c683cb0eb111ae235924c99671e9c32d8714995b13bc0854b9980262e62652d033008d122e362848a992f053c0a681a69927104c0e94c7598ea08f2642d04b08b531d6184826898e301141d64c63936208d2630c47b18890cd619a8c3c988b30cc3e5816e987f07940d34c3d8b1a1eca61ac99901991e063c0838c986702ec05c81d298631c541c64c29854e0aa40248c0e9847012411d4c1f99c6338260ec04507512ef62be8579095a2ef260ccfe9251d15068e28540982b0a8417e4c0f8b1a08ea605c2ed07192ea65d48fc8981312844024bb1900a129477247598eb2173238bcbb10e2e17323cbcb31060a29ea0f4c1e90a15056e95a84d109be1422020c1e102b61e5c0204c07816e2c949928b6697ff02dc53d91fb1661260e2d1859d09da260a5fcc0111271043e08581ed021d2fde06e848a97e31b1438e47199a1a34041d98d028e2b1c6438a85cc97db1dfc1c64be78caa0e32367c4e10d9d2f7623d80e4975312942518f84973703743674b99803204ca4c1c1d30a0e260c0998b8d81ba13425bdc4e70a11) (q (ReplayFast.packedGroup 6 0x74a5e3c43d178d38fe21e8b7e8d1f1a3c7984cb3832e063c0e94a8d8f5a32ca402c5af223d0f8605b83e1016e2b141828a5a8ba3451c043417b82f617421d5c3ab0219125e54688050946125a718cb071c2f0ac45b44c89958e32245694e1594f629542048a689c272d4c599840915390f8618383e09c230d54146416782ce14b25ddcc7b0b822eea4e6c5271f41037e06f89cc9c1f02dc7078ac90c3a2d3a707c62124552e3632883d693af0d7c1a389d692ab2e3470789551e192e365c683fb07fa385a5c6cf3107fe3852070cb8d01c12f3e4f482b51e052ade74d8bcf156d36c636186f8989f0d1c93e4be7a79e1af2328c65117cd0f661ec8c4f0f61356e2dc945e885b2b542168aca9a071cf485b4c8995b219b45474c619ee22da2628cc4515aa284c1598ac0988b311415782b51619311651882b1143925163888944986f0cbc1694c09865e1c1a1f0c30314cd0f7e60483df07c2385a1efc3f907be3842604ce131e2a0fb479243e187c23c725e7ce9b186e12847e34bbd9afe2d225c6cb8d2382385a5c6c3e517192ec698491ca97432f641c64b8d87da383a51fc277147d2b765758add15ca266c5484b5b8b7216c431d416182c201b25a4c0570d1249f24edc59d1de111f623e89da957f235c211422f845e1bea55bcf8b09463e0a549d0af0b1928fe11885cc928b0c34a1040178f22005a495c4b712890de62528378925348f449544db8b6224a2219c43309b5246e3c8891a921f1e4448749c18d963dd24dec7bb1a0526d60ed90c68cf719ec4da47918f2214424adc519096a16c41eb80190b6612324a1c609071922660eb8898923f1ef48bd49058f764802444c49d1741150e2a18a3e877b11241de47c5a80e2b52354c7bb111111de1a28b4888b312c493143dba3d611dc55b42c9960e0abc514401f803e1164355801f05921cfc82542c9803e07cc22c80c128de19cc6408943278a0b2402e83da8593007ca3781f308b203043398c811382250c2fd93c50d0e44bc31e85e90b9e02a41ed87c5057a20c4406937d26cd007e48f801f25560b2484e45b78d42072a164c95b0502459c04182c90d52007c1a385b7137a1aaa2dbc1f1068e007c4ad828122ce01f4040808305921aa42db8905131616bc4de82c90d52007c4ec9342937b02ec284813117ea431423d936518890bd6718820105e9256e4598ff312b60b2400f9229267a0bf44de81f1208e16344d88e3e937b256c14681f1208e1a941a38faa92b7007c955801f0d520b24459898b0bd2256a4c5cd5b0c79256e00f828705921aa48239329051a142438d8bf5071a1f4c0098336923f495c00f4897850e0cbc13d42c9803e495c00f92ab0591125e24b8c091f011f166e787c51dcd0b264e082c890df21bc70b91631c2521be4378f0907fe3c92437c3f907e63c42164c2c922dd1f1672883df048234fa164c7c5003e247c03e82050102241435482c910de30ca164d09d068e40e43e28af704ca07c448f8083010244b400f807d040a372406086a70f4a025c48e867328120b2464485e727d921be5d781ad21391f1648f801f05ca0ba403e820501021aac05c80bb1e32225c4828c3301be054c213933d010601cc354909d13a21a943e28343068e423c7ab886f02de14ac29a8db115a5247e48f916e924b004c11c432f850e0cbc146491f8d52007c17482e5221242741a380c3124a1a841c68909001a453448f4925803e07c484e834720721a9433a8ff303a23f92437c4dd01c6225c48a46a9a756007a23dc50908f64ab22e1d137007609a2234c477157e155c55b401f803e45ba215c3e51e8d0e9636192b886ef36341ff8d9a858b4b4c6b1401f95ee007c0f98459085601f4162894326fe1cfc1bb946f2812317c1ed42c5803e1164162946f0d5619d439f8116858b007c22c93c50d5207cc917842b00fa427494f946f0d56270433286730cea5024307873f226e0c745af80c109f613d40e88089074a412405b82c5158a2b2c9c08ace858b3df49bd842916462d841628b56874b425c6fb93691b9d0b1638287b51379007e2158083003e11a439f909d068e4ec44e08b0b06ba2a9c1d2906f14ea2cac5c180b7058a2d6a1d2c01f0856020c234873f213a2a9c14189c127620c7486f8ad30b8613c41d245c38afa11dc14e446988d2427223bc5590aba2f3a234c46908560a0c8378317068e170a234d09d0856007c140828322ce1a948d68468885710ac22c80c2885710ac84e445787062ef4893442b88560c54215917f012a07ac9909165003e115c639847700762494a04886e924b10ac00f81eb22ca4c848bf845718e611dc01d86a524163204437c3a523b6033223bc34722fe02540f593211f5639fca2e445789ee0e961d28b4c8857427423b801f01863fcc213845706a60c5c1a390470a122c2c215825d050e247c806918716b62cf44ba886f16ed10ae82381f127ea10aa1d2cb5b08520e92240c2cd18a20b3a23bd09d18e60c7439f911b1fe61a9499e867303e20d1c8228fab190200ec2404469a11e2b4a162cb3d0b0e04643da870503ae1d2c16243a596b62cac585879516dd0d063c6893d0ae9007e57b801e83df3f5c00993fa803f007c84e41219d0a0e3200fc1210b220bfc234808300fa0204140828322ce0e9483781f1068e270428585090b86183c315825b226e) (ReplayFast.packedGroup 6 0x13b48eb503f86320c5431f466d945e28d4505866d144527f605c91ec935f108c4d789fca07700248a64ca1994249f22acc5570ab22ab2818ca011442282c51a93eb145140b618487b304c5409e54c8a55264a2a9a3b8c7710549352e1248d4aa03f093c6945013969a29ac05b9325164140463358b0aa0172c7c53493251679301e6038a6e93df3f4c8624593861227ba059c0b30b25401600582188e4f1ef43934ff18b3a125a7f7c24f1a3d3fb60f993209fd72d4c2ae8a9c98974714625845e9fc70eec02b8fde93ef080c11482a313ed3f76131831124e13f661729286940702ec5018c32987f4ecc77180d301aa30ca20fcc3f01364b2220ec41f083a028c8cb4fd3877649e4487935305493f4611e831104712f8e9958d6c97af24748bf4b95951e01ec50949bda18a08d48d68049084922c633588b0928f26f43dc87bf17c5027e04f894697272e4c5ca870917ad34d642b8d349f872d3c2238a24943710fc2208a1a8a7f4e2429642d5958a2b1c5678ad10a7e0b52549ca9304712a562ac855715292af62ab85590a7e2af234cc61d0d313eae30e90649f43257c5c14f8d82c614b27c5c61d12093e1e16793cf13293e063d387ad0e2d39465548b87068a2cfa651ce5119453dbe32a90709e93064c2be4f15a16636f42008ce09df3007c9c94a89951202da38ac3cd0e293b46005821324160f5a391c7bd21d61ef43914dc79e023be41ff8e0c9ab3131c9294d53a38a502a0e8c41303a1353e76c82231e0935264838786848f450c1234045808a074c0e8809f00450b7e38a82de933f01a44cf4d219a3e0ec46904d4181ae24222f7c4010bdd0c7e18f8d8c965f007c2888b2e9a6f019c2154cb98fbe1e1222ec4df130d0e0e2ce8954848f412c1234379803e388a123ccb918e60d8c1a3835506f2099c1c182471a6d0e0e00f851108ba24b41bc92290e821a9433981bb0cee099c1b481bf18e60d8c1aa8383050617b410c92b900161b044788c3487070de435586a5267a0da40e19017037e31cc1b183551e923d5c1c14247848e094c6a34cb988ba0de43528cb904ce0d8c1a38c731ac634dc8a28f6f23fe0a0c1ff8f149a6f007c4e14d35881e074a66cc77f06e932e600f85110ce619d45fc4a4786723b421bcc45d128a0de24e1caef14250de622e863519723a6c1b481c3202e079c0ea83630e7218bc314871f003e14443998a4706f2284c4e186a1037a1624577cad9158e2b4c5748a8e9387007c28886870d4e406c4888a6113861ab41a390891b6a378c6f08d4115de349413e915b1ab12bbe01792f51d062b645638a8f07f60a44252847686f306bc845914d068e4c4c1bc4a4788ba18d465c8e9b06d2079c1b187390c5e2bbc35089811382291c6998d6105b22b12523c1af2116291a577c6350d4e406c8248c49132e2bbc004897109de1ddc8a681af159932e622e83690386405c1b186351ac633646c68d371b3632e4140915b1a9d33667c38d8d1b360a0c65cc3ff19b90de61bc8f6e948f291c7b7412f8ca2418a029c12f00a52bbe26e899686f3091c67a8d3506f2352a523cd771ac20de467c445d9b8e1174133836903820f8491482fa88bb0d8c6e38f8b1f02097c13e8cb918de0da40e1835515de405c63989e5148e117466c8d4907fe354a2f7c3ff1b711176350801f0c56144422e838d0eae3e3222ec5090a22138c2f784df08ba19ec7c6c57912a9291e00f86a7203601745238d6c9f170d8c1aa834718e6007c5128b4d153a2d4c4da88a520f622ec5994cbb80c232ea66cccd7052233627c2ccdb07fe35d26a9cd3b0522354a6a4cd490522357a7c0c50922f20f825dec07117793d160cf918080a7028c0294dc7803e371c711c6ab26b21a926e3c3690386405c0f381c106c6007c2888e230d420d547a2850908ba371c6378e1d1c36102c2bc92db079a17ba6e3c509068e0d541b481c12416371c7a4c287189e38726e3c5e90c7a1c5c2f785ff1b8d3d161b1801f00e60a0c65c8f8714b62b245698a1314ca02da79fc37719b9388e00f901b1476364a1c1c3830855388603583d69433110421e8a189c37386c71083fd07fe3d3a710ce2307f63882215cf451e7e0fec2154f459e8a3d3c1f18f488e27007c288927d0e2643c24f1c0b715962b045698a130f7a278a7a1c6e70dde173279fcf4307d23cfa7bac7cb010d386e7a28f430802386a117c679045d3dc65698ad9151e10245634f6f9ace091c69d4f47849a3492798c03322993c9600483ac885f4ffc2178a189e3b497c1064f19802a1b82768c6570ec12b8e575916b15c531c62c68f6e8c0f49e430348f991f21092397c2030e5d314e00f845c91f317fc638472f91f21cba5c8d403035d2ba68d989b4939b27340e945b58846028c3e941af8b6a3e1c0d78ed095cb1e942e64607a2f20e9c629860705f52b6e3418ae8942b28542228ae494bb2b6c52e430186020c1c5c84ae9814a0ab256dcadb060a2ba278ad2a119b93c4658d8d16978718045e14a8394fa0c0c54146e1802605bc4d846db8dc2169c36d4aaf93621f4a4a6c7d3002a2aba397c72f0b121af44a64f098bd6499277dcac9280e29aa773ca5b14ca284a772c66b210d3a6e5908a6b06022b2273fc0df05a539462238443145d23c625f857c8f3f13047b943f791e21e7c1fb8f8507f238aa0c9c19b0326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f34a04848308b903ee5b4866116d903e607d808301f2030a20fc73d25e103e607c808301f503e607c841e91d72d4c3308b4e8d6f1ea43c3441f81f6007c7a98ff3083d03e607d80f901fe03ec04193f517ad14c649783ac88f3025465344338a0a17c46a4441994a2338216ac1691bb907ae7878d6682a3095c13f82a481f702440f580fb003e054431f82d506360a0c91241eb85aa4e7c00f815105aa2bdc1b083471ab103ee07d80c2821f1b5c56c40fb81220b549cf82d501f607ac00f845b11d6325c04d8081021d01be206806e83971094037c06f0d6e072a16ac31905a90c3e39b842516b201bc18742d585aa03ec57b847885ab0b544e88419028e07ac5f489b7003e054431f82ff06162bdc631908f016e2b545658ad9158a2b2421686691da90b5607d81eb192e13d416a9259017a0c2c4488f2d19010b560f58c9709ea4f6c05e80c3003e4b2404a8147083226dc0a8863f01f60a341438337201a31c4298908f06162e7416a441981f610645af84550866007c0a8863f029a2bdc9618ae08867072407d81eb233e02f220cc1c9003e054431f814d01f610648cf8ba50866424c2ce8af715c32b847078ab695c318fc5708b6916da135e3308df28867007c0a881c908322e9427a80fb233e05340f58b5f0b3a135c24b80b7159a2da45b18b55168e38c421944d78392135a5d2c1eb003e485220cc1c922fd05460f5920f0832026c04c8097012a07340e480fb03d6007c18a8151273e4f442808ba5006e08544f58ff920662f4413390e1141e38ba5e8c23d24f218246354ba584d232d4507903301ae3f3444b4419a2fe020400f8ba50a8601f418a841901f6043a5d2cba522fe0a0c5dc4ba5862a09a2570cae117a22e92543ca87206532d665a826898df1df40e549a193423ada26bc0dd09ad0b5616a8acc97ef01bc1ea49539a42365a35bc52907ad0c4e8bc83130a01135e5fb93cf09150e7e2d7839e861f14a45c6422b9f0213aa092c0a11fc503ee07d80831cf103ee00f80fb09fa18fc73c84d701f6007c1858af7273e0d8414183471e8104063d386b7239103ee26b812503d639e43e5801f061e43fc4a980fb0456099c6378100800b00146ba4fc59c6638da26bc4d722253d9630d938c9e830c6c6accad515b21984644495792ae356277bcd710ed235da26bc4d722dd307658d8db89287491469644d783d613c426b8e790506007c18a894320ea4f245af8c63207e30746158ef692872bdc73c807305060a0400f80b9084e0d1c18a84fb12fe40fc22d815307763d9484789bd1e8214a44a14f898efe2012796c5b90b821c743284adb879a1732156c047055a2b6c4cb4e2d9e5a38b472783fb1c913cb67968f8907fa3f12796c40107fe3e0a73cc4fb03d6325e00f8e7889af45bc26b808309ae12f47f98c9689af053426b4f07a03e37b26accaad0aa62e0a5e3d0092165135e01d84d7018600d45af81eb20ea0304257814709fa007c5e3823f0c7e423c1008c6321b224725e3c4d703d613c4060809b20ea13ec18583151e0d2bae5e38f2c89af12bc27e84fb09e20bfc26181eb026a007c2138d59047e18fc861830b211e410c647845b09ae232c1dd8281016e383c6f98aeb1ca219845c18aad16ea1c0c9c650439fe6411c6314d59828e13ec18a8d59084e01cc619815322263d961a18ad320862a3a6acc01f19c52bae6ac8f6495c72b9c3308aea95bf353468b91a91aed2a4656f8ae715c62a42859caa70a8e2dda851c91501792bee57d866115f9426e1e58d40a09b06747714fefa09a0ba43444fa180660862057c1b9015d3dae8d985c69e273dac6de42419ace347c1208d3a800b35346b28d77000a3582787cfef1b7535166f682491a8936ce6c383fb1b0515ae6de856b1b653a061fd83e51d0133866de8db307da33821a6c34d1d42175c7874f11844a4712779cf111acd0ebe4cc852c85fb448c61182a6825b1eb45fa82fd025a0eba3d7cf131cc63bcc3d78ea092bf257c7d050959ada3d1e7a38d928c731cec31c4a5994b229d2840c0110e1606da086c031021902c60ee80b092bf257c29c8b7c928708dc8d690af12853d860aa832c92af15444ab40ad9bba02b46b84ead849e33ca737ce6f16ce155c5c14e6f8a9615445b64af185422bc26acce6f1d5a236c7b04d219bda0944694406b80d62afa001c24900052dce6908d24952b1ce46ac494780924202496c591128d1e462df892c89b71e4426d49eb840a27aa4c1c4f913050b6e1ac82da90cf07645b9439d86de0e72226c44d10cd21661b78858820b14f45be40fd820a03f401140ad815a33aa4f2c9e525ae0acc96c4875861e21d21edca9507b542466ce8d8d09323652844c7bb0d2d037e06f82cca10f323c18e50098a72154c5524fb785461f4a7cac31104c60a8c9fd49bd9fd23f7c4de49c193820cc461e441da012431420e4eef9f2a3b147778fb709923a22840c2a1046941fe11386fa9fcb12cc7f25079944a2d3c1598b02974f13e423249cd89c2137c4e6409f813e108a3b8c2750ee12e965d2861d174d30765f48c1ca0db2a249655067875249c2832c705267114fe2848dc10a7d4156159894b15fd3f4e53b8a010566297a6bec3b31af93cae5fa8f2a9227244c15543a987763f4a050d25d014202941d442cb921e0b2c3b84fd39fa649e42d792e0a0a3) (ReplayFast.packedGroup 6 0x31e66c582531b55314e01d86e0987f18ac134414b863618040d7414581f2052c0a28f748b8b09642e24c358bca4a425accb590c7d307639f8362838b175c0e28cc69817096481d87d297ef09748a64bf18a32015a0e8c5e904ba4f920cbc19703a232ca5eecd4b1be9120681c92ad09012f5e4d894029767179439c84bf15ca40823e3c6bd0f8d2e968bc90c51769278e4f18ad107862b2a316c5050c5a18cc6a449af935e41c2572c77d0d7a2b925cdcdc90f0d1b8612e86e096c717941cf863c96b343ec1234b41803e1444434933c95c3177478e4adf8bce43ea55fc389071616bc79242ad855a3f7a55ac5e70b892a163c6878b073e17b448342b985723a0473b83e91ce128f60698c32941f1cf43cc497b81f222cc4c8437386e625ea14bc0f9052d2786120896d07622dcc69e9048939b2ebc89949c188a6406a4b6cf7d1ad9116e629845a92cf1ee44b388738372452203bc31700ed1136046866b056611321cac8730729223e54690428277077c447813a927f12cc9254901896641a2459c82f01f200c47f981f111662fa40859297007200c400584b3186920c627c845a905f00c401b91d0901b407426392f08feb1c3c4f047cf8bfe2afa3cfcf791eda0fa47bb479587f651023a1c01f26b1033e2ff80ce8dc30964123468f8b3a314c964460b94ae157454246099bca001c67545a985da08da2bdcfe9137a11742754543a38a1a0c60544879b56092469c4483a18a3caa23ccedd17663baa090c4c5021503f69088052812b03e49724053824203f47f988b303e2074c04a8be900a6325c7fe801f141e0f5444840fda13a014c07c80fd06a6042a07ec0fd003e048467140fd8242014c23c80f91fe622cc0f981d3012a4fd404b80fd219a0364977803b012a4f6c7f98c3488f304847f988b303e6074c04b8fed27b6007c131828708f240a41d7c38d05da27b2105d0a90a110486090909c82471dac351412180a603e40ce810b276630fc06a80d303e22bdc5f4879f033a03e49d980d501b2223400f816925de0ebc7308ddc80a74274091805304ba007c0f89211208e02f4507809528bd014e2438281010601f4040812304b6097411f82ff01f2007c39f8543178a0c2457b8347059e048428585091202014c5af905917ba2472029c01f00a6116a090c01f178a0b3c57b85432132020c04093bf2826082c5af93c920b2487448e80e5095a120c090420b803e283c03e93bf07aa42642ce90ed0172007ca098af703e2020c03980f90416141c4e68ff114de2db45b48aa1166e1984264c7b7240d082e2ce8427003e504c507807d07aa2f144d080830c1e124427684d11d0a0e3405b874304163fac2648c1d1d65082e07c801f0152333c75e820b101e20cc15b857b0b5229b4538879514cd16a6335835d0f764f6438292ed221a0a4446e8c79101115ee2bd8a550aba29ea2bdc66b0f764f6497690e705220fec1f48ee8890f44dc0914483890615ea090c6c5090e04822c9c79d23c50f9e7238f7f07ce3e72029c0b900a515de2a28bcb1569059e21f8e3e8247059c09180c288ff28f47fd412395ee048c84e43b58d2a1a3a091c3b502ce048c13182e503e241dc4e043b58612048c1da816724222d7c13181f1215241dc4d885930c110ed6184816702464844131820127922d7c8c680f903e20d1c83b9059205a26c44f6891d215e039423f84830a0d0aee3018b40845b0ed46fa422792da13b42d4416783e20d9c0b3812304c607c42c99321151a182c96380a1242e24fc6194167861207c4091826302ce3fcc82380bd051a26c423c89ec82cf07c41b38083017201cc57b830903e2483c091826304360d0c1a380df057617c4113816701f2109c05b9027201605542bb416788aa07c405c808315ee483c131821b047e16740b38015136208b437087cf15c2017471b8b628f9f03e400f8ff109a22c945378b4716d24bb405b4227850208041138a8d22da246c48a87ad17350aee14083430102020c57b82bb03e20c24039920f0246098c10d8427003e3fec22d85af077640b40a9857781f2007c05b901312ae409c7fa8a7516fe4bb459542bb83e202e4184834701be0204041920f0246098c11f801f08aa467c7fd85af0b9e16c483882bb0fea40b411e80150dc21434276855f0f9e2d6215dc2810172098c100823f051e089c48a80dd15be02a415d44c9892212b458d8ebc86df1da482b42bb834a2e9426482bb105e20c440f880d1aaa082c1b785f30aee3452264cd5d1a56375468684c91be92e966968dd725f6357a5b1ca7d1de52d6607c85070922134489d85cf0b622fdc5ac820b101621f40d28b63174a2f445cf847319f52f461f48dd0974b37945cf8d8296c737a45cf8d8696b334b46948b5587d2348a570c52709be1f3e5f8852682cf080448a823d13da03748578f6f02cd1826100808100fa03e42848901122a08f430487ce951b1ea4140916c85771a4415d4a81803e05a253ec59d1cd9048e091909c948f1a549da4a038d2237b2029c90100a6280a091c283024526de3638a470719048e01d8ff3116607c45f480bd136e29f464b809503fe084c09183d3112129f60f88ff311662a324c9c9931502047c53e4a8d97d2030c00f92c894a3194464047158e2a2a324dbd21101863fcc92c80f90a0e142c22a81f3017a02542ce8891186a)) (q (ReplayFast.packedGroup 6 0xdd499e84648db312fc2ce8cb709ba1a3c20884e30ba6061c20989f88ba731bc9614373918222dc45e85d30d660dcc30986d8824305340904907a482003438344759abe03e4041847491e312fc50748958d4232f2433c35b21d1212e1dd90709053102c83847ff895a12323fecdb31af51f769df80868f831a4479947a394f2239c98747a19f323ef41f68e428f2b37049f6411784ba045a3c5c2eb18c51e060d988a520f61a1221bc43724e91d2658b8d248bbb4c5441444b59e2a37bc6dc83ff19d50e561ca93228663007c16683311f0e036c5f4447f8c02243a1e4c0f908c90e66483878a86e3256c25a8ff7001600345dd419f84e2021a01fd21f033e17740fb8dd507da0f941f4864906e23e0c7248035233e401c24884af09864bf47498fbf1f8e00ac450872f0d66202c1e4880710fa1f04238803f09a60e6423f8f8e833f37541f283e9033e3e0c01d8ece833f067c6ea83e51b75067e6ea83ed07ca487c70387dc828b05142be8575256a1e0449e4145897e23c43be8109a56a0e3206ac031033e051408480d5147a4a520a2c19f00620512397d2bf0d011cae83a912e86571d3419541658a0a0592375c5d527f10ab605282ac8d270fc43ca41cb8b76072a2e5c7ad139116ce1a58b8883df0a8c0f7453980922bc223ec53906470acc046889485b70c8c16d445d9f2a09a2222c94d21bd10d61a989d684871174245421d9fba09a2101c2031261072e2d9847c830717943974147840628fa02ac5550f7e055c3a480550d26060a0a0c6eb0f09047e6438409114a09ac83d884b050d024e2228443144a007c5a7406980d21a9433b911320de4aac121811f211e430c14186ab003e48dc4aa81ed175a450c03486a50cee1aac22d84fb2536007c91b8093132e41bc9558243023e423c8619113050602448658bdd1a8a05042008c1e828313ec9169096823f450c0a380690d4a446c837911303da050427d81cb2186467c08f41cb812601a435286770282265c27d914320de02440f68bad15924a6c836414180d20de208fc3471f4d024e03486a509ea3be2034cc73255602446479113068e072c034809309ea41bc14085cb21be3cc400f895709e215f414e89c281274aac889906f22860244647834718e6072c03482810b9601cc05b860f06860bfc00f811f138205042c280930cca1a9c2139137252a13ec7e6848b1fe22db43fe8b36828341945678b3916ea2c9c5158b0916ae1d2c3da821d055e3c5a08fc0b7003e219c0a087a10f4619943538427023e2ce45158aa3236a2dba08fc0b7086a2b4c5178b2b154e2c2c08f81d9055e02343ff8155167910d681181db03c2282a0a0c0b720ca05042c284348b9719e471482fc82832ce45518b6f06b21d2c0aa8140886b02dc3da8987016e1ed4832923f2545024e9558091016e41946399113068e323c307914305fe41bc00f82091382024c4a3872b159e2ce45938a2b16ae10d42e5472b8f6a1cac46e923f130f2b1c58f89cb1601251e5988a3516ea4e5c5b04867803e2ab45c18ad9166228d45ba81d90f7a408c4e5842720822c420e5d06f139901a66399113068e323c83789470d42219c0e590c300d1219e4a3842718e6444c1a38c8f01220d0c8a182ff20de4aac00f820908a6437c4c387fd155a2b645988a3510ce2c424c3cb01158e2a6c58f8a2310cf087403d82af1c111ff605b87b506b21d2c4338acb14262b145478ac10b0e22ec38286710ff9219e4c385cb14422a6457f808f055e01ec0aa855d10cd261e5138a9f160a1574157808d00f6055443345cb8b96287454b808f03b201ec5c788ba8b9702dc382874b0f6a08743388f170b960abc27a8a2a81272b245a98b21168a2ccc581896b0125072e0e5841892d72b2458182af1449072e4a3845b0d420244837840b039617a410c908b0c7a3b443d2896b130d072e4a39113068e4aac3508c7320de02448a181ed050e072c65049878bd2086431e800d0bfa261c6354947a0de1a9c33a904122260d1c048914303da18f42f48287028e0ca247cc20908b5215e7b4838c8e3b19dc036c01f147501a622d92ab20de02448a181ed0d4a0a1c65e920b039632848e2806d04f601a444188f88397482c5d7860f08b60bfc213900f27c6180486f8bd7128e26f47f4899f0bce2f4c292885703961bf438e814d09e2125c05b8aa1271a2d9a035c3d700d60f42116c22d1bc5157e7c0855e979b12f490e49eb911a27aa58bc02b1a0d2b9e83785089487290c58b82af15cd123693585190b822f342468c6901b932de205868e8b8b17a42e245d7832249ba107c02f0bae093c10791b927f12dee9c592c1084a1e9c65b4875a4de012402681908abf1c2c28444e78a0e157c28444c789ce2dec43a8e84883f131c0a6841f02150be60e682f9184530fe3e982469207448c4818c3f047906760ce8fe69c630c241b14e2fa2a628ba6c1c42508b5357e6af828306c5357e0a682831fce3b8a6a5d18100c2018c56b888c821313040844d49a4fe09ea195c159065534f65bf801f145d348e256926095fb14e42a28afc9a4302848e54cfb9566443a671c0fd04d1177e2ef86de82cb059486d4ce1a7ae2a3a337c74b03ae05542ad866e8b13157457942f58cae4b1c2c48757136e0bd2667d0c30bd22d6265ac01f142601ec653cc73151d16a63d3858d0b51) (q (ReplayFast.packedGroup 6 0x471c62c4149805a12c40d8839b091a0422000c39b000200d4748802c80032ff4000849309360e6c0d88beb01aa304a000c00110a6216c3e1887d102a50cc0cd4001805a160c2c28149286611bc23680010b4e1ab41c283b317d62a5460b4149910e21fc40a885f0292066e1d08bf317d6122460b83b30335122601685e50e7244e487d8c1b17de08fc0178a06829321fc42f83a1110e20541be802d0292305c5f985e50e72180487d8c1b0c6e08fc37085db198e2fba1e7c27d07750e6e190851d17c90c86016878917f90a2e2f2848f1389066e1cd8c16831b1e24016414987662a1c2664043830e00b60218be502922fac016919f007600b4610858317561cbc5f74149a00e00b20a1c087028605243e541458e7e2732016c02d17fa042660983fb183500b65fe810903620354084802d0336019c5ec8beb03623d5c2ce8c210b0612940a2818d0766305c60689810d021cbc43f8bef10be17a41d091c317e506360d88cb71842160c657818d0d021cbc43e8c5711a240d41418c8c8337306c1f28c04805b308401687c9036216745f584a5174612b4606418d836216746108c43195632bc252814507ca32a2016c02d17d505162c18581095a14645e4410997ca010e0d88c1b07fe04245fe8043028a304c2008c1a828b0dc4602404397fa010c60d8c21028a00ec6069439110e205420084bd098a316c4508c46828b100c606410987da306a021c4911842306c54f81090946167422d851d0086326424e8c411836167422d80430b022bc465b840f081a063456b9267226a4ad40a284eb0256066c58e8b82833706846458505255a2bc403985830b0231dc0cd8bdb079e0a2c01b87f48337160c2c08569232625f451f8b96808716742c1858115e214645558bf1081e15cc2ba80431e9631dc2448b9703360c84645451d87fe306a1d0c5870b0a0e82251ca9f0946147460d4109953e128c60d81090a3b0ffc64e41098b3a1d8c24885850b021a3c2b98b170a32103428e83cd16de1d8c2ce857d0ae61a3c4418108962f2a7c60d8af187da0ffc64a4a9f8946306c6098ebf153e0fb46024a9f86e22a7a251cc21093e128c5fe900717d52a7e0038c0c950f40f41cd425197de094460b4a4387660e6a107c691041d17762ee88e2947f0c840214a3da08e32c2458c5651161220e0b181e3024e220c69a841316f5287e6e88de907da33a2430c7a917b22182507c557109e3f247d283ed1c99280e62f86a693f3155424349df85fe451a4e8c0690a1513266f78a031ae10eae58381f101f229bc00f8099075641d41b380bd00e6232c57b8c7305020eec1548f5713a23c0c5508b6d166e03ec26449d78f6e48124e8d19f0d1e0ae21d5c0f9075600c405e49cd803e03f431f49cb847e18fc002460da39218341cc49c98462486a162c59d0d1e122416249c38da21e324cfc7530f49265e84a8987a29a430c0048c3e92b71cfc123494d8aaa076c643907d0309251e2508946927f077405a49299f5e3b1c74588db1f7501b6036816891f3075c98e473b8e76273231ccd990efe18e2463c069207d21de47c90408b2721dc30d84490b2520a60058019105122c67f1845a8ee3002c3b8469f908e1a7a243c8a520f6228c42384870309216646e861b261d1dc600c8770908b49e42e28c2a905341fc49447478776116a3a2c4ef150d185633c8e41040650d22fac31b04fa31e22c7c309169504ee4da88a711c219ac45588a30aaa16043dd8305108a1c1408c8b65261e48fc7ff88b1027617d430a8747118d12662c786a4890f1d148d5447587f635d21b9d0a10ae90b1636c8424849703e40348c50849308fc52182b5143d07e6034831c800b001412583ff219500161258005211e08fc0fc837304920b1466b84a5006649045ee4373849607e4002908f047e33b4019924117ba25342528d0c84970014847823f049609248618d3a8497423c11f90c31b7507e6002824b03f2121a162c0050496423c1248cd719ea42746af424b800a423c12582490506335a125d08f050633b20fcc005211e08fc0fc824919ae00cc13f8fa12196490469885b10d220f941fd8bdd0c9650b469f8d450ed60dcc0338c7b1a8507e6002908f047e351c67680332196490497f83fb17ba09fc7d080671a8a1dac6ae85b11afe0a448318b110aca2c1a002cd75211e08fc0028d77248200cc1258cda800b08fc84790c31ace1b440028cf903f200cc7c241f9847e423c6998d732186359c25281f9043216c46ba82c519b609fc6a6864b07e20f941fd8d6d1ad635c493588291ade35a43598858858b423c11f8d750497430c1ff8d66800b08fc8478d331ae6092c16290c31ace35dc01b84991aea00141ff8cda800b09fc1418475000912666b384991ade053449f46938d263e5c1f18fb4929b27446af45b58cee472c2da4463a38a02842798462894f17a40e885ff04b2171471c8047094e43ec7f490c509c6448c17a898090973e842d785b1109608e24a3c49f1a211f6612c90f28dd74be437542cb84e60b2a057c7ed0fb202bc9ba49318d66127406592ae9183396c72986911cb122c61ae88b0917b00d47ba47438e76277a36cc74308c9174e3908d10852f1c1439341878b3a12fc3478411030e140428187390d4a0a5a0c3c68f082232dc2ce84bf09ba139427185d3030e1b648888739266a) (ReplayFast.packedGroup 6 0x6440cc83d70b82131a239c2f10982013c68283e51a1d013e17884bf009e11cc6fb83e51bb111ce1788491095a12fc02581fb005e08fc00f84c10b3a116c975804f1bd6202c43e86a10c6218d431585110d0e103c6fb83ff19e2019c5ec838d092614341e684730d5a1732249c067047e0f5c32185c115c21d8c2bc81910332131a1f3c51f079a25fc2af404f83f608fc28c82f1092212b4025859d25d6204c3f0880b10fa116c01786a10c6218ac24c84e30816013c1f383e507fe38d2027c04b0b3a116c209862b0d4218c400f8511009e124a271c02f25d6202c43e88130fc212642718dd107ca37a2271c02f25d6202c43e88130fc2126440788bf003e14443438de907fe33a40338bd9071a138c321867b15c250b43b189791b4d138e2e6855f0d8e04d42cf8d8089331acc23986a3205e143435c41fb8a321b8417884c119e618d431885190dc20bc402586a10932347c25f84ad1a5e349c2ce85010b3a116c2078cb71342007c2888687110221f444288bf11a234bc69686b3206a0ffc0fd8ea91c020a040d1806707763a749378bd90c960e3433187630af21c5428f83cd13da157c4bf824683f70db400f85110d0e335468e80670502068c5ec8d15077649bc1c681fb0c96200c33185f90ec6344c2bc871513d9126628c86e11a3e146437092450a4d124e2ce849308b5013e271838d0932013a293c5190dc234b2280c9ad09a62b9a249d2c70826175c927447b9a0236dc2498dbe83274b74238404b8c6a280c28c82f10dc2012c8248491047e3bca025d01b0c561464963801f21c2012c0c9926f10dd064e0c98fe685e30bc42ce8635140614644e0847a85e3146431a82f108b6280c23dc40710dd0bc629386350a0218c4315801f0a2219dc80d847b071a1c5c27182f10cf642842b945278c6218ac00f85110eae1f7c2b9451d9eba3d7c7ad8eab091700ac28e42438486122c4c289c709be149a28ccffd047e314c267913704aa25843c484910a323f2c2a48cef19d233c44e98cd48a93001c2008de88a3b178440987e1101621f435186810a9240ba28cd1370f122efc4b08609099d124e06586b311b611c409a92dc88fb1b1c61b447b8a02137c362893710ad115e82589d0880f280c73e43d98c6218d49f182e714050d3e349879e869718d47b3422ba0de18d431893e320963ff412c86350c624f8c31591350a161424259801f0a22451c1b18369068e07040e1888d12e20d2c14389490d4e3504819823d04ee08ac5ea80cc86972594140903312050bc622d867b0ae90b9e825845a84f318ac2f28955019a317c35e90f0840b0ad422787bd060e21cc8f441ada6a2007c56a8af7277e2b2c33490a906862a3c56c855d003e2b5433087b701f2296c0eb8b9d158e2bcc2a693bf11ea338421688c909f2383c34b4173951e2b0456a85910b36284c57b81ad15b105b60b681730d1209e417381d31902115c85241f398e62b4c56a8ac1151e166c50981f315ee2b620f9cad515a62b04547859b14261d8c0d6c66119120d1c84e4141958207cc56087b50e3e2b4c1028a1308fa2b540a08ac115a61c7c1028a1308fa2b540d6806914b506b61a18fe703590816564801f01f22b547078a5b0cc23b920f9c71f040a284c00f81f315aa383c20393bb15950816564871f0a8a14343b18441040a2b3408786f506fe28dc1c4919f071616c400583d70f4216745074205811a11041ae854509da13ec5678a5b02360e540ee844d15962b542298a8b151e06b40ab923320f60e120d6c343003e284c547807b06c642a417f8ad314ca2b220a0ccb522d2329a088c2e905e2097a06dce771cf610046fc40bb869e147436181ad0222050461980bb01b60b9ca3441418efe1e0c28e834f01f23dcc0a087b1092505063c1834f1ee603e400f851d0efe1b0c102834b11ae245c1ec81410e7a140c3038bb522f21d142c6907321490f6607c85090a162f7c4978e6706be181a1a5c6e90dde142a088c7890f0603341fb834b069e03e428e86c3035a1e0c102903905a6044400c899907b24efc205847a869f14641a7851d0f061b0c1a591bd022200642b482e9171a03322b4c5810ad21474825858322f2251428445838a3a0bc436c8bec8b034aac28e45698f0614641a783f68a3b0d2c92a45198d860d2c169800d1d210d3e1a786c321425072266c58d04710f663bf87b112460f621d3c411074d128e00f85111221006e147801b122d124e284871b17d90006000886689130004952446f80021e8a16dc00105b511b60008a78876700043af43a1800248621cdc001247d05fe000817e870b0004400432180021f32128c0010fe106c600088b4833700044044197832e39d47504197805e00ac731418f889e1a6205fc0bf01362a020c6c7bf265a44aa0a4c237048d04263c589b1131d013e3ab92c7032215e2022c5e513e9010e0c7819680030c840d880011802010c084402d809e0054018818b032a0112000c001029200b419083b3182d00b601684b1253900060008c0c82930004606818d17fa066c0a4802d09621b0437b8739182d066e0a4802d09621b0430785d50be6290c3e188b90dee066c38f873d0c4e09445fd419b873600b437b8fa10e3e08fc3134149805a12c40d88149005a17941cd8cd125fe0fec2468cca8293306c5218863102a00b42f683e50292)))) (q (q (ReplayFast.packedGroup 6 0x25c45274249847e08ac12180050122092493c90c318e60984615871922ee2f3a130cb4f056a2892124c30d213a0a0c51e4243845608ce11f9052845708fc048916f20960da41b18c851faa07040e18f47218609f411580c50bd217144878c4484573f547a38511000a49e4422824905521eb449c86050cfa17b40dd85cd0a061b0427541fb9e721c8479a41f78efa0e320cccb510709065602286aa831703b4535415d81da2a720adc5e512d105165d882348287412c03483c8822309f415240f7803e1b240a2916e81e3103422d40bb8aa22bd2016c02d008a02ea072c45d050900b6016911b003e14443c892290d4a19cc07287410376467c12391970012004c2e840e5805a446c3c8801f18e649bc7e8800500961a9433b93f71c461a3c27c84ff233e0ae4071cce114b500b639f82e7005a1a8465d91370c5e1e4400f851113021ccc3ab804f1fc610940e481c3155e091a06ec42b049a3af206cc237088a3a5a05dc317185e1582024c0490466013c212402d803e0364803802d017606540c589b30f520374123804724f2139464940dd8e7e1a9205dc0d9003e352a016c5110e1a02ec016926e81b3036400f84f909de1b6402386a5226e256a06cc01f233e036400a92951c6648ec00a80bb071a007c288800d02ba1e4485086a5258e18bc39f92510eae091c07289b713dd036606c919f003e144471980bb071a037402286290c5e438439f924f258e091c2bd82f513dd037606c8e330d49036600f8c7324dd035e62490e10d4902ee3d3870f0a61029e0228266809f0e343ab8b8c809700c40a18ee2808b029c022804b0a321b8431a8279050d011606e80d7014e011405d851901c60d2c027823f0922029c25892eb101621f406c804b1a1e178c6f78d871bd203245cf854704c1037611f804f01ae4bac40788bf0bc6029c28c86350c56038c06e88950d4d038e31a86a10cee101a06bc0d70a4d011602285190dc234b402280d78a32012c3708d2907f6013a022c04f01c60fec02280d91a1d011602780e307c608fc25085e30c6a035c62f8519048e029c02586310c56007c288804503f637a40658dd704c20f642a9854713820f345bb40e3809637bc06c804b1a16013c11f863501ae317c053862b0bc64bac40788bf01ba012c28c82470c6211646f2880b10fa03dc09a83d91382142426989630d5a1bca06ec01f0a221a1c06e40d78096035c6b840dd8ec60114321866281af11d402740a78a321b8402780a701ae0fec69640d78a321b84053804b1a51029e837804f047e4bac06b80d907f6202c43e804b0a3218d405384d10a0e134c6858df1135a3792053c0d7009e0fc41fd804b1bba013c11f80e325d6035c06c83fb0d0e0f944058835005e07dc28c86e113420db402586310c6a18ac00f85110c1e1a8436285cd0c862b8405380dd0a1227040888d0b1be21d9c3b287fd05ce1ad447287ab0b3e0bfc40388fb0bee000206ec4df0ca2374a053c01f0a2218ac31886a10d8a173402586350a16141c12189c10b46137c00c801501ba35c41c68657014e0f6482d40e3809e18d402580d706fe12441fd801f0a2232e484b8df081b3146402581990969035e0258def01c608fc02792eb102222dc405887d0a3237dc1fe83ef1a1e08ac06c824701ae172c6f086310c56007c28886a12135036602783ef093e012c28c86e10c6218ac00f822b1b8603c40ad80d90d4237820adc1991c8d03c662e80f1173e15141f540f19c32413479d40d9803e144425980d90485038e11f804f25d6204445b88130fc2012c28c8ba901c637bc6fb8d8710a215741f540e3847e013c9758811116e204c3f0880b10fa00bc28c86e11342012c318862b01e2038c0ad8fc912623f02071c01f0a22038c8b986730485056e027823f0a32012c5d48df7091637a2078c0e700961464318862b09a245cc08880f1009e012c6f783e302b50446318862b0096146426891730ce61b3407186e10c6a007c28884ed20a21d5c1c681111d09056e09a804b0a3218d40ad86511bad03c611f804f25d6204c3f0849101e2012c00f8511197237bc2ae8a7b02e213ec4ab404f8a32013c6de40bb8096099405d8b2e83f7144422c84b121424a54121404f8a321b8417889a1009e012c11f868707ce00ac6638811116e36fc0fd8db887cf14643708d1e85e3012c00f851105e21f7c26a42f18c6a2254025851905e20fd46dc42f1809614647bb83f50a3218d444a8db483f71da447f85ab15c1013e027804b0a321b847598e551d6a10040cc8dfe809f012c28c86e1009e27040fd822b1b86091c20f8dbd134208fc1788c9b041a202c40f83e7201a03321f3cf151e1a11e471542f1803e41342b5900d050907ee28c8d00809f14640278d0103331464370801f0456370c826827101b731cc8c0404f809614644aa851900961b8431886350c56317c06683f701b6116c1158dc3238a142438982868097146417884c1009e340411f851905e2124425684bf009616740fd804f0c6a1b84260802b13420834405887d08f5013e17884c1009e343c0cc83ff19a5066617884c1009e08fc0fd8491003e1464370804b08e6343c2ce845b081e4bac40888b7097e344401786a10c6218d431585110d0e019c5ec838d033249bc24983cd07ce173461882470d5a240c47e828119fd066603384c10ace) (ReplayFast.packedGroup 6 0x29ea021ce8d1a22395c67f81231d0d00ae56c814115a1000e17a8003007634b40158df3049e35d2015c7890076000c17a8193014600ac69686ab243e0d2c6518ce315d500ae001803b1a5a1e2401d800305ea064c8038051227616bc963921f233e12442e7836d008600ac1e4841308220fbc14081bf117a338c4d282448087010c015cdf71b5a343c696802b182237ba051c193227616bc96385b1233e00ec2768227075a028c1c284550b4649bc3468043050a02849424385844e064c89d85af233e13b41d68013243e00d45c087dc86db01440018de8832701440018193097a100c6f4419380a2000c0c98de885eb0e1412a4193800600ec6968403098a00ec24880030f12064c0288385008e091612282f48327000c67787890006064c2018491098a134c6878df701961acc23888870fc605e20c9c0031bdd014626e84af157d000e028800307120e2c2d78009075a13748cf8403143e2f046ed400380a200ec3c484bd0006064c7658ed317820fa47604193832612f401d80031a51064e25784bd06da000c0c9913b0b5e4b1c2e784c500a200ec1ec8bc109960f3c1e643d9800600ec5aa43cd8e92395c6088eaa8327014401d8ecd1d862f041f48eba80070e1425e84c5095e12440288789079a2f041ec83e706da0e1489d85af0f12014424884af098a12f496383cd0792104c20883ef0502010c0df88bd0076338c4d280051782173c1fa81931a22331c405881f102e0fa47d48f1f1dda000c770419387ea0f9c1b68385227616bc3c48051092212bc26284bd258e0f341e4841308220fbc0218bc103260fa468243f58f12014424884af098a12f41c2836d227616bc96383cd07ce0f24209841107de010c6f881931a150fbe9638c3303a6168c4f841938056032c35981bf117a03e422a88a11d06202c38f887d03250fae1af81d287cf12f43c48051092212bc262838506da0f345e083d907ce2f0489d85cf07d60fa46828da3005630421f5cbc107d237621f3cdf10d6636a41f1c8fd11b220544508d0a87b32f446f243cd9bb6378c01d8ddd079a341a1e7ccb320b221ea1e6cbe309150f26113845a86db12f4257805106da0f241f484011c6a2f0471e43c99c8a3eb41f68bc11f350db63c4803b070a1314248805106da0fa420083cd079e0f247018bc11c090f261e4848a879f390c5e08e3a879b37f45e08dfa8793158c93c8ce7081633921b6c4bd00a233ac1f68ddd1782374a028c36d070a0f2402889ff194501461e48051084e02fe0f880be87930db42138bcc80a30db42138bcd084e0db41c286ab07ea00d425e84c5095e00ec3c48ca319c6328c213803b15d62d7c14e895300a243147f48e39210a26fc37d438f943228521c2c5e70bfe133c178800909de493a1b6c403071600241c485af075a13748cf83f919d10d2e3c48fbd1f6a0d2c24884af098a3ec42458e8c86970e241c584030b5e00249368fb085eb37a46878df7091637ba178c63d008a18da173c035033d0a9646888d9103e20541088eb911aa3a7a145c46b149909e64fc89b484cb17941c78b58849b02dc5648acf14b62b2c9d48a12849329dc3308a7a8487023405a904f237508ce6fe8e7307fe3a32115c5ff031906f63b88d7e831b30d4022879a83070114145414b864242c20a2c0ed0a9e0632062c449263d01260b4845b1ad900a6014823f009226741869379270631fc1a38906809300a40028183047e26f4062858d037a0d541a390af0a5208ac0a5835f1362318c4478049028908ae1e78cb0809301245d38091018a052c63980490052062a0dec183018a19fc0148005047e3fa402490a906ce42740e18950818b012411f8029000a060c11b8bb1220208fc0148183000a08dc1dd80c50d0608ec6118fe906be0c3c4d840c586c60d0c2fa4049805227740c140298fd614440c1823f0456070c0f381f5018a119436c862f0c5200b4014830d0e6a0d7c7cf858b037a1d5c4ca85791cc201242058fe9019a430c14e4049884a3f8c5a48288805303143f5822b03ea1194314862f0db214440c1823f046600a40248247007606ba024d0df04721c440098048846718a4317823f046606bc7f48615218908ce01d84a7048d031611581f503861fac2888183047e1cfc80d80c519463d1c2f487cf0c7508ae39f8368807f00fc6f9418ba0d209e2088c36906c6070c0884183847e062c00f87910a22060c00286a50d56446c11b82390ce600b44ce93790026225c2f68011037636c20c1c18b047e1cfc0c189870e7e0d8c0c5904b03060d1c317801f0a221e4411f81af21be1c4406c86a11476265a0c1c73f0316502c014c7910c5e185411f83690386405ca0180150cf2448c0c19041005a007c0e083632096451c28880910e3e09dc13e847d12e224847e586ad1232140c248822b1b3a33740148d1a845709346968cf31a5e176468c418b845608cc0c540f783e24c8407b8281151a30a20c5c24318e60244132818b049209e65e78ead1a19062e1328005048608ac1868c73047e024484e81f12086099c7c9845b09f2467c787818b1c2e0eaa0c5c37f02ba09e45a7415d82ba062c52b42799a1a093c4604267981e2a3411a4265800a08ac1868c73012208fc4b8810b046a09240f8809912f509261219177265613e47ea424384560c346398091047e090c002824924ee)) (q (ReplayFast.packedGroup 6 0x31453b8a7b14aa29a42248c870aaa076c24340c583be06cc06288a70fd2080411789f915b23194598422f953231945474201958e319458f41b395522cfc13c8b86826f007c5e289cd226632fc84e412b803e273465f8743197904a685481f10612014c13187b31f1230f2021c427008504362f282f081bb25b439f8ade81a717a42ff82f0817b06cc09b8838809b1bd44278d108047403c05e80d3199e08040e081cd009a0a94300823b0252428c17981310fa6008c807863f045e2b7c6b1803d0a121dec4e093e11ede037412640d3809a02f4300823b05de4de205ec0bd016e034c1128045054a403c026811304360804307810d0e0a0b8c41e88dd0256091464f8d5716fd091605b860f084229d2095d00f20950436086904b165504360228b2d0f76299c0e081130c1e0434095824514423324590410d94ce077c8128b2681a70a9480781c1038e180406987b281ab180417840d382624e6205ec1c1241d008e300804d017a1f4c152900f004607340e091230cba3ff411d81311c36387c2609266804702f40118031006e002c807804d1ffa180411d82f30fa623dc70e8ba11c35008e807804d054a034c05e8ffd0c021f4c10080230c7617a413a828700ce309c260842a817b0964022823f01a6013480781cd03821804100818d258e3ff405e8d8d1b1e043466e83fd1b2e03541d892811b25035668d8d8d16360fcc84882c51b2502f67fe80c1017a03540188d370045043606982a5021a130410080d3009a00c40118067201e3ff421542a58c0241bc6124245922a4c82116c6010319089e00d82a883e7075c0ec8a00832720dc30885ac82e716e42d882f082cf02dc56a8b4f14ee2dfc0ef89a3165a059c48f839326ca3bc45bc85451bd9050656a8a77146205cc05b8141170e1ed467b8b7103ca13b40c941e5970e02dc5b486f50dae37d20a0c173214205020c9cca308ca377a0b9cad5005235ca0a0cb4f0c7e383c554814115ee28c20a0c0a9088201ec6768ddf007e4a046dd81339bda0fec6f941238e3e501c9824109945e2c2c5c18b7f14ea02348019125127d03c60478320817f1e9417840b981e202e405f83690382412c03480450bce0bc44d385fd115903c605c80bf06d2070c825845b0d42179c7fd800f00161e4417a804f084902e62f38389017213e405f916f08c9013e399804e817302e405fc5e71ff6002c01d91370e7e0bc49f185fb017e312c0788287066e23a2078c0bf0e7e1e244e69226817f00ec89b828d0bce1cfc17887a5003e4f8c7fd800b007644dc1438541066d02e601d85e726a9020e93d85e08087010c04184bd095e000c33b87790846072405c867b20c21aac0e4852f0f4e073400f85110006248403488ac8173000c04186770846342471085b90b62195405c80bb93020bc205cc6ab0105028e26680048107020c5e6803f017d020e5e68ca280cb0ed4797406393ce018c9458ec90d223ef42458fb080c73c847938ea309163992021cbcd00d900fe01f904b243e010c01f80351d2244dc0019007233e12bc03180650f4e27ec041852d21de14fa041c03500ff019c2e840658a56319c43d4063800644dc01a8e91007e010c01d90070b860c6c8cf84af00c644ec2d890630176019449d86ab24521b6422d8425039a26ec4564065994611946ee4063806a428476f885510f6021c3a08c6d072e32ec4f14043a2de00fe021806302464efc01a8e9101fa007c89b913b0b6241c401f4063a43e018c01a8e9100ca3b7c42a8f6280cb018c01a8e91008603f486180f9003e44dc001807f010644ec8cf80b908b616bc25792230146255c6ac806501e20c3c9b2831c8147116c07e801f186646dc00291c503e5020e03f8063006a3a4402180fd226e000c9e48b5f010612bc96785af014600140f8872a8147007c1ed9299078a3772041c52f0a5a1ea40338c39133101fe041804280c700d47488043226e018c09180fd277e007c841803f9c1e00fa031c0351d22010c07e90c3003e44dc00180632276487c22d85b11fc6418c4fe885512be019400f80831bde05cc57d40659ae2407c01f406380862bdc02180830006010c01a8e9101fa44ec89b85af00c615e405140638176398400281e50e55010e01d91370086487c08480030266018c030897f00ca4ac41888f5480cb467c030806700ca018c009913704c600d474884af098a14b489d85af047a0a3c8918c6d08ca328c42a8eef00fe3982099c03518e6021a091c4f9233d042601d8043006a44dc8548109252a021c937806300c225fc8cf84ed07d64ac4099410986a642a2021c04321520d4c8cf804309f213b489d85cf0b5e12bc248921f200e430c01a8e91226e000c43d8109000a46dc0c94109810e018c030851124de3c8c084929505020d0c091828f055a1bec22f842d10aa3bbc3a48a91054a372c62a836f0459048e08492e3084a21540154109a67a48a4355939b0ef61e142d18109000a00ae01580b68087467c257921f2186144401a913700860d4c43d926f1e46388c2328ca317c60d546ee80bb95fa02ec57c4043a27616c42e7919f095e124490f9007218600d4748913700060b9c71181710f1a119465181410e922f8c021851d02462bf43b68af883270d7c6398f748283319c7c687a9135d048e7628e8926e23eb2051c01f0c8e0b52028caad01da) (q (ReplayFast.packedGroup 6 0x416018803700aa031463f8427050e0a341a3904b1696451c07ec26b1ee103168258055001e00dc018800d00120da40e081ed018a03dc5d780e7986e2cd2062c7ad0f520bec47b84cc812b13dc6564055806e09a4007825f044a00c4005805502e6517a02ac031006e0a1c134825f0c02003c31980550ca6080a02ac037001e00c412f822501f9003e007904b001e015404a8c73021620348548347068603149e688b305fe04ac11f8037007200c4012800b0012039c143807d134209ac26084ed019a49f414780a1020a2a744c981f3026e117c207898302a6057c5228a390aba11da0afcd2900f6457c3054137841a203c41982b7166605fc5354105851e03346bf825b15da38b49248c1f0d224bca04ac12b2742003a02ad06f0255003e0958055001e025449a400f806e003c459803900620a34322846507ed02560188039001e00dc0958045050e22cc12d8105238a0252082c00f006200dc01c828d050e041432c81278c8a0332082c031006e03f6005945e80ab04ac18b800f825600dc018800904be09a4300823d208e04ac01b8269008a11940188037025609a4007825f0c0200e41fb8105001208f414382a1051a05cc02a80fd1a41041601b80311c2103f689a8103024e3d2202ac00b1d49003e095803704d2002412f8601047a232c01b80310fce00dc0188287025600dc134800904be180411e8031051a00dc1348633001e09dc385825f01fa1d64022882f0c0200e401880e70686483c04881d502160e342608757019a0f0409b805512ea14ec082405580aa2d0c1958b7c80ab11dc59f8b3d00aa2cea09bcaad15362a9429d832a825700dc01c8031001204dc8a3904b02562d2c1468287068e09ac0af916f14a63dc20afc247280608d447b86a4826f22cc01b803900620a348e88287026e057c18c810b252e13e406683f7189e446c232415f829a0c7209bc8c71f2104ae5c88c7e82531ba484040fd84ee27da07bd38326f21ec41998d40818b07d497785a481834e6c7114065948e0192054c6790cea19dc49294088137091c1bb8cdd1b36026c1408d8b04fe346c1168d8d005e176c00f86871b3a1dac89f8811101e22dc45f83e5285a0fec6c885ab1b2e0d445f891550dbd026e1bb8cdd048e18046c68045003e0fc41fd926f1b26365c11c83bb0d1d02662138ca31a1228ea04bc6790cee4d3a04ac461157501f6022893480a707c402984bb00a607c464b80c300760e0c02981f1192e030c22a904700fa06b402981f1192e030c22a801f0076411c822807d0052272c2d48a511121024e60f8aed0b3a17ba03ecaf7003e0c5c07e8be72181014e029842700fa4162040c43f198501f60f8805300fa020418b81370392026c04c812900d90206213801f0182026c216407d80a6109c57b81f1003e08fc061907501822d7c040809b012e01b48548b9d243a414c322908f08723f641338c711526247428d89be80a7024c07b90a9169a03dc146807d00e607c485480a900a60254062884d01262bdc05b8aa712ae075c3308a7f167a232c585866b27ba2cac184816d15a615e41588d7081ef025402980a9025603dc05b861b09ad048e47988f511c223246ab879d211103de05480b702560d1c1a18053012a1edc062884d01262bdc00f8a9d16662d340eb80f706122c843828feb11d62bcc8ab88ed00e60e6c9ed8669168903de00f8e0f11d637ca054c053012a1edc062884d01262bdc00f909d06860d1c0548a9d16662d34475866f09f22d1a054d09d061a4844029809301522b4c59580290c3e35cc07b90df0ade2c2a054d21100a6007c0d680290c3e414c6b9409580a60314426809315ee07c400f81230e3e4844186909d15b22ab45a98b83068e00a430f80950152345c6b98cf91ac218e407688ef1aed048e0498af7024642a45c1412380a60314426809315ee04ac5a98b83016e1eec30d812306124234598412396a6186c3dd8aad15b24efc5f181230d1e35cc5ba8ded056213b42ac83aa81530cc404c80de80a72bdc00f8b87018a024c00f8b7f0152213457b801f05fe42a45ce8b4f155204dc05b8343167e075c3da874b02be2b541848b2d0e0a15740b386d100a5059e3da83870ee9057e05b801f0c4240940f284ed16e102a64268093003e02a49088ad51a7a00a404a8cf909f24d1a04ac84d0129031607c801f14ee031457b80f902be4844639909d06860d1c52d8a7b005203e433092d1118a230c534858914a9057e0498af701f2057c1848a75215231cc5ce834302ce03e453d4167816e19843db80f914d22954533855d0e0a2c64579826b11da0e6c332866b22da297a0afc01f0c7e03e457b8a7b1c1e135a062c0f914d5024e57b80f9003e0bfc0628093016e29ac53b8a7b0892186c1004093818a057c2c88af701f2007c17f8137016e23ac5a98b4f01264e3c7c58ac906124674809415f818a02dc0af82ff087a4e3c453884102ce186c0d94167818a164400f813702ce0c24596919d23f5059e07c801f1c1e059a0afcaf7003e031449682ff087a468457b801f018a24b421e885d114e21940ef859101f20bfc08c811b026e02dc5c38b3116ea0ef430d8393120a0efc0af83fb1bd908069c781b38cc22412062cc73018a42741a1921115ee007c5648b53169e2a740148640818b42741a38c73061a484457b80f9003e) (ReplayFast.packedGroup 6 0x2fa073c73f01cd025e166809701bd039e0228baf003e0d7c80d80e7068e39fc9a782d281cf011439f8353063a0d541af8347203601145d7817309064d94284876103562fd205fc04503f202fc85480e6817f01140fc8103215202fa081c17304e20a1485482e9025e0094081827b0d423fbc4db40e7817e0a340228025017e007c1b38fe70382070c937898b0fa616bc5fa82850206463c1d680e71b05040e05f8271051a068402280bf004a069417f828d00e643140e8801f1ada07fc081896d016e3b9c4b541a593b204bc0228baf226602fc01282ff0c1e069424881d103fe040c05b83671fce07540e08d071bc634946f08da523c61dbc96d86af07c5074680d806c834b406c0128045003e28ec0ff850a817f1cfc01281170bfa05cc5fb800b008a3cc460585e9051202fc13d833900d20d9c2b6831c804b19e439f80250bd24f8c6414025a082109c0c4873f0cf204bc022801f051a09c4142826b04e601a41b38fe7190607549f18f5103a20c7405b8f7105ae0bb41c690ad044a15f44ed8cb71a46021c24885090726009426982a3154e2cf4146807314fe0692151ce15082a384a112d1370f29074614682710343007c06d4189825e0a8a0adc2250e5104be0c48045175e056c22d86a102e642843b1801f03420e041a0878d13e624f424884ad03a20a341388285054a4a54937812f010e4a144848025116204940528c1909a60b5c0d2c0b913420ab4108880b102220d445b81a51eb2177c6c4828b1bd50ab615688d31286400482b8eb0855b1a1c45f894320023a9c75a8eaf0c9250b20e8cbf703a23cc400588b1198906860c48045175e056c05c86a102e6007c28885e5021a06844cf82a517ee3cc476880cc854b0a34152828482b7007c288815b17350a960b980bf27c61d548e292848547011439d41539796054a13cd1af23d1099e18288f884cb47ac23441ab9e3213320d4d0a9068e07d49e68f030352483c09589e901c600a41328a6f03ba06aa132c4471ada05741bf861f1ace02e46b941ab95422cdc0d58b6c83533c0c8548347279a06a45378aa1166e2db40eb80f900f6093609589e883534f3437a8f0320960bfc8548343279a02dc02885590dae198421888f311c21ca40d486951e7109160ec81ab80f603e20d4c0510dae198419f419d98e609120b1c1e702c606ac0ce81a8848b2a3c122855d15b1091612293cd15a509162a98a8e847b1ce40c688050bfa17ec5f642359aea093c696422f939e015a116c02d0d55089687a859683ff092c6b641e386a6078c1b3414d829a451a0fdc93f10d60efa0f8c495091507b602285b483cb1eec7d541cd8c060e9a017c02f14c5072e2f487d8839317240e54097803e025a0d9c1970f5d06be0ff8a84835b112c4b341a18bca2b92037c65100dd062e33c82fc83072e545098ad9151e2b5456381d901f105e64de91c482db15443c9415f8a9e44ac3c08594828325c400789ea821f383c31f8d7300a605049c291010c7e35cc0298141270a02dc1aa835302be124408786f50a16042c861859d156d057e6b98c5118c205b40af8d2a82db0a0c8618ced1be60ffc6dd415f9be6057c676903710261f841ff8dbb097a130c09084af099237d468681791bcd043e24886f50316043c6fa415f850247820a9cabd0aee2ae2095c05322dd040e6b686ab0206011456941038d0e34f41579041161503e633089d681cf0a045a440938d42060a01cc093185500de23688ae801f003c01b80390062039c146864512a903de22d806d1ad9039e01b80e701ee03e4093800f209603fe65184651ad903de8a3810b001e00e401884c112a9039e0188037050e003400480ff063606bc7db9403209603dc1b48baf03da039a07fc03700620a34007803902a604ac6e38efb01fe040c5a583472096425c56e412b82a600e40078037025600c40068d6319b63a3c71b815f186e0cbc36182cd1aee181c20580b70e4207ec1f68f1a82bf04ac00780391c6e057c652841682bf003c09580391d1e109c6b18153006200dc143826b051a0f8407f8b4b068e412c7b841538256003c01b80390062054c71b815f23a202520afc00b001202846ad83ac82a700240068031007200dc007812b02be371c07b815282bf0a1c3d48939181204dc6e3815305ee0a8c266415381223a6a09bcfc51d1d04ae01880371c2200c401b8287051a003c01c800d001204dc31f8265175e007c1238c370fa6500c139903315922b64509924f025641248ac859d15dd04de007873915b204ac048911522b104ae00781a122b1049e0228268820b073460a40c585560bac0e940c38e7e446a02acc370b82225a007c055006e00e4018828d050e003c6278126801f0154018803700720314146835f001e22cc061800d0016117c2a180a5238a0bac08281d2818b0154007830b061a0c240618037007200c4006800b18e6042c1468287068e0314350920b28be08240958d531fc904ae1a380c51c4a0d7c17682a1071a1fec082c4350a52148406640c58d4a446c7eb40c38062015401b8039051a19141fb4055806e00c402a904b018a31fc08280c30256294c869842e825704dc01b80c518fe412c5a5914700aa003c0a98607218a04ac1dd4153820a00dc0628c7f00aa00e49bb4137801e412c01881050072451c1fb911509820c4a095c8cb01f9))))) (q (q (q (ReplayFast.packedGroup 6 0x37cc6f68dbb080200fc6764133a0960c3409591e7041202b422980ab016e2c145138acb011a188415781fb0442167409941b1844204ca055c0ad0362114c5a2806914d604ac51281b120960bfc10480ad08a6007c01282d70156098456181dd016a1f543e887e9104e21b48ba82d484c3077405681b108a60824055904b061a009405a87d1104e0884002821b13522c0a110c0b902e635d46b383ff07ca336c8388d6a836306c417f8c7306c62d2c1a38b3316a604ac5128a9d236a2d320d8cc7303620c340128d6283632d340d88ab100d204ac50681e1004a068c52b41b180d229ac05b809703b600940d1d27511521f5c13c40978256289200fc2610442011400f8025223641bc35586a50cca19dc33981a32096479c0fa90a905fe09a401f8347144a025c0558e0b016e2d145818b2116a629ac599835d0e0a04642ee87b503ba1d2c16d81b1105a0a6a134c0250d1e09ea130c0450467007c9e68e228443011400f920f03ea388a0eac12b08c9072e11984a5149506d652e8301150506ae152850a834701b433b816b808a1a92036c06d08b602b635580ad06c60416034836703ea039a056c16b032a417406e819d02d6417406e816b020a065400f80ad142505ae08281ab05e504166f081050346007c93786ab032a00fc0b5824720821f4a0b5c6ab0e7e00fc0b982eb203641c20aec9c101cd04163558ce707fe2efc6da40db8dea057206ac173039617a416f40bd8cce4052055c08d011e2c4a04fc06701b501de615802480c71664452907b114e1fa405e8077027202ac1d0403780c607c2012c12b006e25ac0da803700d231cc28888cb0412073c0ea911b208200941aa835f0e8e030c012831d0502027c052940b044214242408104813f19e40618dc5202e1fec04f90fb01aa0bb42db803d02d642b20eac1b5006e01a4639911b208202e456480291df6026a0e7c1cf06c60da413e9434839f446c0e2c0c3175e02fc08b85e904fa11fa062c053018906d601b8261159103065a5835506ce0a240e18285055200cc0e792bc814f071467f40778c4a06d44124037806e075490781c1062e4e84022807720de1444060826924f2029a134c04512de1d043c8923b0ce609a40dd82f52571075603e803785ee00dc170830703a90bde01b90190612412c17b42e1973a232c17b41d5806e2d340ea82fb168a28945a78b33016e31cc590808f279a077433487bb153a2d4c0aa874b076507568378a6a806f00dc17d906f20f229ac46581df03aa0d6c08c8b45144a2d3c59980b7011e10dc33487bf0e0a229c451884103360c8419382e083ab40645904037a0de29ac18b8363241e07543f982fb0b223f5483c8021068e2d145128b33153a40645a9808f02aa2c8401b8c8685f70bf417d8307a7422d3217dc2fd20f20eec13591c504362e14788906f18e62d345908a6b166602dc54e93cd23f62d4c17d883e85fb41e41dd826b238a086c5c28f1120de1644651901318e6008470942fb909246aa17bcbb714820acc58a42f58d8224ca179c03f1b690bc61e883d30b624012177d24715910ba67a68eff0d223d3a11ac2351be50b568c5881b13510aee01f8e368563401c6da40d58bce03520a6c14d10f103766da803b01b9094e6c982531bbd037611f8db517c6037484a42a1a24e0e3202cc059146631f211ecb3f15522e1c4a68b7e82132dfc8088108842300bc108423b85ce0a32115c10b0561063620282ba831339ac73483fb1cc5027e007899080a7027c029823d06c2027e11e90a90e72027c23280bf0541027e16a818d0bf616fc39c81730b762ecc300822b0f1217940c48ca3069e0fdc94a823b238a027c0198285045e2ef425887988313062415042d5831a1ce485088048543063430082d484773f54838834e83573f846f0416f896e1232003c0071b2904be23081aa818b0d5406240ef8f622f0a062c0c504b60d8a062c0ef06c617a4146878d050a42842d88381250a0a84138860105d208ec84e9295018a16840978464818b1adc062893d02dd03be2f4828d0d6e09c43c689f30bce0ba47b180ef05d50ba684e8874824b049417486a685d7373c3278f1285d3049433a818d06aa2e6a16ac789048d0a7e00f851110d2123a092c12501720a7c123412582f6011487d85e91c2218040c68381008a4284350801f24de4a5411d87d312120a7c81982d5050224f43c681250d1d0b5615483bb05f21a3c76f429f82f60d5405f417b8d42007c2888f7a829706a45b38c7315420a7c5148c730122042c2b08acd16d200a40a58d6502ee05ea14fca2918e60d1c5508b3716d21efc1a18155053d06a663980910352412c18b809102162b340a5c02919f1046e0aa8359060e1ed40ec8703023645d467b8c4d232a052c3f286210c26185c369808b011e211c1cd839d0c9a46aa059c55301650b4e38283050e4d07c67638fbb1f5e07c47d9415d82ba425c688414d829a30b2162ca2f144228c45128a0b0e0a3d9215bc94b016d0ac654480e31a21088639b8220855b3c1c6b842a58a12000c8fb404d8ec60132151c62d289909ee876907112a909ce25e857c844b17b47d041ff9afa36120d5cfd5069d06960d28c7301c506960d08c7307b615f468541a195aa31cc39f8cb509f2042c071822d19a5025e04b899482070d1c27440e78206410407341038e7e) (ReplayFast.packedGroup 6 0xc541848b990f9500760158317010e019c030803f05060a0414d80d5003a014c07a912307764a7c0d2401d807e012c017802b062e018411f8283068601cc4d0820d101e20cc1af831506121f2c06f811300fa00740cc882903061eb43d486ce833307240f981988393082c1598a968333066412e80f904b106661598b0101f22c4200ec9a1005e08fc03982bd25ea0d740468aa9003a07cc0cc401d80ce14d42ae8553057200745f041998332055459f41838ee2246c12d85f0803b13b45b4801d092e138401287cb06fe11042d18db481ab00ac18b807d007e021c033835f0f9600941418ebd01262dcc4dc83b6805700fc0e4818301aa00ac141873f20a607ac03489db03f107ae056802502e6023c4f082eb03da41c20e4c18300560a0413e829b0e7e49448708baf249e414c1d489c1024a15f4278831d0c323cf20c1c183050208441d480d503d6023c01581c9015a0b7a108c02b007e060c0e48c2a83d70a0c06a8235005600fc0f583f12656072604989dd0d1d060e01280d4825704ac029804b19f2359c96f8d7682570a0c68b40d58506345c01f804b00564a7c40e80cb9cba35d467c8d671aee08441f883e5101635b46b5887d0b3a024c3ff81251ade15e4065857e81474d346ba408f865e0bdc21484411382084a015c03f05060d1c015873f045a0d54051402b811e0d1c06a803f05060d5401580a3825608d40f583fb055900ae01f85f105361aac034911b0d4a0b2c0518f5704560724015408f868e0354025803f05060a0414d835504821f4c31f806903f2060c268903902e62fd4284921d1382109c0478a5f14b608cc157827a8307060c1154241877621dc31f4183853a09041328947243a29bc213808f0c7d04ae0958182803b04ac00e40ff825603fa11dc12b0475067e095819e821304ac08442c582560b120a5c12b02950b9e0958e2e813304ac04c40d382560b9a027c0d3009d07ce09581f2809704ac02540d981a60362198c0d30c190cbe095838e865704ac231432782561b62189c0d3073101ae069806a8253034c0944311825614e2187c12b20610c1e0958fd2860304ac33642fd82563f0a17dc12b19450bde0958a1a85eb034c7c042f381a63d0a170c12b18c10b7e0958c5085b7034c5fc42c982560b2216cc0d31e510b560698eda85a3034c1e542cf82560daa008c0d3002106ee06981ba8597034c44e429b825649ba148c0d311ad09f60959294810f04ac043427982562432134c12b121509860958a2884bb04ac5114259825628d2127c12b1441090e0958a2a847304ac517423382562802111c12b142508860958a1c842704ac50b420f825628c2105c12b141507fe095845e83f704ac51640d5868e1cf406a83550de90356095873d00a600fc93784b101aa0d547259071034a446c051933d0a5600aa0d2c12b25c604be095812e81ab04ac140926f06aa0eec39e8053100a03544ee810e81ab04ac27d806908ca03520c0c4d1047e017476b8ebd057248d4405880f103e205c419818114920a4410f8d54830304ac0c08a23141628d415e81f301f1060699d812b1fa602dc08c91f910861fb42de413381a6098c07a8753072e1bbc373858d15b503d6131880518e9035609586ab047200140c140d382561442053c56702c5027e36b8898803b28240768a10801b003414680d503fe00360068dab0266034c68e8dad1aca00746d4803f1b3e083c1f28da1196e368a00ecdad001a36ac6b2869101a634741278133025603d46cf83e91b462f0404f8da1003a029a07ac3fb1b59034e6d680d31b460f9406ac03b1b3d034e069803300ff04ac03f40d381a609fc6a840d381aa34e409980d31b5a00346d58d650d2200ec1488d9f0dd60f941fd8da11b4632dc6d440d58256095c601827f1b3e06946a840d3801a0604002409382564a02006cc1d0266034c006828d226e367c1388dad02e6347409583fb07ca36a46d18bd924d63d1483180931b4e33fc286872f1b5d034e8808132801b04ac2f4822104b209740228d391aca362c60e80531b5e034c5e28da101ea33fc06a81fb05b235e416882cf001a0b2c91289e483f7362c6b28d39047e04ac11181fb103235e441b87aa81ab011412e82590a0a45e406a820a83f707ec1678a2104260b2c99b40f582660884022812b01ea357c6cf8cdf07fa4a046d44221a1863cc46cf81ff99be0ffc6d641fba44a4b5a0d8c01f169d04ce0998d9f1b4a0fc46d641339b5a369401f81328303060411f812b218636b46cf81a51aa209fc1ff8cde834b36b4135828907f636a41f288751096368a0c0cdab0302347200ecda1007e00720c0c24f1ac904ce1fc8cde82631a1c0928c7302160692092c1250465028e99e80a2815f07fc6bd408f8266412c18682ff0256479c0fa8209015602dc05790a9175a31cc1a3808f0c42060450e8a351416288c1ae8671072a21c43da874b091228ac1c986fd026213ac276929b1202253c1644181a7520abc5848b01152e2c440aa807b0aba13b40c082c8811f04ac5098cb515b22a3c563808f0162457445d40af8156412c18680b702660bfc09a812b23ce08240568453036218845098ac1011e07749d48cb5127e090c56780af0faa1f441e1882b0fd221b456889a9053604f48c584ed043609ac1c980e317ea0d2424041b1815a114c2ce82210362)) (q (ReplayFast.packedGroup 6 0x2560ed815e811f110c0b64073856a063a032c44f26d900a65c38aa915d22cfa008c01100520b7c01bd0a906f100a60148011001202fc004863e805300441b1401b8c3a268a008c011158200dc014801100360d5456c403780220d4c547402980220d1c563401b802200a41598ad500d205543a5802903b200441598ad5001202dc1a18a5b00363dac5668ad31382412c2768acb05fe2b3c99980248053088c008c34300120d4c1aa834705be02dc125868700520abc12e8259041609a413c82330e9605543da940703ae006c16480111a7a13b41219209004900460eb87b50aaa171c45388a313364b9c3ae884700221b4c36a80e92356324438082c304da20ea014c24b001202dc1a3835506a60d0c54b8b0112e608845888a5f0e96055400d811b05922c242768ae91615006e3da809e80231d2c1ae884703360a4c8d5400980220b7c63980090036004404888cb006e00440148ad50e7e1cf44ce809105fe2a3c5638223158a296c08c80650296038c953817f22560d0c8548ad280cb00a40488a5b00222b5427c80251fb62b4a01bc73f012a042c27c80c280370024186801b0022414c004401b80060024861801118e602440148ad50e7a048400d91cb2516038c24884f9097a12bc0b480368037002463980291196024486182ff084e00fc143828d1c2209ac1a18ac704463dc45628a5b151e13e408c80e302fd0026032808f00121b94376801b06e9002600480650122023c0398011228e2d2c01480e302162acc56a83750d064834195928a80130194047807306ea002403b904b25750026032808f014a033c60780091d21033e0398065011e1cc40db83750cfa06ec16d85eb1b624de2052c01100e6023c03284db0252471404880a5019e12e48258369038224ca067c01100e64714642807680cb1ea403282dd0555029626184ef1062028403b406580e6023c0088065014a130c502883100ed029603280a5002207fa052c0651696023c03986bf19f61be490685eb00ed01965a5808f0d7e01cc00883bb014a09d406791cb140a218495c831b15aa06740328ddc819f004482581d4818702840ea8076811f01cc49c89fb0022451c5a588cb005226748258c2904d6023a039c01100e647148a38b4b119600a48258325078a03f2039c07300221712039c07304d6412c01488cb1696451c008808f95d63dc2039d04b0052232c5a5914700220eec14383c500e600665638ad9151e253456940118032030c047802d002202e412387910c5e05ec39986a1019e09ac1688029084e08246398f70819f1a84168828722460be492189088033023c00886a10c5e1e4439f873301720b4406c824680230244352801124521d0433b802922361a1c098899d03423c2a008c6a50ce61e440dd80cf234e023c016911b0d4a19cc3c881bb002200640728e5f046e0352072c0290f224de40988148819f4cf488d8009099a033c86180d58e7a091a067c6a52236002c339808f005a517a00cc3a5112e0064604408f805202b40478024815f3f7c03640839d16174c67e408184723e8c1274061a67e29da02ec35d011a0942023c61d1aad00be00e8047005e00cc13f90a10536059202dcbc71bb900be023875500a6049400e90a101a60a6c13e848500b6098c01783af0eaa0cf40e384850f5a03946e6805d125613ac0c3813705fa35b202dc125008e121400e90a905be03fa025c1d505d5011e02390a104fa1c1c14d8053024a007488990a900960c5c184805b006609fc12b8215010e019c030805d01fd018603087a70cb60bd2030c12503ee0cc418983a3246204ba02dc271050a3524131404b844a09bc1388285231e0a82023c01d22264f34023801d06ce26ac0e18151199a014c131822905e62e2a023d0a104fa1c1c5fa823106164f349bc80c104ee0bcc285402b8d0e02ac0d881f8803b0d4c01f801d1aea00ac023801f06aa23aa023c283003a016c1a6802b04c6012c0cb823f05020a6c15d8e8f026e345c93c90670752011c1bd821d041a0b5c17682e509a6202c41a887d00c22fb40c3929b026635c42768e6080c333e46bb81b30f5626b477a405b80960a0c00e8197005608fc14d82ff0c1e014c022825b134203fc02d8d17041a202c4088817116e01846bb90491aea29f42ce81891ae20fec47f87691db23c146a785ab0d622b8436d821f0f7619ac0004061808a03fc927804524a213b43bb8b69087e35b4067859d21d9016e00e812a805f016c7ec401d86aa00fc015823f00960a0c140827d05360d1c184831700fa0b3400e8263004a419c0178c2b0e322bb492480af0776024c07a810725961ad4041401d868e00ac184831700fa0c5400e800b007e012c141828100e60bfc029825b01020184012817306fe02dc06f80d501f213b4162823d022615e42568181054e0ea46bf938a830341541834113869e13446e0906281f301f427681d480c30c2418b807d062a02dc039802500c20eec18380df1b6a0754276830f01aa41549e08aa881bf110421f820e81ab03541874081862e0c54040850881ab29bc5b48b3716da2a840ee80f88103014c184831700fa0a6c9278173178a3a1418b83150102487427383d705d5020618a83170a0e09f4184807d00e60bfc0ff809307760602030c1ff010236d2017c02520ce07fc615401d868e021c015801d06be) (q (ReplayFast.packedGroup 6 0x1243c1828d0512015c88b85650f8d002e6ba80030066002c01f8cda80170fe40054033807e336c2008d708063000c0a5402d86aa00b2011c023050900b6001802d2152021401b82fb006212fc0194031804600b401880cf16960c7401a80390f0e1d3c35b8913050a08c40a380c5086500e63c387510702008c98b40378ea65062018c02d010a42a401884bf020237347b1800305f600ce0ea805a8063000c09a802d006242a406780230f1a12b431f81d505f6383c494402da142067c011c2831fce00fc14180228057000c0ea4023800600cc01190a90095007e00182e68033000c5758018802b000c07f40138ac20022007c0030125002e6b6859d01fd001635e87c7019e4ae2001c005005a007c00190c301c2073c0084003800a00b420c800f0d5600b4143802b000600dc35286730016004c2ce90070b4605840d340138d4a19cc33a933d0d56001401682d909e64d2c2ce84f928560e2499381528017003c01b86a51382000c01586ab00d2002c002801f063a004c4ed80a2802700b400f8e3901ae04b4009801500a900de00783788007003c99e9229000500ae007933d245201a4005801f002200243bd81ab0639003e034800b000a00b400f800f017227646e480e707be1dec008400f805a001420c400b800a003c005802d1c3a02e400f9229267a00e400880038ef6001400180ae801f002c002802d083202e49148005005a106400580b923e21e243a080b70e4233c495b8df68017001400f800b083a030a005c0ad000a091c001904b01310016005800f0056001400f8037081641048624037801e00140f680b90c02002c33b802d003e00ec86f809d006e18bc79f814307c100ee005801f010500de0278b58801f2774002400b800a2774016801f006e02e439f800f022e2fdc0e287a5001600445ec8954801f00dc05c803b005a003c01e403b807600b401b828d003e001439f8baf02e6103c229828700e2015c16a807d00860d7c69a4043805a0a1c01d87a70e7e001400f822f0a8607e201dc02d006e0a3439f8005081e102c229867700de0e34143807100ae0cdc2918e250ff613ac0a78508806f01a40ae80048057091c05c80ad00860952002c005201a00b41434005803e001405486a5003e00140548037201a302c5e183b905da1942002c01f05e20014005821728120f542dc875b01761a92002c037003e08642d883d5002645340de80690022430c002806d0d56109c00f86870d4a04dc0d0802a806f403400f803b048e02a435285e90c02227c0778b58805b00dc00e807f008a00dc01680be80ff01fc01b8105008b1aac02280a080ff007401b40458d56168c01b801d06cd00de01b802d0d4e412c01b802d0e3a02b201bc069008a00fc6b38045006e007c01f824721f617a4300810d000e277c22b84911a2e35d41fd83e51ae235ac16780ca808b00fc12380370c02007c008804503160a041b14045803e03d40084037803e00dc88d8010806f00fc123801f006e38e435240378d56109c00f8e37015606d4003401f803e00dc1418127003e007401bc045006d007e00f8045223501f66e0852512fd00e67808e0d07da3bf200fc16b0cee01b4022933d032a1a949cd801f00760a1c14682630622168c01c92b103a627541944039866a07ba00fc045003e1a940ca807f00fa00e427981cc80ff01140ca939b0d1e2552011c067010d001e6cd80231b1a026c66e807f07da36442008d97014a0dc400340a580463c246c6407f80fe337204dc023007e363203fc0231b1a3afc2008d968047366c04d807f01b2008a03fc37d1e7d008e1be8f3f06fa008c01983e500fe3642011cf3f1b1a33f4052802301370fec6cb40239a36363407c8d9d25be0f941f88d911b262f5418f80230d1e024c2078191013503e668d8d8d00a60f941f88d911b2605bc6ca849b17aa0c7c10340d9859e0f946c840a5848e36341fd83f11b2e024c6c94083a096020c06c81d5064e01a41b4836303860d1c12380a501ea2e9428440f5a09603640ea8327010601a4123836903860d8c1a380a5055214241408bb517aa1062052c6a50c021c443d893790c5e080c36582270149036682580dd01b2412c06e80ad0c7e2d2c07a8ad501f20bbc7dc40f9815a2b5431f8ae3248e377a07ad04b01ba03d2041d04b01ba020c092835506ca033c31f80f881bb109c0e882fa8107020c05c80ad0c7e2ad44a24083a096020c0ea80a193ba116a041c789228e02b41be80dd15aa00ec82580a1133a02dc04182ef04e60df406e8fb303e212bc13240f98f1207a44ce82a48143412c07c80fd03aa0bec07f82b100120094008837d0c7e028461540fda28e03e4825806902824de428440f9801e451c819814d09e2050207ac2531ad90196046806481cb1bd442793611bc5022e30d87bb0116233c47393bc81171f6c3f7893f03724dd203ac0d5016d01761428033010d01662aa909f114a230c83d88a3108e22bc22787b906b24e546488155030a1d2c20480750eea1ad408a805d0642022c02c40d586aa033e06a8317019d035606780490545033e854800900921e1c5a080fe8093012466c873d06c5012606786e90dc60a4439e80d52096012206cc0091ad903560108008816b002405a40cf8dc61ba4251829f0595030e825806c809b124402640a58c02036204fc4430401) (ReplayFast.packedGroup 6 0x4c6c45488c903ca228c4138005003e082c54782b3214e09ac006802305fe0d0c1aa80411559007e0018051002602dc003931b115223240f288a3104e0d4c017801f214d00be0f381e3044608cc8a38bad03be0bfc1848259259a093a009c0030cd6001400380d5005e096410581e306a608cc00981df0e5900be0018323000d001600280b701aa00bc003854f00060c8c01e80070a9e001405b81db00060144a1788a520f605c4248825904ba441c048824c807b001c2a78005016e00bc001866b03b60144a1788a91192229483d817109221efc01e8259068e040c009810b0466093434d8cff0ed612ac1ff81fd0d0900f6003854f005e0c8c001402f800a02dc04880070a9e05c42488003021600f42be802f19822c443308e94807b001403a402f805e05c4248800703b6000c028854f285e229483d857d00f600f453d88cb0d0a05545a1403d8cc2019a017c005016e05c400180d5119609643308300803f09ac011400d8cd6188c06388e2800b007c289801f001a001c0ed800300a2153ca1788a7111605c42488045005e12442ba875306aa323c1b38341037e1b44002853302b6119c30e80e3095100be38f800703b6000c0288171008e00f41aa84d500460d040d7875300ae1b4403882ad067600bc567403d8e3e05c45b1803c808f01741744045a0de163c0018051000e299c127807b0289007e003871f0a9e05c424880030afa00dc2488171000e007c2be800d0a9e000c02882591662166c03d8b11012a406453d830b0089007e17f849102e215f400680070e3e153c0018045006e08fc001800704b2007c2cd90191621011602280831661011638f8491000600de3308048801b001c38f80030a9e05c42488037008a1bd42be800d0e421f047e4400d892205c4022857d006e183c001800703b601442a7942f114e238400692cd15b2096403d809514f60c541744045800e076c00180510a9e50bc45388e10a260a5c3688171092200f61aa8340806f000c00381db00a2153ca1788a711c2003438282d709221efc886872305fe1b4436b801f06aa00da00fc00300a2001c56c879704b201ec5dc8343068e25045a1400d8e0a0c0c023400381ba001c001835500c200ea001c003000e010c00680b70f7a007c5dc8023007e09ac93a88a3007a086c022805b228e428417f803b035a02b2022c04303c201a402588cb203247140278055008a0d640aa811901e101a60348042807b49d4451882700864c9402a90190096023414c401f800e003405b87bd0006010c00f803f03c6016c01e804b00d3023403d80b2807b078c02d80431196323c02791b50075003602180d5001a00f4046804b119601ba01ec00701aa00ec2b0804303c210ec05a4003800e00f401d807700fe01842b08003016d0186021834706a6013c8da805a8007001c01e803b00ee01fc0218bb90136000c03480608137001c01e803b00ee01fc5dc91470612018203fc0430022232c02791b500b60d4c0064077807a0d0c00980b700ee00fc0f18bb900fe232c0084077826a0d0c01e806100d201be639807e80d3232c7188010807b001c0218b4b01aa323c85082ff016e00fc02d87bd24ea229c45487e90fae00f48d0813d037205dc05840538ea6159426a403d86aa003200fc1e100d2068a007c10b001d001e00382ff003e2d2c5c1401f803e2a9c01e823902fa091458588cb1679007e4ef8007800e007c5a6803d15a6187c11c82b500a235d46b680f71ae60174029806f118e03541868c1d014a2e0c0bc835f0d06389469a8ef6803f2d340038077007a08e400f9019062a0c5c59582b714e901de5a68007007a014411c8315062e29d404580b680a3111c05c8096806700cc53d404d815235d2019c033006b19846ba40338922042c014d3cd00161244014824d009a0962014d3cd001600a482590a909220d1c1a180b705fe0ad411583090066213c53d8aad16862cc408c80ed02fd00ce9e680290f760d0c17f84911a2200cc01a87050e4a237446f88c3013601dc028409b94d203b454d40778e960e6c3458772806b4d04533403389224f34014861b01b500a6248800e801707d41b4831700120c6427c80a321520074014800b006600d48ef8a7c80e30a3492c80cc8047008c144406b839636d2033c02b1f69012637a884f1f9100de1ab90ab068100d6005886e8007000c01e402980162552007c09b009a00ea002c037001e014c0028391005201dc0354029805200142b2804900ce0e7c055803503ed01ae06e8d6c806b428414d850e800b01243c1877d005215940358b0f0a3e0a342f680050dee1b0c01a406b80e20a2201ac405282d00a602b8783009200d4587857100520a2201ac037006a1bbc1b94035806e003c3be83730dce0bcc497806a8053019c01a4003800600a205cc00301bd02be001818080c3000c03040ad80062d3a055c003031902a60018248814b000c08440a3800606a2050c00316d10276001810e8137000c781409980061712049c00301f5021e0018306810b000c5c9407f8006394203ec0031c1d01be0018b5a80db000c170406980061f1202ec0030c7d016e0018aa880ab000c596404f80062cfa025c003161901160018b5c8087000c107403f800629da01ec00316fd00ee0018b868073000c0ff40378f0642a201ac05d051100ce43780e11a06)))) (q (q (ReplayFast.packedGroup 6 0x1efc028800918e6082c00282610026096402981fb1876228c44d88470a7a0d5400680b703b6323c5a5802304660bfc1358019119609743a6939d1ec2007c111801b0c3a408c145401f8012004c12c800300a200646478233001a02dc80c8080803300240098259191e08cc00380030f7e0144639820b000a098402981fb187622bc0ab800d016e076c11080110b1e093c992829508d9004e00680b7000e0024639820b04f2000c0288c87129a22a412e88c911960d1c11081e504462ee41198013002f04ec718824e8027000c335800918e6082c00381db0e590036003800918e6082c001805101aa09644a6825d001a08cc46583470ac20884111878f012d0036002800909fa0982004c021001a00240018051000e2c4406a8355016e004c52f820524ea2b04453858f11c22bfc00c82d30a6a270a009c009001a323c588400d80060024006801100690036004800700061efc028800d016e0244639856106860d1c009897312ee297c54b8b010aaa055402480e90de1004e00680b7062e31cc00380030f7e014400982b30cd620ac46688e3018e1a72006d06f0019004e00180071156005c84f400d8012001c0f0800300a2009c8a3800d24ea228c452884720f6004c159897312ee2a5c2aa811d16020d1400f400d804e451c3b180090006001c52f808714b2427c45188270019009e3b180090612009c043804c804f001c01085510031008600180070566019200cc0090006001c0138afe8013002429a801706a642840b1895e802f14d44ab8bc70ea61352004c0210006014400b800900a9005e01688cb0056008400b82d7000e000c84f88a51186228c44d8847016e00bc4ae8959158e2b643a586a92556296c00c914706a60bfc053802315a209ac0ac939d00622daa00ccad9158e25644ae80070006427c452907b03c200645478079220e0d140748058805f000c15a8014805b00ac010800500da024c6ba402b80420014001800700562b3406a8c8f016e0814537402b804200b400b88cb06aa38440118367218609dc0e0802f057e015c0158e26805f0bcc48389c88043406400bc005002e2c940108b31214203541aa8c8f16960d9c18e81c3005e2984489822904ae096c7e780d3086500be37786e71235008600b802f0042078c54c4021805e001c001909f002e00844c688a5118641ec451828f03c21efc02888cb01222ee458f80b706861d2c01e8185272a10248158044805f001c001909f002e263445288c320f6228c44d8847051e07843df805114ce00bc05b88cb163e1d2c3548041153200f40c293950812011638086ff202901064658b1f0e96001c05b898d1312001459280030f7e01448a3835305fe029c0118b2904d6056428b851500630cb435d80d1078e027c0c982c2805f001c001909f002e008401787f3153100be0038003213e005c010898d1312229483d81e11196158458f8343220e03a4024402191521f5c00381e10006014456282b50042299c16390dd01122c8c4658c730d062c7c1549427153100860018ac5115223240038091016e19840394017802e008401780d5210e2d2a017c00300a22b6415a80548043005c6398003004200bc5474021802e232c0038003051e00140288021158e00be15a80348043427c45288c320f6228c42381e10f7e1d2c0c29395220e102464883452056432403c80c918fa0b0441188210fc222dc07980270db9005e46580070006427c45288c320f6229c42088a303c200140288045005e41bc02080b7004231cc9078031062e070c00b84ef008e1bf4384874116ea2a8c59c8099023d011e0038003213e229c4208045119641bc0f088a3114a41ec461802f008202dc0108c730ac20d0c002803109de011c08c82e306b61efc028804b155a018c02ac02b1ad9012e0038003213e2294461804b15e62a6a025c00703c2000c3df805100c600d2024d09f114a41ec0f0805901d6441a023c0070006427c45288c320f6229c44981e10f7e29a453d8a5514e248e40c2874b220e136432f807911121142020c00300a2001c3829325124e31cc0018051000a1c7c60388cb201608a41478007204e00f45ff83551696030412b825b04ee0bcc11d8432807b211c3df81850e9632449ca839b068a102435490c90d6a02f2017c045000e000c84f88a3008200bc01e80b6805f0d6c0018051000e1c14992802e808b086c022803d862e00f2022c21b06b6001c001909f114602dc3828027005e010618a803d8222097a017d1c51196001400380030f7e29a45378a6d0cd20e6c0cd8a7b0e9a0d54489941b14e5009e84f88a70fd242f200fcc91220e03240c2802700b1004e6ba86610005001600980050922000c0038c7304162a5c0f088cb1536007c0488c8f016e2ab49f7874b22a20d0c91282ff0616503a00fc003000a31cc01780b701aa2ab400f80090069007e639800500262a5c4658a9b005e02dc06a8aad0e96001c52a801f0006082c84f88a7112621943f481e100a2158480c831706862a648a881190da22a7409c849d094a13641df8aa30c1e4f9a017c007000a31cc52a801f0006082c84f88a711c2004c54b8051040a2a3c80c8a99204e017c182829704362ab43688a611225007e2a580068027001400380130a6a14dc00f84d50ea64284552401f8026124473740138006014400980b7000e) (q (ReplayFast.packedGroup 4 0x191400e8009000e01ac12a80e5270a00ea004c005000642a4825801d179a417a003c001000a000c854904b003a339c03d8c731541001602880b901590006001800b0002000c9e6825918e615741054001800642a405b80430002088c30e8007000601449e6825900220bfc1a3825d0cc2048c5794001800e001400180b700864f3412c87b70012003412780130442412c83782ff046631cc1a3820b04ba1d2c0aa80970c364c3c000846f0d3e2372009c0b7001a093c38280090086000c9e682590f6e19ac008831504660d1c12e839b10b2025a008d04b000500368f38002801342a40014007a75e000a002c003275e02dc0218c730416075c119906f0446187402e8dab03ae08cc0218003279a09649ab86611d3205d4727801d2095000e00a800305fe2d2c0084003801a00140048261000e000c3df805118e6082c00880d506aa014c6478367169602dc01181fb046606fc135853d1876229c45187e9108e226c009825d0e9a41ac7b0939d02ee099c1ee828a802700140048261070216cc20d86ef11e100460048c73041609e4001800704b2004c4658347044200442b08bb9016e005c11940138012096400180070416076c12e874b068a023a006c0190012004c12c800d016e001c639820b03b6000c5a582ff0b26025a00cc0070006) (ReplayFast.packedGroup 3 0x2600193cd209600ec00580b7000241bc1848a7b1662252c5a9400798e6001c001800b279a124437a800d001241bc01940098006002c05b800f000e186c004805d1ae5003e001904b001a002400593cd09221bd484b8a6b20de231c03e8f36801b31cc00380090006002c9e68491000a109c05b8001026a042c06d93a501150026001904b00164f3424886f50002001c15a800918e62b648348315005100262ab80030016001c002859d279a124401b40078006412c17f90a90686124400580b7279a00ec4278353068e016c007804f0ab613d4185874b010a059a002c00300164f3490e8535216e00146b690a92096))) (q (ReplayFast.packedGroup 2 0x44537844d12962c1c80c8b24802341bc007c003001602dc003800d168e186c0038003001601740368d72801b000c27d80090cc2001401c8003001602dc000904b1aea009404e861b061202bc8e2825b1be500260038005084e000c00580b700024f3401d8b6d20960bfc0048ad9056a2d4c04584fb14f5) (q (ReplayFast.packedGroup 1 0xfc000800b000600140ee8009084e42a48258c73068e0bfc02d804f00f622ec3fb87f90fd21f5c981813e8017001c001800b016e00040068b47001e) (ReplayFast.packedGroup 0 0x3000e002c05084fb0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33717 : (runProg 6 (evenMask 217) (s33717,get4 s33717 0) p33717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h86 h88 h90 h96 h100 h102 h108 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33717 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4737 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1944 38),(R (R Z5995 u4 4) u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2624 113),Z6908,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3701,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1110 86),(R Z5015 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2121,(R Z6391 u88 88),Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z7148,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z498,Z3884,Z498,Z498⟩,⟨Z1402,(R (R Z5419 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6738 u4 4) u68 68),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3023 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z693,Z4348,Z693,Z693⟩,⟨(R u38 Z1729 38),(R (R Z5582 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6812 u4 4) u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3213,Z7758,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z4813 u26 26) u90 90),Z940,Z940⟩,⟨Z2027,(R (R Z6027 u4 4) u68 68),Z2027,Z2027⟩,⟨Z2667,Z6978,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1167,(R (R Z5108 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2154,Z6559,Z2154,Z2154⟩,⟨Z2891,(R Z7205 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z539 79),Z4056,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1452,Z1452⟩,⟨Z2331,(R (R Z6755 u4 4) u68 68),Z2331,Z2331⟩,⟨Z3086,(R Z7546 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z716,(R (R Z4406 u26 26) u90 90),Z716,Z716⟩,⟨Z1791,(R Z5768 u100 100),Z1791,Z1791⟩,⟨Z2495,(R (R Z6830 u4 4) u68 68),Z2495,Z2495⟩,⟨(R u63 Z3244 63),Z7812,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z971,(R Z4864 u100 100),Z971,Z971⟩,⟨(R u38 Z2043 38),Z6131,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2699 u100 100),(R Z7020 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3814,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1248,(R (R Z5208 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u108 Z2175 108),Z6660,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2946 113),Z7271,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4133 u26 26) u90 90),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1499 u95 95),(R (R Z5530 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2354,(R (R Z6772 u4 4) u68 68),Z2354,Z2354⟩,⟨(R Z3119 u128 128),Z7645,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4500,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5829,Z1871,Z1871⟩,⟨(R u113 Z2534 113),(R (R Z6848 u4 4) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z7838 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1018 u88 88),Z4953,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2080 u102 102),Z6232,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u38 Z2767 38),Z7067,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R Z5270 u100 100),Z1364,Z1364⟩,⟨(R u108 Z2219 108),(R (R Z6721 u4 4) u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2991 u26 26),Z7376,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),Z4204,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5565 u26 26) u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2377,(R (R (R Z6793 u4 4) u68 68) u88 88),Z2377,Z2377⟩,⟨Z3175,Z7720,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z767 15),Z4648,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1928 38),Z5870,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2550 49),(R (R (R Z6867 u4 4) u68 68) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4748,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2002,(R (R Z6003 u4 4) u68 68),Z2002,Z2002⟩,⟨(R u113 Z2635 113),(R Z6918 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5044,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2131,Z6448,Z2131,Z2131⟩,⟨Z2860,Z7154,Z2860,Z2860⟩⟩,⟨⟨Z507,Z3984,Z507,Z507⟩,⟨(R u96 Z1425 96),(R (R Z5425 u26 26) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z6742 u4 4) u68 68),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3037 63),(R Z7524 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z697,(R (R Z4369 u26 26) u90 90),Z697,Z697⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5586 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6817 u4 4) u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u128 128),(R Z7766 u118 118),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,(R (R Z4819 u26 26) u90 90),Z950,Z950⟩,⟨(R u38 Z2031 38),Z6040,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2678,Z6994,Z2678,Z2678⟩⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5112 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2159 u44 44),Z6571,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2910 u88 88) u128 128),Z7239,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4068 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R (R Z5516 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2341,(R (R Z6760 u4 4) u68 68),Z2341,Z2341⟩,⟨(R Z3095 u44 44),(R Z7553 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z720,(R (R Z4415 u26 26) u90 90),Z720,Z720⟩,⟨(R Z1813 u100 100),(R Z5774 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2515 49),(R (R Z6835 u4 4) u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7816,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z977,Z4883,Z977,Z977⟩,⟨Z2047,Z6156,Z2047,Z2047⟩,⟨(R u49 Z2706 49),Z7031,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1277,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1277,Z1277⟩,⟨Z2179,Z6672,Z2179,Z2179⟩,⟨(R u113 Z2955 113),(R Z7276 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z603,Z4144,Z603,Z603⟩,⟨(R u96 Z1529 96),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2358,(R (R (R Z6777 u4 4) u68 68) u118 118),Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R Z7665 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4572 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1880 38),Z5843,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2538 113),(R (R Z6853 u4 4) u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z7851 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3658,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z4967 u26 26) u90 90),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2084,Z6264,Z2084,Z2084⟩,⟨(R u63 Z2814 63),(R Z7091 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,⟨Z1371,(R Z5275 u100 100),Z1371,Z1371⟩,⟨Z2229,(R (R Z6725 u4 4) u68 68),Z2229,Z2229⟩,⟨Z3002,Z7445,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z658 79),Z4232,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z5569 u26 26) u90 90),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2384,(R (R (R Z6797 u4 4) u68 68) u88 88),Z2384,Z2384⟩,⟨Z3194,Z7737,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z788 79),Z4672,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1932 38),(R (R Z5957 u4 4) u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2571 113),(R (R (R Z6872 u4 4) u68 68) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4765,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2009,(R (R Z6013 u4 4) u68 68),Z2009,Z2009⟩,⟨Z2652,(R Z6951 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u15 Z317 15),Z3718,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1130,(R Z5063 u100 100),Z1130,Z1130⟩,⟨Z2136,(R Z6528 u118 118),Z2136,Z2136⟩,⟨Z2872,Z7162,Z2872,Z2872⟩⟩,⟨⟨(R Z511 u90 90),Z4004,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1429,(R (R Z5430 u26 26) u90 90),Z1429,Z1429⟩,⟨Z2312,(R (R Z6747 u4 4) u68 68),Z2312,Z2312⟩,⟨(R u127 Z3051 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z706,(R (R Z4376 u26 26) u90 90),Z706,Z706⟩,⟨(R Z1763 u102 102),(R Z5615 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2454,(R (R Z6821 u4 4) u68 68),Z2454,Z2454⟩,⟨(R u63 Z3233 63),Z7793,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R (R Z4823 u26 26) u90 90),Z961,Z961⟩,⟨Z2035,Z6064,Z2035,Z2035⟩,⟨Z2686,Z7000,Z2686,Z2686⟩⟩,⟨⟨(R Z375 u4 4),Z3765,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1189,(R Z5155 u100 100),Z1189,Z1189⟩,⟨(R u108 Z2165 108),(R Z6596 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2917 49),Z7251,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4092,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R (R Z5520 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2345,(R (R Z6764 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u108 Z3100 108),(R (R Z7562 u88 88) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4440,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1819,(R Z5779 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2526 113),(R (R Z6839 u4 4) u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z7821 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,Z4896,Z985,Z985⟩,⟨Z2055,Z6168,Z2055,Z2055⟩,⟨(R u113 Z2738 113),(R Z7036 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R (R Z5230 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2187,(R Z6703 u118 118),Z2187,Z2187⟩,⟨Z2965,(R Z7288 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z612 u68 68),Z4172,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1536,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1536,Z1536⟩,⟨(R u38 Z2362 38),(R (R Z6782 u4 4) u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3152 127),Z7689,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4584 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),Z5850,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2542 49),(R (R Z6857 u4 4) u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R (R Z4973 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,Z6284,Z2107,Z2107⟩,⟨(R u63 Z2826 63),Z7129,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3875,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1382,Z5295,Z1382,Z1382⟩,⟨(R u108 Z2272 108),(R (R Z6730 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3012,Z7485,Z3012,Z3012⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5574 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2393,(R (R (R Z6802 u4 4) u68 68) u88 88),Z2393,Z2393⟩,⟨Z3198,Z7745,Z3198,Z3198⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4688,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1936 38),(R (R Z5964 u4 4) u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2593 u118 118),(R (R Z6880 u4 4) u68 68),(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u90 90),Z4780,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2019,(R (R Z6020 u4 4) u68 68),Z2019,Z2019⟩,⟨Z2663,(R Z6969 u118 118),Z2663,Z2663⟩⟩,⟨⟨(R u79 Z334 79),Z3724,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1150,(R (R Z5102 u26 26) u90 90),Z1150,Z1150⟩,⟨Z2144,Z6547,Z2144,Z2144⟩,⟨Z2882,(R Z7170 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z518 15),Z4034,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1439 96),Z5484,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2326,(R (R Z6751 u4 4) u68 68),Z2326,Z2326⟩,⟨(R u127 Z3062 127),(R Z7542 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z712,(R (R Z4392 u26 26) u90 90),Z712,Z712⟩,⟨Z1785,(R Z5761 u100 100),Z1785,Z1785⟩,⟨Z2478,(R (R Z6826 u4 4) u68 68),Z2478,Z2478⟩,⟨(R u63 Z3238 63),Z7802,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,(R Z4839 u100 100),Z966,Z966⟩,⟨Z2039,Z6091,Z2039,Z2039⟩,⟨Z2695,(R Z7014 u118 118),Z2695,Z2695⟩⟩,⟨⟨Z383,Z3793,Z383,Z383⟩,⟨(R (R Z1204 u22 22) u32 32),Z5177,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2170,(R Z6623 u118 118),Z2170,Z2170⟩,⟨(R u49 Z2929 49),Z7265,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4108,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1491,(R (R Z5526 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u38 Z2350 38),(R (R Z6768 u4 4) u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3111 108),(R (R Z7566 u88 88) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4476 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1839 u44 44),Z5818,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2530 113),(R (R Z6844 u4 4) u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z7830 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1000,Z4920,Z1000,Z1000⟩,⟨Z2076,Z6203,Z2076,Z2076⟩,⟨(R u113 Z2745 113),Z7050,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5234 u26 26) u90 90),Z1343,Z1343⟩,⟨(R Z2212 u44 44),(R (R Z6716 u4 4) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2986,(R Z7310 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4197 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5561 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2366 38),(R (R Z6786 u4 4) u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3163 127),(R Z7710 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4636,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5861,Z1923,Z1923⟩,⟨(R u49 Z2546 49),(R (R Z6862 u4 4) u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3397⟩⟩,⟨⟨⟨Z258,Z3691,Z258,Z258⟩,⟨(R u86 Z1058 86),(R (R Z4977 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2112,Z6335,Z2112,Z2112⟩,⟨(R u127 Z2841 127),Z7134,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,⟨(R Z1390 u95 95),Z5306,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2280 108),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3016 u90 90),(R Z7502 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z689,(R (R Z4316 u26 26) u90 90),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5578 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2398 u102 102),(R (R Z6807 u4 4) u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3202,(R Z7752 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4708,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1940 38),(R (R (R Z5976 u4 4) u68 68) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2610 49),Z6891,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4738,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R (R Z5996 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u113 Z2632 113),Z6909,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3703,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1119 86),(R Z5019 u100 100),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2122,(R (R Z6395 u88 88) u118 118),Z2122,Z2122⟩,⟨(R u127 Z2852 127),(R Z7150 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1403,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1403,Z1403⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6739 u4 4) u68 68),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u63 Z3024 63),(R Z7515 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z694,Z4356,Z694,Z694⟩,⟨(R u38 Z1730 38),(R (R Z5583 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6814 u4 4) u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,Z7763,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R (R Z4814 u26 26) u90 90),Z941,Z941⟩,⟨Z2028,(R (R Z6028 u4 4) u68 68),Z2028,Z2028⟩,⟨Z2669,(R Z6980 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1168,(R (R Z5109 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2155,(R Z6563 u118 118),Z2155,Z2155⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z7208 u88 88),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z543 79),Z4064,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1464,(R (R Z5513 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2338,(R (R Z6756 u4 4) u68 68),Z2338,Z2338⟩,⟨(R Z3092 u44 44),(R Z7548 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z717,(R (R Z4408 u26 26) u90 90),Z717,Z717⟩,⟨Z1808,(R Z5770 u100 100),Z1808,Z1808⟩,⟨(R u108 Z2498 108),(R (R Z6831 u4 4) u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3245 63),(R Z7813 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z972,(R Z4865 u100 100),Z972,Z972⟩,⟨(R u38 Z2044 38),Z6135,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2700,Z7021,Z2700,Z2700⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3823,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z1259 u26 26),(R Z5212 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2176 108),Z6663,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2947 113),Z7272,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z594,(R (R Z4135 u26 26) u90 90),Z594,Z594⟩,⟨Z1500,(R (R Z5531 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2355,(R (R Z6773 u4 4) u68 68),Z2355,Z2355⟩,⟨Z3124,Z7648,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1873 38),Z5830,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2535 113),(R (R Z6849 u4 4) u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7839,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3651,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4958,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z2081 u100 100),Z6244,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2775 u22 22),(R Z7085 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5272 u100 100),Z1366,Z1366⟩,⟨(R u108 Z2223 108),(R (R Z6722 u4 4) u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2992,Z7382,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z648 79),(R Z4216 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R Z5566 u26 26) u90 90),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2378,(R (R (R Z6794 u4 4) u68 68) u88 88),Z2378,Z2378⟩,⟨Z3177,(R Z7728 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z785 79),Z4658,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1929 38),Z5872,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2551 49),(R (R Z6868 u4 4) u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4754 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2004,(R (R Z6004 u4 4) u68 68),Z2004,Z2004⟩,⟨(R u113 Z2636 113),(R Z6946 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3710,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5051,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2133,Z6495,Z2133,Z2133⟩,⟨Z2863,Z7155,Z2863,Z2863⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z3993 u26 26) u90 90),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u96 Z1426 96),(R (R Z5427 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z6744 u4 4) u68 68),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u127 Z3045 127),(R Z7525 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z702,(R (R Z4370 u26 26) u90 90),Z702,Z702⟩,⟨(R (R Z1760 u100 100) u102 102),Z5590,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6818 u4 4) u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3227 u118 118) u128 128),Z7767,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z951,(R (R Z4820 u26 26) u90 90),Z951,Z951⟩,⟨(R u38 Z2032 38),Z6044,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2680,Z6997,Z2680,Z2680⟩⟩,⟨⟨Z356,Z3762,Z356,Z356⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5113 u26 26) u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2162 u44 44),Z6579,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),Z7241,(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4072,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R (R Z5517 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2342,(R (R Z6761 u4 4) u68 68),Z2342,Z2342⟩,⟨(R Z3096 u44 44),(R (R Z7555 u88 88) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z721,(R (R Z4420 u26 26) u90 90),Z721,Z721⟩,⟨(R Z1814 u100 100),(R Z5776 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2518 49),(R (R Z6836 u4 4) u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z7817 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,Z4893,Z979,Z979⟩,⟨Z2048,Z6159,Z2048,Z2048⟩,⟨(R u49 Z2707 49),(R Z7032 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,(R (R Z5227 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2180,Z6691,Z2180,Z2180⟩,⟨(R u113 Z2956 113),Z7277,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4152 u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 Z1530 96),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u38 Z2359 38),(R (R Z6778 u4 4) u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3128 63),(R Z7671 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4574 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1891,Z5846,Z1891,Z1891⟩,⟨(R u113 Z2539 113),(R (R (R Z6854 u4 4) u68 68) u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3660,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1023,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1023,Z1023⟩,⟨Z2086,Z6268,Z2086,Z2086⟩,⟨(R u63 Z2815 63),(R (R Z7093 u88 88) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z470,Z3868,Z470,Z470⟩,⟨Z1375,(R Z5276 u100 100),Z1375,Z1375⟩,⟨Z2241,(R (R Z6727 u4 4) u68 68),Z2241,Z2241⟩,⟨Z3003,Z7449,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R (R Z5570 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2386,(R (R (R Z6798 u4 4) u68 68) u88 88),Z2386,Z2386⟩,⟨Z3195,Z7740,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z789 79),Z4676,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1933 38),(R (R Z5959 u4 4) u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2575 113),(R (R Z6873 u4 4) u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z902 86),(R (R Z4770 u26 26) u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2010,(R (R Z6015 u4 4) u68 68),Z2010,Z2010⟩,⟨Z2656,(R Z6952 u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z320 15),Z3719,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1133,Z5066,Z1133,Z1133⟩,⟨Z2141,Z6535,Z2141,Z2141⟩,⟨Z2875,Z7167,Z2875,Z2875⟩⟩,⟨⟨Z512,(R Z4012 u100 100),Z512,Z512⟩,⟨Z1430,(R Z5465 u100 100),Z1430,Z1430⟩,⟨Z2315,(R (R Z6748 u4 4) u68 68),Z2315,Z2315⟩,⟨(R u127 Z3056 127),(R Z7530 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z707,(R (R (R Z4382 u26 26) u90 90) u100 100),Z707,Z707⟩,⟨Z1765,Z5640,Z1765,Z1765⟩,⟨(R Z2475 u44 44),(R (R Z6822 u4 4) u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3234 63),Z7797,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z963,(R (R Z4824 u26 26) u90 90),Z963,Z963⟩,⟨Z2036,Z6072,Z2036,Z2036⟩,⟨Z2688,Z7009,Z2688,Z2688⟩⟩,⟨⟨Z377,Z3771,Z377,Z377⟩,⟨Z1192,Z5167,Z1192,Z1192⟩,⟨(R u108 Z2166 108),Z6604,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2920 49),Z7253,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z562,Z4098,Z562,Z562⟩,⟨Z1480,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1480,Z1480⟩,⟨Z2347,(R (R (R Z6765 u4 4) u68 68) u88 88),Z2347,Z2347⟩,⟨(R u108 Z3105 108),(R Z7563 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4448,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,(R Z5780 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2527 113),(R (R Z6840 u4 4) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7827,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3632,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z988,Z4898,Z988,Z988⟩,⟨Z2064,Z6172,Z2064,Z2064⟩,⟨(R u113 Z2739 113),(R Z7039 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3845,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R (R Z5231 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,(R (R Z6713 u4 4) u68 68),Z2189,Z2189⟩,⟨Z2966,Z7289,Z2966,Z2966⟩⟩,⟨⟨Z618,Z4176,Z618,Z618⟩,⟨(R u96 (R u86 Z1540 86) 96),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u38 Z2363 38),(R (R Z6783 u4 4) u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3153 127),Z7693,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4588 u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1919 u102 102),Z5854,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2543 49),(R (R Z6859 u4 4) u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3393⟩⟩,⟨⟨⟨Z247,Z3684,Z247,Z247⟩,⟨(R u86 Z1051 86),(R (R Z4974 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,(R Z6288 u118 118),Z2108,Z2108⟩,⟨(R u127 Z2834 127),Z7130,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3876,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1387,Z5296,Z1387,Z1387⟩,⟨(R u108 Z2274 108),(R (R Z6731 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3013 u90 90),(R Z7491 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z676,(R (R Z4313 u26 26) u90 90),Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5575 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2395 u102 102),(R (R (R Z6803 u4 4) u68 68) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3199,(R Z7746 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z793 79),Z4692,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1937 38),(R (R Z5967 u4 4) u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2597 49),(R (R (R Z6881 u4 4) u68 68) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z4781,Z917,Z917⟩,⟨Z2022,(R (R (R Z6023 u4 4) u68 68) u118 118),Z2022,Z2022⟩,⟨Z2664,Z6972,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z335 79),Z3733,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1153,(R (R Z5103 u26 26) u90 90),Z1153,Z1153⟩,⟨Z2145,Z6548,Z2145,Z2145⟩,⟨Z2883,Z7171,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z519 15),Z4036,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1440,Z5500,Z1440,Z1440⟩,⟨Z2327,(R (R Z6752 u4 4) u68 68),Z2327,Z2327⟩,⟨(R u127 Z3063 127),(R Z7543 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z713,(R (R Z4396 u26 26) u90 90),Z713,Z713⟩,⟨Z1786,(R Z5762 u100 100),Z1786,Z1786⟩,⟨(R Z2479 u44 44),(R (R (R Z6827 u4 4) u68 68) u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3239 63),Z7804,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,(R Z4860 u100 100),Z967,Z967⟩,⟨Z2040,(R Z6095 u118 118),Z2040,Z2040⟩,⟨(R Z2696 u100 100),Z7015,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z394,Z3794,Z394,Z394⟩,⟨(R Z1205 u22 22),Z5178,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2171,(R Z6624 u118 118),Z2171,Z2171⟩,⟨(R u49 Z2932 49),Z7266,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z588 u44 44),Z4112,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1495 u95 95),(R (R Z5527 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2351,(R (R Z6769 u4 4) u68 68),Z2351,Z2351⟩,⟨Z3112,(R Z7586 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z737 15),Z4484,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5823,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2531 113),(R (R Z6845 u4 4) u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z7831,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3641,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1005,(R (R Z4923 u26 26) u90 90),Z1005,Z1005⟩,⟨(R (R Z2077 u100 100) u102 102),Z6219,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2750 u118 118),(R Z7051 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5237 u100 100),Z1355,Z1355⟩,⟨(R Z2214 u44 44),(R (R (R Z6717 u4 4) u68 68) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2988 u26 26),Z7356,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z643,(R (R Z4198 u26 26) u90 90),Z643,Z643⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5562 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2367,(R (R Z6789 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u127 Z3164 127),Z7712,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4638,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1925 38),Z5865,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2547 49),(R (R Z6863 u4 4) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3696,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1075,(R (R Z4978 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2113,(R Z6344 u118 118),Z2113,Z2113⟩,⟨(R u127 Z2846 127),(R Z7135 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨(R Z1392 u95 95),Z5307,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2281 108),(R (R Z6735 u4 4) u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3017 u90 90),(R Z7503 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z690,Z4320,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5579 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2399 u102 102),(R (R Z6808 u4 4) u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3203,Z7753,Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4710,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1941 38),(R (R Z5983 u4 4) u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2621 113),Z6893,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4746,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R (R Z5999 u4 4) u68 68),Z1978,Z1978⟩,⟨(R u113 Z2633 113),Z6910,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3704,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z5020 u100 100),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2125,(R (R Z6396 u88 88) u118 118),Z2125,Z2125⟩,⟨Z2855,Z7151,Z2855,Z2855⟩⟩,⟨⟨Z503,Z3886,Z503,Z503⟩,⟨Z1404,(R (R Z5423 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u108 Z2291 108),(R (R Z6740 u4 4) u68 68),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3025 63),(R Z7522 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z695,Z4364,Z695,Z695⟩,⟨Z1736,(R (R Z5584 u26 26) u90 90),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6815 u4 4) u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7764 u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z35,Z35⟩,⟨Z948,(R (R (R Z4816 u26 26) u90 90) u100 100),Z948,Z948⟩,⟨Z2029,Z6032,Z2029,Z2029⟩,⟨Z2670,Z6992,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5110 u26 26) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2156,(R Z6564 u118 118),Z2156,Z2156⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z7212 u88 88),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4066 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,(R (R Z5514 u26 26) u90 90),Z1465,Z1465⟩,⟨Z2339,(R (R Z6757 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3093,(R (R Z7550 u88 88) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z718,(R (R Z4412 u26 26) u90 90),Z718,Z718⟩,⟨Z1809,(R Z5771 u100 100),Z1809,Z1809⟩,⟨(R Z2504 u128 128),(R (R Z6832 u4 4) u68 68),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u63 Z3247 63),Z7814,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z974,(R Z4867 u100 100),Z974,Z974⟩,⟨(R u38 Z2045 38),Z6140,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2701 49),Z7023,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z406,Z3827,Z406,Z406⟩,⟨(R Z1260 u26 26),(R (R Z5222 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2177 108),(R Z6667 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2952 113),Z7274,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4136 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1510,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1510,Z1510⟩,⟨(R u38 Z2356 38),(R (R Z6775 u4 4) u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3125 63),(R Z7650 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4560 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1874 38),Z5831,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2536 113),(R (R Z6850 u4 4) u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z7849 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1020 u68 68),Z4962,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6248,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2806,(R Z7088 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨Z1369,(R Z5273 u100 100),Z1369,Z1369⟩,⟨(R u108 Z2224 108),(R (R Z6723 u4 4) u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2994,Z7387,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z656 79),Z4224,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5567 u26 26) u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2380,(R (R (R Z6795 u4 4) u68 68) u88 88),Z2380,Z2380⟩,⟨Z3182,Z7731,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z786 79),Z4660,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1930 38),(R (R Z5955 u4 4) u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2569 113),(R (R Z6870 u4 4) u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u22 22),(R Z4758 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2006,(R (R Z6007 u4 4) u68 68),Z2006,Z2006⟩,⟨Z2645,(R Z6947 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3713,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5058,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2134,Z6499,Z2134,Z2134⟩,⟨Z2870,(R Z7156 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z3995 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 Z1427 96),(R (R Z5428 u26 26) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2295,(R (R Z6745 u4 4) u68 68),Z2295,Z2295⟩,⟨(R u127 Z3049 127),(R Z7527 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z704,(R (R Z4371 u26 26) u90 90),Z704,Z704⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5611 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6819 u4 4) u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3229 u118 118) u128 128),(R Z7768 u118 118),(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z953,(R (R Z4821 u26 26) u90 90),Z953,Z953⟩,⟨(R u38 Z2033 38),(R Z6048 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2682,Z6998,Z2682,Z2682⟩⟩,⟨⟨Z369,Z3763,Z369,Z369⟩,⟨(R Z1181 u95 95),(R (R Z5114 u26 26) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2163 108),Z6591,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2912,Z7245,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z4076,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1473,(R (R Z5518 u26 26) u90 90),Z1473,Z1473⟩,⟨Z2343,(R (R (R Z6762 u4 4) u68 68) u118 118),Z2343,Z2343⟩,⟨(R Z3097 u44 44),(R Z7556 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),(R Z5777 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2524 49),(R (R (R Z6837 u4 4) u68 68) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z7819,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z981,Z4894,Z981,Z981⟩,⟨Z2049,(R Z6163 u118 118),Z2049,Z2049⟩,⟨(R u49 Z2713 49),Z7033,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3831,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1282 u90 90),(R (R Z5228 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2181,(R Z6695 u118 118),Z2181,Z2181⟩,⟨(R u113 Z2958 113),Z7279,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z607 108),Z4160,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u86 Z1534 86),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2360,(R (R (R Z6779 u4 4) u68 68) u88 88),Z2360,Z2360⟩,⟨(R u63 Z3140 63),Z7682,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4576 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z5847,Z1911,Z1911⟩,⟨(R u113 Z2540 113),(R (R Z6855 u4 4) u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3342⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1038,(R (R Z4971 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2104,Z6272,Z2104,Z2104⟩,⟨(R u63 Z2823 63),(R Z7094 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,⟨Z1376,Z5288,Z1376,Z1376⟩,⟨(R u108 Z2269 108),(R (R Z6728 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3005,Z7467,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z660 79),Z4240,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5571 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2387,(R (R (R Z6799 u4 4) u68 68) u88 88),Z2387,Z2387⟩,⟨Z3196,Z7741,Z3196,Z3196⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4680,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 Z1934 38),(R (R Z5960 u4 4) u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2576 113),(R (R Z6878 u4 4) u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z903 86),(R Z4774 u100 100),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2015,(R (R Z6016 u4 4) u68 68),Z2015,Z2015⟩,⟨Z2658,(R Z6955 u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z328 79),Z3721,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1135,Z5072,Z1135,Z1135⟩,⟨Z2142,Z6539,Z2142,Z2142⟩,⟨Z2878,(R Z7168 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z513 15),Z4018,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1437 96),(R Z5469 u100 100),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2318,(R (R Z6749 u4 4) u68 68),Z2318,Z2318⟩,⟨(R u127 Z3057 127),(R Z7539 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,(R (R (R Z4384 u26 26) u90 90) u100 100),Z708,Z708⟩,⟨Z1770,Z5650,Z1770,Z1770⟩,⟨(R Z2476 u44 44),(R (R Z6823 u4 4) u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3235 63),Z7799,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,(R (R Z4825 u26 26) u90 90),Z964,Z964⟩,⟨Z2037,Z6087,Z2037,Z2037⟩,⟨Z2691,Z7010,Z2691,Z2691⟩⟩,⟨⟨(R Z378 u4 4),Z3773,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1201,Z5173,Z1201,Z1201⟩,⟨Z2167,Z6616,Z2167,Z2167⟩,⟨(R u49 Z2921 49),(R Z7255 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1481,(R (R Z5524 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2348,(R (R Z6766 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3106,(R (R Z7564 u88 88) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z732 15),Z4452,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1824,(R Z5781 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2528 113),(R (R Z6841 u4 4) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z7828 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z194,Z3633,Z194,Z194⟩,⟨(R Z996 u4 4),(R (R Z4907 u26 26) u90 90),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z2065,Z6196,Z2065,Z2065⟩,⟨(R u113 Z2743 113),Z7043,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5232 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2203,(R (R Z6714 u4 4) u68 68),Z2203,Z2203⟩,⟨Z2976,(R Z7290 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z621 15),Z4188,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5559 u26 26) u90 90),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2364,(R (R Z6784 u4 4) u68 68),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z7695 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨(R Z1920 u102 102),Z5855,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2544 49),(R (R Z6860 u4 4) u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3394⟩⟩,⟨⟨⟨Z249,Z3686,Z249,Z249⟩,⟨(R u86 Z1052 86),(R (R Z4975 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2109,Z6292,Z2109,Z2109⟩,⟨(R u127 Z2837 127),Z7131,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3877,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1388 u95 95),Z5303,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2275 108),(R (R Z6732 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3014 u90 90),(R Z7495 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z682,(R (R Z4314 u26 26) u90 90),Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5576 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2396 u102 102),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3200,Z7747,Z3200,Z3200⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4696,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1938 38),(R (R Z5968 u4 4) u68 68),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2598 49),(R (R Z6882 u4 4) u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z4799 u26 26) u90 90),Z922,Z922⟩,⟨Z2024,(R (R (R Z6024 u4 4) u68 68) u118 118),Z2024,Z2024⟩,⟨Z2665,Z6974,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z340 79),Z3735,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1154,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1154,Z1154⟩,⟨Z2146,Z6555,Z2146,Z2146⟩,⟨Z2884,Z7193,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z530 15),Z4038,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1444 u90 90),Z5503,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2329,(R (R Z6753 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3068,(R (R Z7544 u88 88) u118 118),Z3068,Z3068⟩⟩,⟨⟨Z714,(R (R Z4400 u26 26) u90 90),Z714,Z714⟩,⟨Z1788,(R Z5763 u100 100),Z1788,Z1788⟩,⟨(R u108 Z2491 108),(R (R Z6828 u4 4) u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3241 63),(R Z7806 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3572,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z969,(R Z4862 u100 100),Z969,Z969⟩,⟨(R u38 Z2041 38),(R Z6096 u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2697 u100 100),Z7016,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3810,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5186,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u108 Z2173 108),Z6628,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2940 113),Z7268,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4120,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1496 u95 95),(R (R Z5528 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2352,(R (R Z6770 u4 4) u68 68),Z2352,Z2352⟩,⟨(R u108 Z3113 108),Z7629,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4492,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5827,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2532 113),(R (R (R Z6846 u4 4) u68 68) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z7832 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3642,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1011,(R Z4927 u100 100),Z1011,Z1011⟩,⟨(R (R Z2078 u100 100) u102 102),Z6223,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u38 Z2756 38),Z7058,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5248 u100 100),Z1356,Z1356⟩,⟨(R u108 Z2217 108),(R (R Z6719 u4 4) u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2989 u26 26),Z7358,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4199 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5563 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2368 38),(R (R Z6790 u4 4) u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3165 127),Z7714,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4640,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1926 38),Z5866,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2548 49),(R (R Z6865 u4 4) u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u86 Z276 86),Z3697,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1107 86),(R Z4981 u100 100),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2115,(R Z6372 u88 88),Z2115,Z2115⟩,⟨(R u127 Z2847 127),Z7136,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨(R Z1393 u95 95),Z5309,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 Z2284 108),(R (R Z6736 u4 4) u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3018,(R Z7504 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z691,Z4324,Z691,Z691⟩,⟨Z1712,(R (R Z5580 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2400 u102 102),(R (R Z6809 u4 4) u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3209,Z7755,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4720,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1942 38),(R (R Z5991 u4 4) u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2622 113),Z6894,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z4747,Z864,Z864⟩,⟨Z2001,(R (R Z6000 u4 4) u68 68),Z2001,Z2001⟩,⟨(R u113 Z2634 113),Z6914,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3706,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5031,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2130,(R Z6444 u118 118),Z2130,Z2130⟩,⟨Z2859,Z7152,Z2859,Z2859⟩⟩,⟨⟨(R Z506 u90 90),Z3976,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1414,(R (R Z5424 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z6741 u4 4) u68 68),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3035 63),(R Z7523 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z696,Z4368,Z696,Z696⟩,⟨Z1758,(R (R Z5585 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6816 u4 4) u68 68) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3225 u118 118) u128 128),Z7765,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z949,(R (R Z4818 u26 26) u90 90),Z949,Z949⟩,⟨Z2030,Z6035,Z2030,Z2030⟩,⟨Z2671,Z6993,Z2671,Z2671⟩⟩,⟨⟨Z349,Z3760,Z349,Z349⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5111 u26 26) u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2157 u44 44),Z6568,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),Z7238,(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4067 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1466,(R (R Z5515 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2340,(R (R Z6758 u4 4) u68 68),Z2340,Z2340⟩,⟨(R Z3094 u44 44),(R Z7551 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z719,(R (R Z4413 u26 26) u90 90),Z719,Z719⟩,⟨(R Z1812 u100 100),(R Z5772 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2511 49),(R (R Z6833 u4 4) u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z7815 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3589,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z975,Z4879,Z975,Z975⟩,⟨(R u38 Z2046 38),Z6155,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2705 49),(R Z7025 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3828,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1274,(R (R Z5223 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u108 Z2178 108),(R Z6668 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2953 113),Z7275,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4140,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u38 Z2357 38),(R (R Z6776 u4 4) u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3126 63),Z7663,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4568 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1879 38),Z5832,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2537 113),(R (R Z6852 u4 4) u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,Z7850,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3656,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4966 u26 26) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2083,Z6256,Z2083,Z2083⟩,⟨(R u63 Z2811 63),(R Z7089 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨Z1370,(R Z5274 u100 100),Z1370,Z1370⟩,⟨(R u108 Z2225 108),(R (R Z6724 u4 4) u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2997,Z7394,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z657 79),Z4228,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z5568 u26 26) u90 90),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2381,(R (R (R Z6796 u4 4) u68 68) u88 88),Z2381,Z2381⟩,⟨Z3188,Z7733,Z3188,Z3188⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4664,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z1931 38),(R (R Z5956 u4 4) u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2570 113),(R (R Z6871 u4 4) u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z888 u26 26),Z4762,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2007,(R (R Z6008 u4 4) u68 68),Z2007,Z2007⟩,⟨Z2647,(R Z6949 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3716,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,(R (R Z5059 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2135,Z6523,Z2135,Z2135⟩,⟨Z2871,Z7159,Z2871,Z2871⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z3996 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1428,(R (R Z5429 u26 26) u90 90),Z1428,Z1428⟩,⟨Z2300,(R (R (R Z6746 u4 4) u68 68) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3050 127),(R Z7528 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z705,(R (R Z4372 u26 26) u90 90),Z705,Z705⟩,⟨(R Z1762 u100 100),(R Z5614 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6820 u4 4) u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z7791,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,(R (R Z4822 u26 26) u90 90),Z960,Z960⟩,⟨(R u38 Z2034 38),Z6060,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2684,(R Z6999 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R Z374 u4 4),Z3764,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1188,(R Z5151 u100 100),Z1188,Z1188⟩,⟨(R u108 Z2164 108),(R Z6595 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2914 49),Z7249,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4084 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R (R Z5519 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2344,(R (R Z6763 u4 4) u68 68),Z2344,Z2344⟩,⟨Z3099,(R Z7561 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z727 15),(R Z4432 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R Z5778 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2525 113),(R (R Z6838 u4 4) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z7820,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z983,Z4895,Z983,Z983⟩,⟨Z2050,(R Z6164 u118 118),Z2050,Z2050⟩,⟨(R u49 Z2719 49),(R Z7034 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3832,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R (R Z5229 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2182,Z6700,Z2182,Z2182⟩,⟨Z2961,Z7287,Z2961,Z2961⟩⟩,⟨⟨(R u108 Z610 108),Z4168,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u86 Z1535 86),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2361,(R (R Z6781 u4 4) u68 68),Z2361,Z2361⟩,⟨(R u127 Z3151 127),(R Z7683 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4580 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z5849,Z1912,Z1912⟩,⟨Z2541,(R (R Z6856 u4 4) u68 68),Z2541,Z2541⟩,Z3345⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3682,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R (R Z4972 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,Z6280,Z2105,Z2105⟩,⟨(R u63 Z2824 63),Z7125,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3874,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1381,Z5289,Z1381,Z1381⟩,⟨(R u108 Z2271 108),(R (R (R Z6729 u4 4) u68 68) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3008,Z7470,Z3008,Z3008⟩⟩,⟨⟨Z669,Z4244,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5573 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2390,(R (R (R Z6800 u4 4) u68 68) u88 88),Z2390,Z2390⟩,⟨Z3197,Z7744,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z791 79),Z4684,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1935 38),(R (R Z5963 u4 4) u68 68),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2577 113),(R (R (R Z6879 u4 4) u68 68) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z909 86),Z4776,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z2016,(R (R Z6019 u4 4) u68 68),Z2016,Z2016⟩,⟨Z2662,(R (R Z6957 u88 88) u118 118),Z2662,Z2662⟩⟩,⟨⟨(R u79 Z331 79),Z3722,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1136,(R (R Z5088 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2143,Z6540,Z2143,Z2143⟩,⟨Z2880,Z7169,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z517 15),Z4028,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1438 96),(R Z5470 u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2319,(R (R (R Z6750 u4 4) u68 68) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3061 127),(R Z7540 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z711,(R (R Z4390 u26 26) u90 90),Z711,Z711⟩,⟨Z1774,Z5698,Z1774,Z1774⟩,⟨(R Z2477 u44 44),(R (R Z6825 u4 4) u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),(R Z7801 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z965,Z4832,Z965,Z965⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R Z2694 u100 100),Z7012,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z379 u4 4),Z3774,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5174,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2168,Z6619,Z2168,Z2168⟩,⟨(R u49 Z2926 49),Z7256,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z568,Z4104,Z568,Z568⟩,⟨Z1482,(R (R Z5525 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2349,(R (R Z6767 u4 4) u68 68),Z2349,Z2349⟩,⟨(R u108 Z3107 108),(R Z7565 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4468,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1830,(R Z5783 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2529 113),(R (R Z6842 u4 4) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7829,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3637,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z998,(R Z4911 u100 100),Z998,Z998⟩,⟨Z2066,Z6199,Z2066,Z2066⟩,⟨(R u113 Z2744 113),Z7046,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5233 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2204,(R (R Z6715 u4 4) u68 68),Z2204,Z2204⟩,⟨Z2977,(R Z7292 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z622 15),Z4196,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1542 96),(R (R Z5560 u26 26) u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u38 Z2365 38),(R (R Z6785 u4 4) u68 68),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3162 127),Z7708,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4634,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),Z5860,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2545 49),(R (R (R Z6861 u4 4) u68 68) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3688,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u86 Z1053 86),(R (R Z4976 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,Z6311,Z2110,Z2110⟩,⟨(R u127 Z2840 127),Z7133,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3878,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1389 u95 95),Z5304,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 Z2278 108),(R (R Z6733 u4 4) u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3015 u90 90),(R (R Z7499 u88 88) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z688,(R (R Z4315 u26 26) u90 90),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5577 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2397,(R (R (R Z6805 u4 4) u68 68) u88 88),Z2397,Z2397⟩,⟨Z3201,Z7750,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4700,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1939 38),(R (R Z5972 u4 4) u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2607 49),(R (R (R Z6883 u4 4) u68 68) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R Z4803 u100 100),Z936,Z936⟩,⟨Z2025,(R (R Z6025 u4 4) u68 68),Z2025,Z2025⟩,⟨Z2666,Z6975,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z341 79),Z3739,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1155,(R (R Z5107 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2153,Z6556,Z2153,Z2153⟩,⟨Z2885,Z7195,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z531 15),Z4052,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R (R Z5509 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2330,(R (R Z6754 u4 4) u68 68),Z2330,Z2330⟩,⟨Z3071,(R Z7545 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z715,(R (R Z4404 u26 26) u90 90),Z715,Z715⟩,⟨Z1789,(R Z5764 u100 100),Z1789,Z1789⟩,⟨(R u108 Z2493 108),(R (R Z6829 u4 4) u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3242 63),Z7807,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z970,(R Z4863 u100 100),Z970,Z970⟩,⟨(R u38 Z2042 38),Z6100,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2698 u100 100),Z7018,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z403 u88 88),Z3813,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1235,Z5189,Z1235,Z1235⟩,⟨(R u108 Z2174 108),(R Z6648 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2943 113),(R Z7270 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4124,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1497 u95 95),(R (R Z5529 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u38 Z2353 38),(R (R Z6771 u4 4) u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u108 Z3117 108),Z7644,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4496,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5828,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2533 113),(R (R Z6847 u4 4) u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z7837,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3644,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4952 u26 26) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6227 u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2764,Z7062,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z449 65),Z3859,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,(R Z5269 u100 100),Z1357,Z1357⟩,⟨(R u108 Z2218 108),(R (R Z6720 u4 4) u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2990 u26 26),Z7361,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4200 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1644 96),(R (R Z5564 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2375,(R (R (R Z6791 u4 4) u68 68) u118 118),Z2375,Z2375⟩,⟨(R u127 Z3166 127),Z7717,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4644,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1927 38),Z5867,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2549 49),(R (R Z6866 u4 4) u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u86 Z281 86),Z3699,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1108 86),Z4988,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2116,(R Z6388 u88 88),Z2116,Z2116⟩,⟨(R u127 Z2849 127),Z7146,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,⟨Z1394,(R (R Z5418 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u108 Z2287 108),(R (R Z6737 u4 4) u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3019 63),(R Z7508 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z692,(R Z4332 u100 100),Z692,Z692⟩,⟨(R u38 Z1723 38),(R (R Z5581 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2401,(R (R Z6810 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3210,(R Z7757 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4733,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1943 38),(R (R Z5992 u4 4) u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2623 113),Z6907,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33717 ok33717)
