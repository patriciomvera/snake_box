import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 111063023042616) (lf 57349)) (node (lf 8117414157133615939732) (lf 119857706909760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 138552827412566) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 909834889686761540) (lf 1925351) (lf 1925351))) (node (node (lf 40133315338247) (lf 3293509) (lf 118760812511306) (lf 40133315338247)) (node (lf 1035927981531652258) (lf 918820090991149084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 1008926169741606984) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 74774038741000) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 95662343831592) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 1004403881369075724) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 115458116829196) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376969) (lf 112161125400616) (lf 12416376969) (lf 12416376969)) (node (lf 136901614297269) (lf 12080119860) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555767885) (lf 122606687453222) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598973) (lf 107759387836452) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1138823) (lf 3359007) (lf 8117450201319434911804) (lf 1138823)) (node (lf 1826977) (lf 112163272949836) (lf 1826977) (lf 1826977)) (node (lf 1026932878448541828) (lf 819754092523339828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908965) (lf 14966898758) (lf 1908965) (lf 1908965))) (node (node (lf 5033517067) (lf 3440975) (lf 990910672525819992) (lf 5033517067)) (node (lf 32438747488267) (lf 119857237147676) (lf 32438747488267) (lf 32438747488267)) (node (lf 120960038027460) (lf 981897974504915022) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194319) (lf 7231970428395444469768) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 112155286831144) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 122604942622732) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 7748461254658811691028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972878684649324680) (lf 12214362166) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 102816351084699) (lf 123157516910646) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 1004406082942500914) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 97867675353126) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 8117540273311982485564) (lf 4630618117)) (node (lf 6510092321) (lf 131954482479188) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964805) (lf 100060390490166) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 14967046232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474236461066) (lf 3178841) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 25841409253391) (lf 981870486714122268) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 666607518017028104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 8560280116893024223240) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 878297594512916496) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 138546787188776) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 14966489108) (lf 15101272279) (lf 15101272279)) (node (lf 16712016089) (lf 9932996628) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698373275) (lf 14631329882) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311925) (lf 14630469696) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 1004406083345154104) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 8560280133385698639910) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 7969939303522319876164) (lf 2617368583)) (node (lf 10773348921001831055364) (lf 702640711539064848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829174300683) (lf 981897974504865856) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803301) (lf 1044956072647655516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 16107552912) (lf 9150666010240467468316) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 9127583752) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980582643) (lf 7231970430594467725324) (lf 16980582643) (lf 16980582643))) (node (node (lf 99516339626117) (lf 918841536836894748) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1008926169741606952) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 122608700391460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 972875381952888868) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 981883680853491747) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 117661435084876) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 105015709368376) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1157563659344281824) (lf 111062620389426) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 90119) (lf 3326221) (lf 120958627840056) (lf 90119)) (node (lf 270363) (lf 112163272884296) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 131956428636256) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 14966882372) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 972888577434910794) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 1116978477548240924) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1135030259721961544) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 7969741112153366380552) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1224988445433233416) (lf 3441009) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8929043885775664726162) (lf 918833285130780712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 891817738975625228) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 9396125708) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 117658683621416) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 117659824472116) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 1004410480452206634) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224522429) (lf 972888576092618788) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1204363) (lf 3522847) (lf 7748524327043827548220) (lf 1204363)) (node (lf 1826971) (lf 1008918479804039244) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 837768492375031860) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 13557555274) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3162451) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 138548935098396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990904631520952460) (lf 1135026961187029076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 7969840191345168711688) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (node (lf 12416622771) (lf 119852807749672) (lf 12416622771) (lf 12416622771)) (node (lf 53332287348809) (lf 860280997248581652) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543862660726840) (lf 7969840197942238478356) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1946378251) (lf 1335360) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 12482838586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890863261) (lf 1004413779524010034) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056439) (lf 828753598149492774) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 7453376426261984362564) (lf 9463472261)) (node (lf 1319057) (lf 1080981571400237142) (lf 1319057) (lf 1319057)) (node (lf 48933166964745) (lf 1116992771199664182) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243881) (lf 15570108511) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452199) (lf 1134992876326420508) (lf 11745452199) (lf 11745452199)) (node (lf 47834460741651) (lf 1004393985495842824) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255332403) (lf 7231790286609372577804) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931262867980292) (lf 927848735286345744) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 1008918473160097832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1004421474092253204) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 8560262109091584475156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 16107724912) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900736126696767540) (lf 16912449600) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1827031) (lf 909832140437930040) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7453331375972059414570) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 972885278900027460) (lf 9597689991)) (node (lf 30239724216359) (lf 9664200720) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233316286277107722) (lf 963882476215304264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136355080093924) (lf 76974940848136) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3154239495) (lf 3539297) (lf 3154239495) (lf 3154239495)) (node (lf 1466419) (lf 12482723880) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 972852292678778888) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582581) (lf 846753703007846412) (lf 16980582581) (lf 16980582581))) (node (node (lf 1237139) (lf 1008895937198424092) (lf 1237139) (lf 1237139)) (node (lf 35737953558569) (lf 98967723868206) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 1564708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 990893079265738788) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 981891933365026870) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 136353133035596) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 1004411581171810364) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 103366441533496) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3522833) (lf 8560262128882793775160) (lf 548875)) (node (lf 221207) (lf 119859854393416) (lf 221207) (lf 221207)) (node (lf 46734412128261) (lf 138554572243056) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 972885278027612228) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3375433) (lf 127557845188696) (lf 9731907719)) (node (lf 57728185999399) (lf 100066027552796) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468997) (lf 1008918473160163404) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 93467615510536) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 79724190736521) (lf 3539313) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286643) (lf 918834384642424872) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 14966423564) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 990868891083964428) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139157) (lf 131952334995496) (lf 14564139157) (lf 14564139157)) (node (lf 67623924949035) (lf 136351522422836) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 14966669354) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 15570108452) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3260709) (lf 111063291478076) (lf 1597587)) (node (lf 1564815) (lf 963883583041880142) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 98961684234292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 972888583004946506) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3391829) (lf 11476885643) (lf 11476885643)) (node (lf 129204361715851) (lf 819740898383806492) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339913230) (lf 9150666047623862812768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 112155286896680) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 1004406080929234964) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130777) (lf 7969876226739257507860) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537361555) (lf 13691543628) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 123157785346106) (lf 1548349) (lf 1548349)) (node (lf 1008927827197264028) (lf 1004418177570586674) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023663) (lf 8560136018197622521894) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 7969903274725300846660) (lf 13221601413)) (node (lf 319523) (lf 1080983768276009050) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 112155286896704) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1004421478253002834) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479126669) (lf 3178845) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 963856087936303132) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 1004403881100640264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056435) (lf 9395535884) (lf 2056435) (lf 2056435))) (node (node (lf 83418980840616371454885892) (lf 89620666974236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669463) (lf 117653516222504) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 122606686879780) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056315) (lf 972868784883023908) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 16913031292) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 14362001480) (lf 139100906021021) (lf 139100906021021)) (node (lf 12986944728738600517664) (lf 14966784056) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657969217) (lf 7969885246033140170794) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 118760544075846) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 136349106503696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 113813212455051) (lf 117653516222536) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 92484965266054652776169490) (lf 13825065000) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 46734814781461) (lf 105012488142856) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461781422260) (lf 8117450174931155845132) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 12282159251) (lf 1335336) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 11677532206) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057755) (lf 122610042732580) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 12616957988) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 107214866546746) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 14362001492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942187) (lf 14966816828) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 846777892263657528) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 7305793462074738245692) (lf 1138821)) (node (lf 1319067) (lf 136352529055816) (lf 1319067) (lf 1319067)) (node (lf 97926681115943859833552900) (lf 7527082325669036064814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 107764958199876) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3244363) (lf 15570141288) (lf 2885787659)) (node (lf 57727112224777) (lf 112160655638556) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849541) (lf 9150548943038434689100) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 7969822176946659196936) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3408249) (lf 9731940489) (lf 9731940489)) (node (lf 33538661834773) (lf 918836583665713192) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 1004421473555382284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 91269397528596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14564139145) (lf 12080930868) (lf 14564139145) (lf 14564139145)) (node (lf 103916399648923) (lf 12214403126) (lf 103916399648923) (lf 103916399648923)) (node (lf 105181121531399715726917660) (lf 990896932791222314) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974959) (lf 1044956066809085988) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 120958896275516) (lf 2483101701)) (node (lf 4362346525) (lf 119857706909780) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 1135006070465953844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 14093639762) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 918820090991411228) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 122607895044152) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723048) (lf 120955406614536) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571348) (lf 119852807815208) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12691900407449987498068) (lf 1004411578487455764) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775325369) (lf 7969885233938512265236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550627475) (lf 1335380) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 13690830912) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232406172) (lf 1044940128856637490) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1958079) (lf 120957419880486) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 118760409858116) (lf 1006706695)) (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123517960) (lf 131948912115776) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751456828358694338600) (lf 122609640243282) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918813498284261508) (lf 3342685) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 1134992876326518812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 882780300131205128) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 837759151358033948) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 136347495596072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 122607894986788) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332411) (lf 11408850980) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736280084) (lf 963877534318641198) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135011022429913244) (lf 16643981384) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345474265) (lf 1004421476508172344) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050849) (lf 101167015591986) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 8117540278809540624454) (lf 13356032135)) (node (lf 127005875364007) (lf 10469310492) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 136347495596104) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 9127100424) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 102816619602099) (lf 15033172008) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 860280996711710732) (lf 51132995510293) (lf 51132995510293)) (node (lf 138555109966004) (lf 111060070252556) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 14429905047) (lf 102265520603176) (lf 14429905047) (lf 14429905047)) (node (lf 94300641436780481776877608) (lf 136351119769646) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 51133398294557) (lf 1004413778718703654) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227422780) (lf 1044938474622779428) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121508719730837) (lf 112161125400640) (lf 121508719730837) (lf 121508719730837)) (node (lf 1597507) (lf 16912449620) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1044940129527726140) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 7969876246530466807864) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 909828287046959160) (lf 90117)) (node (lf 8117414157133615939724) (lf 123156241842240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 123159932829786) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1004413780731969604) (lf 1990887) (lf 1990887))) (node (node (lf 40134926016521) (lf 3342661) (lf 120959835799626) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 85767544438812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1117012562409111624) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 6789149491433807593480) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213598867) (lf 819754091852234792) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151174) (lf 1004406080392364044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896951) (lf 118756651761676) (lf 7986896951) (lf 7986896951))) (node (node (lf 14563860617) (lf 112163272884264) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 12080185396) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057749) (lf 860288695306485802) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 13288128548) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204359) (lf 3440927) (lf 8560172059089269456956) (lf 1204359)) (node (lf 1269911) (lf 963882483530252364) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 7527091336166825705524) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1004421477447696454) (lf 15638241477) (lf 15638241477))) (node (node (lf 80396297311661228071944203) (lf 3457359) (lf 1044956067077619804) (lf 80396297311661228071944203)) (node (lf 58827831894059) (lf 123155772080156) (lf 58827831894059) (lf 58827831894059)) (node (lf 990904631520952460) (lf 981902372551442516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 7305757404690416893960) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 113254932676648) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 105013292859412) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872528070710259417176) (lf 7969822183543728963604) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 972878685320429704) (lf 13087719478) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 138001260109979) (lf 136351656640566) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733389981) (lf 882810542271004722) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 6936804525309719674918) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 8560262131081817030716) (lf 2483200005)) (node (lf 1319069) (lf 136352529055828) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 1116992771199598646) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 14764728412) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474035109892) (lf 3211609) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 61026049810471) (lf 1008892084880998428) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1004384089891045384) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 990866692060708872) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004465171) (lf 878301992559493136) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 112155823800360) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 945860935041040404) (lf 16711885015) (lf 16711885015)) (node (lf 16712016057) (lf 8117513229723985657876) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043618171440365453450) (lf 15033720928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 15033172032) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 882810542673657912) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 1044926380263669798) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 8117513256112264724548) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 9664004112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385855918146) (lf 1080987063388209216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465828) (lf 120959097733212) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140973579) (lf 3473761) (lf 1140973579) (lf 1140973579)) (node (lf 16107552912) (lf 11677319208) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 14966390792) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712097973) (lf 7453331359479384997900) (lf 16712097973) (lf 16712097973))) (node (node (lf 810733704834072708) (lf 89620667334684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 1080987063388209192) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 122608834625572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 846777889042399268) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 918841538581725238) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 119860458373196) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 122607895412792) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 127555295051826) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3440913) (lf 127555697705016) (lf 155655)) (node (lf 270359) (lf 113262784528456) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 945863686705791044) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152082650513412) (lf 3260743) (lf 990902975944425546) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 1134992876326158364) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625469003) (lf 927853679062138956) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408036) (lf 8117315064743311228936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1224996691971784716) (lf 3457393) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061900174174208146) (lf 98961684070440) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 909832137485139980) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 8117540246923703418892) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942549) (lf 117660831105064) (lf 14563942549) (lf 14563942549)) (node (lf 33539064487979) (lf 119858847760436) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 909832139498405930) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980353213) (lf 14093533220) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1335435) (lf 3178789) (lf 7969885255928744820796) (lf 1335435)) (node (lf 1237135) (lf 1080976073842098252) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 98960878862388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 13556768842) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3195219) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 783712101364776988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960037978252) (lf 1135030259721961556) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040911023) (lf 8117414143935113560072) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3416479) (lf 5570453523) (lf 5570453523)) (node (lf 103915996995733) (lf 131948912050216) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 860285395295158292) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 8560136008302017871892) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 1597504) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 112162668904506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 12819251250) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 7453331373773036159014) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 108864805060676) (lf 10000343173)) (node (lf 1843361) (lf 1117010368419266646) (lf 1843361) (lf 1843361)) (node (lf 57729259986953) (lf 102259413745722) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 15571083368) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479093899) (lf 3473755) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452175) (lf 918820091528314908) (lf 11745452175) (lf 11745452175)) (node (lf 63228026200147) (lf 801715506838388744) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 81373255860236) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 107212048072720) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 1117004865827602472) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 990896931314827284) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956054201) (lf 972858890620960788) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537319477269) (lf 16644333688) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900734477227950108) (lf 13690830920) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827023) (lf 1004413779926663224) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 103365502009386) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 990899677409542212) (lf 10134560903)) (node (lf 25841275035655) (lf 9664266256) (lf 25841275035655) (lf 25841275035655)) (node (lf 99740291233317385788735498) (lf 981896874993221704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 7969624018563054534664) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5301985295) (lf 3162467) (lf 5301985295) (lf 5301985295)) (node (lf 32439284441139) (lf 524328) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 1004421473286946824) (lf 48933972369429) (lf 48933972369429)) (node (lf 16711983285) (lf 7453367388276404027404) (lf 16711983285) (lf 16711983285))) (node (node (lf 1237127) (lf 1008913529384468508) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 100067235512366) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 778276) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 1044936275599491108) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 1008906383028650038) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 138552156323916) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1004413780195098684) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 7969840217733447778360) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 972878681830260792) (lf 548883)) (node (lf 188431) (lf 123158389325896) (lf 188431) (lf 188431)) (node (lf 97926090784102505085681668) (lf 138555109113976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1004421477313478724) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 3424585) (lf 14496399448) (lf 9731907717)) (node (lf 57727112241161) (lf 102265050841116) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 1117004865827668044) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314358860) (lf 97865662087176) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731956877) (lf 3424627) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 1116992771199516712) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 945860934504169484) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 846758097832935444) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458889) (lf 136350381572136) (lf 12416458889) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 138550545711156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 945860936517435434) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 884772) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7748542341442337062972) (lf 7158066364012550996100)) (node (lf 1826959) (lf 981897981551394894) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 963869282075738164) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1004421477716131914) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3424597) (lf 13624369291) (lf 13624369291)) (node (lf 129205167022219) (lf 837755297430192156) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 105012756471820) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 108860778528776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 12685090997) (lf 113254932742184) (lf 12685090997) (lf 12685090997)) (node (lf 66526426865737) (lf 882810540257738772) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130745) (lf 8117450179329202356244) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361547) (lf 13691805772) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026805) (lf 136351925076026) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 1004421476105519154) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 107763280150566) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 8117477227315245695044) (lf 13221666949)) (node (lf 352291) (lf 1080983770423492698) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 5637734464) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 990907379560972370) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093893) (lf 3195229) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452239) (lf 981870486714220572) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 860290892048072712) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990867) (lf 91268860657676) (lf 1990867) (lf 1990867))) (node (node (lf 10182981059645553156100) (lf 107212853018652) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135801968418983) (lf 119852807913512) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 122606955348004) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 990883183660941348) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 878301994572759086) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971869) (lf 14630469704) (lf 139100905971869) (lf 139100905971869)) (node (lf 106390194929471084095537184) (lf 945857083193573432) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 111062083518506) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 120959567364166) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 138548129792016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221707) (lf 119852807913544) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255283307) (lf 747672307484622856) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892722831) (lf 3178857) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319406406334308386) (lf 688168) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133264076869) (lf 122604674187272) (lf 51133264076869) (lf 51133264076869)) (node (lf 138555110080692) (lf 882782500026875916) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 14429642899) (lf 1597480) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 112161863598126) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555816989) (lf 122610311200804) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 945859281344233508) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719763613) (lf 918841538850160698) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 14630469716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942147) (lf 1004418178241675324) (lf 942147) (lf 942147)) (node (lf 3383707) (lf 7453367412465659838520) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 7453367414664683094076) (lf 1204357)) (node (lf 1319063) (lf 927853686511222860) (lf 1319063) (lf 1319063)) (node (lf 125358017388738) (lf 810743596075876398) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315693637) (lf 122608700719172) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3293515) (lf 8117540285406610391122) (lf 5033271307)) (node (lf 57728185999369) (lf 113260167282716) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 8265123241897275113548) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 8117396129536604045320) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 102260219002920) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 990896930777956364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 97866467393556) (lf 2039929) (lf 2039929))) (node (node (lf 828750302433935496) (lf 12080144436) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 138001394393267) (lf 112162400469046) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977997) (lf 105014769844266) (lf 123709890977997) (lf 123709890977997)) (node (lf 909407) (lf 120953527566372) (lf 909407) (lf 909407)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 127555966140476) (lf 4630585349)) (node (lf 6509830173) (lf 119859854393428) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 7600977391653600460852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 14966997074) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 927827290380369948) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 107764958093380) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 127552476479496) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 123151745351720) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457864) (lf 909832138022010900) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 17249018089) (lf 111060607123476) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111123) (lf 1597524) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 13825065024) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 105015306715186) (lf 1826911) (lf 1826911)) (node (lf 1827007) (lf 127554489745446) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 120959433146436) (lf 1543577607)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 136347495497792) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 990910678095855704) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 918820095555379338) (lf 3318163) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174669969) (lf 8265123215508996046876) (lf 16174669969) (lf 16174669969)) (node (lf 120410953375891) (lf 1004410478170505224) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 7453313345080875483148) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 89620667170844) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 138546787287080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 105015977410596) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 972870983906312228) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 981891932828155950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 16912449608) (lf 138551150198940) (lf 138551150198940)) (node (lf 123709890961569) (lf 990896933730746424) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018097) (lf 103366038880306) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 972886378411655238) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 837755296490520604) (lf 127005338427527) (lf 127005338427527)) (node (lf 8043708269824413548682) (lf 981902372551442504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 972852292208590856) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 100617462112403) (lf 16107044904) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544200349672429731908) (lf 860285394758287372) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023543) (lf 7969903243938975268876) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 10939269160) (lf 10134659209) (lf 10134659209)) (node (lf 11511308765289750364200) (lf 138550143057966) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718605901) (lf 12819152934) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 103361341259812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730829) (lf 112163272884288) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 119861129461846) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 122608163848252) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 8560172056890246201400) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 115461069619256) (lf 155653)) (node (lf 8117414155484147122316) (lf 131952334995520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 136354072559706) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 13153894463) (lf 1892547) (lf 1892547))) (node (node (lf 9740061023700435124228) (lf 3162439) (lf 127556905664586) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 1008892084880736284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688581) (lf 1080987063388209224) (lf 51132458688581) (lf 51132458688581)) (node (lf 1126030764498567338) (lf 6936723444023752441864) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 18143082815497) (lf 3285391) (lf 18143082815497) (lf 18143082815497)) (node (lf 6863008549520194945170) (lf 837768490630152232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 882810539720867852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 120955675049996) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139159) (lf 113260637044776) (lf 14564139159) (lf 14564139159)) (node (lf 16711622837) (lf 112162266251316) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 1004403883382341674) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050845) (lf 972886377069330468) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1335431) (lf 3473695) (lf 882808888305942588) (lf 1335431)) (node (lf 1269903) (lf 981896882039767116) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 819754093865517108) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 1004423676470984774) (lf 1876165) (lf 1876165))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 10994520702000933650442) (lf 131951865233436) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713499443340) (lf 1008926169741606996) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943823) (lf 103363220307976) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 5637668904) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106603593) (lf 122605478903828) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070710259417144) (lf 8560117993903508357140) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 972878685320413320) (lf 12483584058) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 138001260044443) (lf 138550679928886) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766813) (lf 1004410480989077554) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 101166210285606) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 8560280145480326545468) (lf 4630683653)) (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 1135007169977516086) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 14967079004) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797112474236461060) (lf 3277145) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11142328850567594852366) (lf 1080949679992668188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 105012487553032) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 1044909887589253128) (lf 7986896947) (lf 7986896947))) (node (node (lf 46732801122323) (lf 107212047974416) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 963882476215304232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 1004418175557320724) (lf 16711950553) (lf 16711950553)) (node (lf 16711884985) (lf 945837292856688660) (lf 16711884985) (lf 16711884985))) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 16107044928) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 6936804527508742930474) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764917767) (lf 3178813) (lf 945863681135755332) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 79170474672144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 1117024657037197376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 5460866824533992112136) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 16107552912) (lf 12080021544) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 945860934235734024) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980533429) (lf 103363488743436) (lf 16980533429) (lf 16980533429))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 1117015860944044072) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 122609103093796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 12348489764) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 927848737836482614) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 123158993305676) (lf 516151) (lf 516151)) (node (lf 1153045214564909216) (lf 882810542942093372) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 11946262578) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 3457297) (lf 12348915768) (lf 286727)) (node (lf 270351) (lf 13086916680) (lf 270351) (lf 270351)) (node (lf 46734412161093) (lf 138553498501216) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1004418178778546244) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083120300038) (lf 3293511) (lf 127557442535506) (lf 9740205152083120300038)) (node (lf 57727112241189) (lf 95667980976156) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 963882476215369804) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 8560036922513145774088) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1224996691971784712) (lf 3482023) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 100059853537320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 12818939916) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 8560262104693537964044) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416360585) (lf 119857706909736) (lf 12416360585) (lf 12416360585)) (node (lf 67624059232299) (lf 123157382692916) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556749) (lf 12819185706) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606779068) (lf 14496235556) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597579) (lf 3195173) (lf 8117459208518689669180) (lf 1597579)) (node (lf 1564823) (lf 1117004870861127756) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 918833285130879028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 14966931530) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3277139) (lf 11476787339) (lf 11476787339)) (node (lf 102816082649227) (lf 6715425576528734748700) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 1117024657037197396) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 8560136001704948105224) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 12685058227) (lf 136347495432232) (lf 12685058227) (lf 12685058227)) (node (lf 66526426882121) (lf 860288693830090772) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070709319761976) (lf 107762072190996) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6107144219) (lf 1335368) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 12482936890) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053652125) (lf 11946156082) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056415) (lf 103365233573926) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3522863) (lf 111063828348996) (lf 13221568645)) (node (lf 15100813457) (lf 1008926174237950042) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745221) (lf 918836583665827898) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 884831) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720901) (lf 3490139) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 63228026216531) (lf 1004400582565707784) (lf 63228026216531) (lf 63228026216531)) (node (lf 13651140118578511626290) (lf 7969660049559096819724) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 10182981059645553156114) (lf 963877532305375248) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101717107859607) (lf 1135019264605519912) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1044940126843371540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 846767993437601828) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537050976269) (lf 16644595832) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 13825065032) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 12819300408) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 107763548586026) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 1044942872938086468) (lf 11208302727)) (node (lf 30239724199943) (lf 112159850332176) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 1008918473160097864) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880548) (lf 666607514057605128) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9731956875) (lf 3195235) (lf 9731956875) (lf 9731956875)) (node (lf 32439284424723) (lf 589864) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995625029) (lf 1044940126038065160) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980418741) (lf 107761535320076) (lf 16980418741) (lf 16980418741))) (node (node (lf 1499287) (lf 1080953531236483100) (lf 1499287) (lf 1499287)) (node (lf 66524279136297) (lf 102266258800686) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 1826852) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 101162317971492) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 1008913531129298998) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 123159127523406) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 12819333180) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 8117414170323392626744) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 8560280143281303289912) (lf 77978150488493595035746308)) (node (lf 778255) (lf 131954482479176) (lf 778255) (lf 778255)) (node (lf 97926681079912863791333380) (lf 6862999539014284247086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 990899682979577924) (lf 7315726437) (lf 7315726437))) (node (node (lf 79174032212100) (lf 3457353) (lf 127558113624156) (lf 79174032212100)) (node (lf 31338833158153) (lf 10469507100) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 1135019264605585484) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 6936804508817045258248) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 3252619) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 102258876825640) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 1004418175020449804) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 882786895388770324) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942537) (lf 138549404860456) (lf 14563942537) (lf 14563942537)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726983244) (lf 972882534281707562) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007735) (lf 972892974139195428) (lf 1007735) (lf 1007735)))) (node (node (node (lf 872488965) (lf 3326245) (lf 909830486070214716) (lf 872488965)) (node (lf 8191210140627507527822) (lf 1008919579315667022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 981883680853655604) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 1004423676739420234) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 837765199679471754) (lf 85766739329052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 105013293342740) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 111059801817096) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 12416622741) (lf 5637734440) (lf 12416622741) (lf 12416622741)) (node (lf 66526963769417) (lf 1004410478975811604) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456473) (lf 882786898073387028) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550643867) (lf 13825761358) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 138550948364346) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 990896933328093234) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023615) (lf 108862791794726) (lf 2023615) (lf 2023615)))) (node (node (node (lf 882786900221427845) (lf 3359031) (lf 909834884116725828) (lf 882786900221427845)) (node (lf 417827) (lf 1135026963804553306) (lf 417827) (lf 417827)) (node (lf 12101460469257547055112) (lf 119852807815232) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807751488355205487820840) (lf 1004423677276291154) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 702640716170477700) (lf 3244381) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 1008892084881096732) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438002440724053245970) (lf 1004406080123928584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990835) (lf 97865930522636) (lf 1990835) (lf 1990835))) (node (node (lf 10537312403) (lf 10940022812) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 123151745450024) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139091) (lf 122607492284452) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 91266713174052) (lf 8389615675) (lf 8389615675))) (node (node (lf 85835946946058649289785356) (lf 918841538044854318) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916332548252) (lf 15033172040) (lf 103916332548252) (lf 103916332548252)) (node (lf 12987084341976450695200) (lf 1004418177973239864) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 127554758180906) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 127556637229126) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 79169669562384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206375243915) (lf 123151745450056) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742795) (lf 828737101985251336) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 14362001448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076821) (lf 860268902083624972) (lf 51133264076821) (lf 51133264076821)) (node (lf 136355684057268) (lf 108861046964236) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 12282159239) (lf 100066497314856) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 11677630510) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294605) (lf 127556167467044) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926889492541) (lf 972880879511109668) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914386137229) (lf 1008913531397734458) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601568) (lf 15033172052) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 1004421476776607804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 107764488110136) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 107764756545596) (lf 1335429)) (node (lf 1319055) (lf 112155823800355) (lf 1319055) (lf 1319055)) (node (lf 1026932878448541828) (lf 9150422825756193669166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693605) (lf 13289119814) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3342667) (lf 972892975481421906) (lf 2885804043)) (node (lf 10920940896786378440712) (lf 10469670940) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121509793849485) (lf 9298140910026889052236) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194347) (lf 8560117987306438590472) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715081) (lf 3449251) (lf 10805715081) (lf 10805715081)) (node (lf 33538930286629) (lf 1135009369000722472) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 1044940126306500620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295513) (lf 7231952420594004721684) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 972865490509791368) (lf 13087703092) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916399583387) (lf 12214501430) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 860288695843356722) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 127550597431332) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 12617351228) (lf 1409392645)) (node (lf 4362346513) (lf 123156241842260) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 7896125296833490157620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 14497079384) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 3473751) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 85767544700956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 1004379691844468744) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952553) (lf 9127690248) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161436819) (lf 117660831105059) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 131948912115752) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449987498056) (lf 12819005460) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018073) (lf 120956211920916) (lf 17249018073) (lf 17249018073))) (node (node (lf 12550627467) (lf 14362632278) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 688192) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 122607492759602) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 11140956198) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 127556503011396) (lf 2617319431)) (node (lf 10773132748219717271556) (lf 1135039058432458864) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 50033081294923) (lf 138546787188800) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205353373736) (lf 118760074477656) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918820095354028164) (lf 3375457) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1425552) (lf 9298140883638609985564) (lf 1425552) (lf 1425552)) (node (lf 1089990970954113218) (lf 909832137216704520) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 101164465455116) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147990677) (lf 107212853280796) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 1008923970718318632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 122608163455012) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 846774590507466788) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 1008913530592428078) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150149788) (lf 113263388508236) (lf 138551150149788) (lf 138551150149788)) (node (lf 1153045214564942040) (lf 1004423675531460664) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249018081) (lf 107764085456946) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3227973) (lf 990900776921169990) (lf 1122313)) (node (lf 127005875298439) (lf 85766202261532) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634004080183119200394) (lf 1008923970718318664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 990866690986508296) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892968591) (lf 3244397) (lf 13892968591) (lf 13892968591)) (node (lf 133602945179827) (lf 16643981352) (lf 133602945179827) (lf 133602945179827)) (node (lf 12544200349672429731860) (lf 1004400582834143244) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147495) (lf 8117477196528920117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 10939334696) (lf 12416376981) (lf 12416376981)) (node (lf 11511308769138242388008) (lf 100067638165556) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 51133398229021) (lf 11140849702) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025498287898684) (lf 13153894436) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 6936696433977169445004) (lf 113260637044800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 891820491177246788) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 882806689282687032) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 118759604551736) (lf 286725)) (node (lf 8117414157133615890572) (lf 138549404860480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 138553095848026) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 13154115652) (lf 1892515) (lf 1892515))) (node (node (lf 9740205138888510980100) (lf 3211591) (lf 13556875338) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 1080949679992406044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 1117015860944044104) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 91268592222216) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035172900632860393480) (lf 3375473) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273753084066) (lf 98960878764072) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215052822) (lf 1004410478438940684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 127552744914956) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805747849) (lf 10939433000) (lf 10805747849) (lf 10805747849)) (node (lf 136351858475188) (lf 12080283700) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725987057741) (lf 882810541734133802) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050813) (lf 13556596772) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1597575) (lf 3490079) (lf 108864268189756) (lf 1597575)) (node (lf 1564827) (lf 1008918477656555596) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 837768491569725492) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 122608834936902) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380318601250) (lf 136349911810076) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120960038027404) (lf 1117012562409111636) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943791) (lf 7748479262460251439112) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 117653516058664) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 747678908379611156) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259286072) (lf 103364025614356) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 12482773050) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218701) (lf 1004411580500721714) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105535) (lf 7969822193439333613606) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3440943) (lf 1044938474891575356) (lf 4630814725)) (node (lf 15100813469) (lf 1008923977362178134) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 100061195862070) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243913) (lf 15570821224) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321394720907) (lf 3359067) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 1116978477548503068) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 122604673597448) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332435) (lf 666609713080860684) (lf 8255332435) (lf 8255332435))) (node (node (lf 46732801187861) (lf 918841536031588368) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 981896874993221672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354476007638) (lf 972882532805312532) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956185305) (lf 8117540251321749930004) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 16107462768) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658630518499585720348) (lf 16643981376) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1827035) (lf 1004411580903374904) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 101166478721066) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 8117540277710028996676) (lf 4765048839)) (node (lf 1368103) (lf 100065222246416) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 112155823800392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 630578717038575624) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 1966224) (lf 12214255656) (lf 1966224) (lf 1966224)) (node (lf 51133264076883) (lf 1004418174752014344) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980582629) (lf 7969840193544191967244) (lf 16980582629) (lf 16980582629))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 1135030259721961512) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 516132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 972878680487821348) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 107214598209590) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 131955086458956) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1004410481660166204) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 8560262125584258891826) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3490065) (lf 7969939296925250109496) (lf 155659)) (node (lf 778273) (lf 117660831105096) (lf 778273) (lf 778273)) (node (lf 55531042086981) (lf 136355548954736) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 972885284470063172) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152083120300036) (lf 3342663) (lf 14093746258) (lf 9740205152083120300036)) (node (lf 31338833174537) (lf 98966515908636) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710733) (lf 981896874993287244) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408012) (lf 747672312182259720) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1224996691971768328) (lf 3506545) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1482805) (lf 100060390408232) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 9396019212) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 972854492574449676) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563844233) (lf 123156241842216) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 131953475846196) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995575837) (lf 11409285162) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 14764703780) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3227941) (lf 8560181066288524214332) (lf 1335443)) (node (lf 1826967) (lf 113262784577614) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 918833285130944564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1004418179181199434) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 129205167055019) (lf 810733699665920028) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 9298167939321234718810) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 7305793433487435923464) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 12148170901) (lf 138546787123240) (lf 12148170901) (lf 12148170901)) (node (lf 53332287332425) (lf 1004403881905946644) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130793) (lf 7748515297854340235284) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107389979) (lf 1597512) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 119859250413626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520908) (lf 14966734898) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056383) (lf 7969840207837843128358) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 7748542345840383574084) (lf 10000375941)) (node (lf 303139) (lf 1008926176385433690) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 1116994970222919738) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 1826924) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112709673787525) (lf 3539291) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745419407) (lf 8265060165114212745244) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 860288693024784392) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023667) (lf 882782497342259212) (lf 2023667) (lf 2023667))) (node (node (lf 10182981059645083369476) (lf 981891930814890000) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 113255335444520) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 105013293449236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302006923448) (lf 11140382756) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237020685) (lf 16912769148) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 688200) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450695256) (lf 12348809272) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657969249) (lf 7969876238833885413418) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 115462009143366) (lf 13355786375)) (node (lf 56628540203047) (lf 123154966773776) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 1117004865827602504) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 6936642379230459625480) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 63225878470707) (lf 13690830888) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 1044909887320743944) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110080740) (lf 7969876222341210996748) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1761431) (lf 1134996726765027356) (lf 1761431) (lf 1761431)) (node (lf 35737953542185) (lf 11677466670) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555817037) (lf 122609640030244) (lf 53332555817037) (lf 53332555817037)) (node (lf 9298289549712696230074) (lf 882808885621522468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638221) (lf 102265520652346) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 138552290541646) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942183) (lf 12617244732) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 8560136028093227171896) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 1044936275868319800) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 136350381572168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115941660810297348) (lf 810743594733699118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1004423676336767044) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3162443) (lf 14764834908) (lf 1138699)) (node (lf 57728185999397) (lf 10469572636) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625468941) (lf 8265105227498765598796) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 101164197019656) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417976457) (lf 3375481) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661834789) (lf 102259413696552) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 972882532268441612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 9932406804) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139169) (lf 11678277678) (lf 14564139169) (lf 14564139169)) (node (lf 103916399648939) (lf 12214337590) (lf 103916399648939) (lf 103916399648939)) (node (lf 105180088500219139439820828) (lf 1004421475568648234) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007727) (lf 1044953867785797668) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 118759872987196) (lf 1409359877)) (node (lf 2214830097) (lf 117660831105108) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 1008905279020531764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 14094426194) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 981870486714056732) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717199) (lf 14965792804) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723052) (lf 118756383326216) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 12685058197) (lf 117653516124200) (lf 12685058197) (lf 12685058197)) (node (lf 12691792317210438565960) (lf 891817739512496148) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775456441) (lf 108861583835156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 13826023502) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 589888) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763637916) (lf 1004423675128807474) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958111) (lf 118758396592166) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1105927) (lf 3424567) (lf 115461874925636) (lf 1105927)) (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534344) (lf 123151745351744) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807456308923179341512744) (lf 115461539594322) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7526974222789667537028) (lf 3277149) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 1116978477548601372) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020455122562727954) (lf 882810539452432392) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 6936804511016068513804) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925139) (lf 878301993364799516) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 131948912214056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 105015708942372) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 909820588183601188) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127537679366701088780) (lf 107214061338670) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138551150198964) (lf 16107044936) (lf 138551150198964) (lf 138551150198964)) (node (lf 12987084341976450662432) (lf 972882535221231672) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050865) (lf 6936804531906789441586) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13288439878) (lf 13355901063)) (node (lf 100617059360903) (lf 1008885487811231760) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 131948912214088) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 846751500763168776) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706443) (lf 3309929) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 14630469672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 122604942032908) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554707312820) (lf 7969885229540465754124) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 14429642887) (lf 107214597963816) (lf 14429642887) (lf 14429642887)) (node (lf 11511056563710617616424) (lf 123156980039726) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 68725718605909) (lf 14966161444) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 990895278289027108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572181645) (lf 1135009371618508858) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 16643981396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 1004423675799896124) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 7748515317645549535288) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 7969876248729490063420) (lf 1597573)) (node (lf 1564833) (lf 112161125466188) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 6863008549512073887796) (lf 125357547602052) (lf 125357547602052)) (node (lf 6778560549) (lf 13288333382) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885902347) (lf 3408207) (lf 8560280160873489334360) (lf 2885902347)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 828737105475076104) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 3506553) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538930286613) (lf 4832362536) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 105012756578316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 101165002326036) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972878685320429716) (lf 12215148598) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 138001394393259) (lf 117659958689846) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 1004403883919212594) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 6936741474914936373286) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 8560235109484052758588) (lf 2483134469)) (node (lf 6509830161) (lf 123158389325908) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 8043744285419708792884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 14496292952) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 963856087936204828) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 860268901815189512) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 8560262102494514708488) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 136347495497768) (lf 65424767508531) (lf 65424767508531)) (node (lf 136904298930391) (lf 9932890132) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018041) (lf 127553281785876) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111115) (lf 14631067738) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977629) (lf 14362001472) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 860290895269298232) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 8560262118987189125158) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 13154222148) (lf 4764803079)) (node (lf 10773348927599102173218) (lf 85771570872336) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 58829979639883) (lf 1117004865827602496) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 122610042896472) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918820095555379332) (lf 3408225) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1966254) (lf 9298167905236374257692) (lf 1966254) (lf 1966254)) (node (lf 981902380672499858) (lf 1004413776705437704) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 828739304498331660) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 918823944650850332) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 1117010363385823272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 107764957872164) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 11945787428) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 98966985769012) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 13690896460) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 1044940129259290680) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952545) (lf 7969876243231931924530) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 22541129293831) (lf 3260741) (lf 115462277578826) (lf 22541129293831)) (node (lf 819750800901554310) (lf 85766739132444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 1117010363385823304) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 1044909887320260616) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 16912449576) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 860288693293219852) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 909804097791148044) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 13086818344) (lf 14563860629) (lf 14563860629)) (node (lf 12416639157) (lf 102266661453876) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605853) (lf 14966636582) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 1044942872669356068) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117288054694580748428) (lf 10939433024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 136353804124246) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1004411581708681284) (lf 1876131) (lf 1876131)) (node (lf 3457291) (lf 108863999754296) (lf 3457291) (lf 3457291)))))))
set_option maxRecDepth 524288 in
private def p31869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470612091c0a3bb06bc3ad84c50a99476e124819aa3b31d8c1d445d78b7a175a8ebc5310a4e2d7220fc04d083d47562e485c50a8d474e31a8668a3a31a7c34e8612a39f0fac0b68356a39b08ec2c285bd0f9645b439191cb91c2246e48e891aa39316f411d85850ba52c9e5928b27098a2ca28e3c2d10d760b7a8e2c3fb008a053c8b9841689c31b7c2704bb397662a9a270c13d09c1470e3eb911f2352184a8e0c5bd0fa6174c89683f4a37f101c341861297672f1c1da8bb2a37b013c86a442180a210821d5c3e9075546ee10c8223033521064348840a3730884117819aa36f469c8dac243044608028d9c13309c546c68d491aca35f1e8c3c651ad80da0a128d5c5c70b9213728d4c63d0c721ef217ac25505e9469e121819aa34b2ffc2628c04a347102409984e0a3431d8c1d5511f8fae447a8cfc40909c14676314805f0cb2466e04588f70ff7236c3fd50ad8f6a1ecc85651998492068a8cbc16d06b9465620286330875430e12b86350501210e8618842a3270394163518f848a0f442d6918e875b0fa41d6519187d21d8c1d6518f836a080a8c6c683016a0aea788c7c10ef13bf630b86589de71aac35386128a7713fc29d441387f6104a778c25301320aaa2f2c7df0bc93bae7758ef31de2121c7884ef39dd63bf42428ef29dff114430b84169dfb122c775ceff1dfa1244775518ba17e20028c4c7a90f3e1d3a8c3c16f0a3546161f486d10daa0eba835c48d091241aa8c1c04122f9460610c8223033945fe12980a1055545f630d84189077125430d867707f6094c04c8041055620ec20c488191b622028bdc2190446068a8bcd0e1029d205646d8814a2ef1af435d87bca2eb1e2c37951739106205e4348816a2e31804301876e8fe718fc3f9516f828e076213dc7af0f5609ec16c516d8a62174a25ec5c501e612f28b5c7c707e545a62de87cf0ba9459e30e867704a6026487f82a9217e20aa8b2d1450faa1ef28b1c4050b96172421f47498e6e1d243de516181420aa2427c923109d457e12481a581e6047a0d0c1a104360692272c13d09c90d161f28344a2bb00ec20a808722b71fdc43d512987c244a28acc03b0829455e1a487f2a2ab416424a8f02a2a702ac23d4ca1836e06cc23d44db89b632828a8c5c9216a00cc0d88234a29f21ac8a6c9311085452e10f8231023d075e2de85d503ae452646f8819925620628a3c16f034545163af875d0c25450e2b98be281bf19ec35740db81b6006406f428384ae0a0a8a0c0ab08f91fce12b87f2a26f44fc82f9137209944fe89f8489090e3c2289fd087092a3be289ec6210e86199289dc7610b4a1e3289cc1ad0a9d44de24784871dd9432e2e580fd219544d6055847ea26744cc82f84931e1144ce24884971dd944c67829097092a416a897c5bd048244a42ea912d90e6239647388e4a2570f941b4912984820fda893c249023e06740559125809e04b401951238eb606bc1c9512187d21dac88fc69d0f7944762e383e90eda1ef288dc6df027a0c22103c6cf0c261c2437a4205840a086410351018bea440434851198c32098a88bc62d00ce10ba88ac249023d444e0449111905a1fde49287f6a21f04c4886c04f03ea058a885c05f011544263b187bca20f23f4417510585320982881c7e510f1440647d892311d543fe127803f04c943f633a868ca1f7012408c80d8a1f319dc34650f781aa07740f48234a1eb0e7411a50f3882a1a44878c87d11fb245447e50ed83de045c06a483ba1da20ea877c71702f20d6a44bc89721db248c43c50eb839e030a874c02100320252873c18702f608d2210c49f0841439638b81790a35438e0a890e19062204e4828812a1bf225c4918800a1bb1cbc39d87bc883b014420e50db8e56436642a8931122d435e3b08564a1ab02a406a50d38b8a17923a3c7350e8e1ef2867c407219d1a4e31a834d00ea0a12347c6930bd21a3a868c18902fa08d2867c683016a11f2866c5ed0cad04be05482c9057104b6097812d0469432e35684bca193172c35684c0a163096c19790b0a18f05b41bf819aa18b172c25e488d91b6223285dd0bb1075430e4988906a183248c44b4885880610823f2c7e5110942e620190b89eaf19dc33a8f56a17f248c41d4007800e000c33b82a8915b05bc11a47e98fd222b247ac62908591f9e3f388f4910f1f9c44350bd8806107a3f6c7ed107d42ee49188faa1731894210489b8262058a3f6c7ed113520de491883690a3214441ec915107942de471880d921a203285ac17302ee00ca0bac17502e200ca621c16b02d200ca589c761036e1592586c0e502191fce03c82848fe3171c23684bc87eb0f841fa46f98d321f3c2df80e5047e175446e88e30fe61fc4463880d1216153c085848f0d6d0c9e193813106111bce37c85fb0de50d9e1b3837106c60dbc589436786ce310c1b28b2c86cf0d9c1b98b0ca16742cc1d98baf176215b45d650b3977a2f042b68bc2a16304c436a8308a15f090c0b681a2a00706cc0db847e9fe742bc80184951fe542be24784891ff9406e24a901aa15b07840f68234a1570874112820284c3093c13050a9898a288a853c07100ea08d2736c04f02c5399e27484f31e8539967338e65006a00e47634e659cce39b401f8e649ccf00dc01e80431ccd42868538f0f09264282853c49509223c2a852c24107e5) (ReplayFast.packedGroup 6 0x1d4c2a7523985323af291bc61d246b481c919d1070d2148c612585e2a45f11c405b522d848e16a42f1522b83821db42b352298472489e3e883f4a44b167c2f15223901e21ca906c5ab241948863e983f4a29345240ed521f8fa60fd490ed12d0ba9486e406810ca4331884334521792161ae290ac0ab01b9484e34b84250961484612685e2a41f47742eb520d848e178a905c1fb0bc547968b68094a3c717548eec8e5121d473634d82c6a38718d48d651b18c4618cc3344911821a244435c481b901a206a8cec7e910fd465e3a9854ca32708ac0d151838496434a8bec0d103fd21064208826a2db01a40358234a2d7085c4774911902224428b0c6a1097d457635086bea2b3039c08651398f8a162c2e95133827a1b7c1855131802e008c0b15127880e449a897c25723850b5e1f682d6a1ef013c87b50f387f643ca37cc56f0df144ae37f91e2a23f0fac8cb511988964672876c2572361075e11d81d6a14b0fec8ae506b8a62473277fc7cb22d92c361f0912e927744cc89849398b8e479249bc5bf23b924d6247906a926712548c1493180763bfa497c75f223d24ae1f3919292530f848b5492587f645f2491c3fb22b1247633c9160922b16fc89c48f587fa23d2486c24f2231239e3e9912a91b70124876412f84b204ba178c25505e10976127825c87ef0f841fb42c587ce0b12153c253054d0aae12982aa8553094c154446b87fe11aa466c23d161917562de85d488530ff4214442f87fa10ba1a3c3e5068d09d6128827484e30944138427384a209ca163c3e7058d119e1ff846684c7093c131425f849e097a152c25305490996127826485ef095417b42f384aa0bca43bc3e121490fce1f083f287e30f841f843ef87c20fba20ac3fb082910661fd841889ab100426a442b87fa10aa216c3fd085910c61fe843089a3100426844d988021362269c40109a5153e2df854e895f170c257482190ee208243ac87710e9213643b884c902321dc408421791ce085a45ac8e711692076473881c914b239c452486991ce2332407c8e7101d00564348014906b21a441a480990d220223fec8690ff91fae46d87ea900f236c40348af91b622ba051c90d0145242e486890a914724344514895921a2252424c90d10911b3648e86cc9167247445948bb923a22ea449c91d112524164958928919324ac46448b1925622c2430c92b10c123ae49888ea8fdf24c43f748c79262231a45bc931116d217e498885e90ab24c442a48d7920a235a462c9051189219e482886690bb241442e48d5922a235244cc9151131200e48a8802918724944614829924620a23f1c9230fc522a649188a88f3b24dc3ce491392761e72478c9330f3923be49c879c91db24d43ce48eb925e1e72366c9130d9917d647685f4905323ac2fa482791e217d2412c8ef0be9085e41382169047209410b48219052085a3ffc823042d1fbe410821681471ffc05140158fde00523f5c7eb00291f8e3f18014a41312ac23f439387c60e4a1cac3e3072915462df85508a9b16fc2a645038b82140a282c5c10a09141e2e085068963170c258446587fe1192234c3ff08d1118e1ff846289af100426b45d38b7a174a2e7c5bd0b9d17462de85d09ccf13dc73351f784b247da8f6c24123d947661f491d8883f100c20f50d78b8e435a2f2c5c50bc946be3d591aea35b095c8d64421880610828c3c5c9230d46fe12c91bea3430fa48d0518f81a2463a8d9c4092365455e31f9156a2d308fc8b451298fa644a28bfc67922fd09ee07c827a9943101c6505153880e454a272c6df09c944d62039134a40f187487f512387c6448a8a0c4072281445e1fe9116883b100c20e52058c4642f2589c5a516250b661f682d88983172c26042b584b20ad215cc25905710ade12c82b68ac3171c2b0441b8806106a240c407090111ee203847a88f3101c23c432784b60c9a25dc5cb097512e62e584b8897f172c25f435987d60d621aec3eb06b90d7e1f5835e89bb102426e43af87d20eba1d4c3e907510e9e1f483a6850b095c142428184ae0a02143c257050d0aee12c82ba860b096c182430984b60c2226fc40909bd09fe12b827e887b101421e451f8b92147a28ec5c90a39146e2e4851a86af0fac1ab435b87d60d6a186c25b06190c1e12d83068617096c18542bd84b20af221fc405087d10ee202843a886f101421b4439880a10e223ec40708f911fe203847e89c7102427145178b92145a28cc5c90a3117862e285e08fe31a843f845698b8e15a22b2c5c70ac9158e2e385628acf171c2b35003880e400a2efc5c50bbd17762e285dc8bc717142f151f5880a47d28f7c38323dd46ae20491aaa31b09648c650e58b92439288dc25b223543be1f590ee8d27095c349520380a642e2900c045082d47fe0a89173a2e6105a8fec12923891bc631086650c061bc241cc91d107147ee42d88bf91ce22fa42bc91d10ad47e60da81fca3ef0b2c05682b885af1ef416b8234a3eb01e431f843e8ebb096c3b1875d061947ce07c80f50065105e1fd8416a3e318140138282a3df0fac386816d06b547b62de87d30ba547ae1da91e889c3102427051e98b0a47028f3c239076a06ac0ec51e5837e03b411a51e38f9617048ee84c5118e2324498892b11ba22e48b6820b0a0947863e585310b0a47248efc23b103f23a40ec8877103d)) (q (ReplayFast.packedGroup 6 0x4dde1e18b14a6af105c69ed19d09a933969ed8d3d1af64f84144810127ba011c9bb832104c620cc3fd93df27c64d5c278811919c94d5e9e38d7b008e0a241909356a78f04849e353e39af6011c144832104c620cc40a93771a2604a4278814ea7c337341f483eb0daa0ca418353dda7b63414699939502020ba49ee80431af64ecc1948dc30512098c41987fb27be046466b53df80ba02129eec30f27654f6e1f590b0a7b3040404242a384de0a8c41453b187d20fb49d853d7845a087c03e819a9b1b4dac6c6534984be441e883868c9af71ee43d38d7b26914f5667c93ab1a154f4e3148656a7a34d8c41f93cf900e4d929e6c6d3233d4f2e131926f08294f262228e1ca78f0fa41f586d506194f1604c809b1b0e4eac70053c38076105c8ad8088a7830a6c01d88830ffa022a9dfc7fb22154ef62a984dca773011c9dc8262a777017c9dd532380860a5499153bb85324c8a9dcc82d0fce3bf29dbd2a904c54ed618383050c06008c14353b387d20fac9b38da2a76302a415e53af813202fa9d6c03b0896017c9d153ab87d20fb434180b505794e6633b88289af74e646bd53a9802e22129d3c7e31056098a445c7e911154e9630c929112194e8e888808aa743444413050e1824e0c6c870539f915e20ca9cec7eb10654e6e31f8079050d4e661f583ed21854e5e021832121c14e561f682dca72718a421453918aa644d29c7c509271b01bc21e538b814219e423453898136030a9c3c1fb07d24e163c583daa70718942105381877a2e9a9a4c3ed26914dfe116821f03354df636986eea6f7010c0a753798c46106a9bbc3e907d64dd609e86df06194dce0268884883b188c20e537191fa1a2a9b7d361017d241e48386b8a6db2134489536b87d20fb49ae536983ea0f529b3c6d5060d4d9604c80c2a6c70e2c778c6771de14d86401882ea6bf07dc73651fba3f64c229aec0a9056943860a790e112194d6e225862900be10ba9acc04326af053c87082629dfb110c3148efca6ab14248d153538c6610f29a8c6cb025613529a7c0c30ee207141ec534d8a4206729a5c625083d4d2635f82dea68f188c9a2c05321794d0e311841ea6831b4c8d9533f87d60fb499ec06d04fd4cee1f1875511d54ce63e89257847a495a99bd26f04c11b6636e86d8a66b010c12e53338fbe4842998c6ff0a5a1c8a997c24d0bc94cb678681cd1e914a560759294a65705bc0ce5329815e029425252e1847e039c97085d6a64f03441228202a64b039c45e88b711462374258879126154c8e0459321a222098a209c05d0076022c8ad8412a63f07043b68564a4bf1f1492f531d81da03bc019531b836606c498cc093012200ca98bc24b25671f649595315a4460fda989c1ab0eaa0e4a988c56f08ba420a987c24d21a54c363e9930aa55708fc955530b847e175a984c70502ce0d1a983c835104d4c1630f8416a60705d401982fb06b54496054825922494c062bf8579195545268a485d296c719345b14ecd83a2074c76652ffa5fa301c2b98aa8a5fb15c42c58aa0a5f705e428f508b8dfe1c9a829ceeb126a414c24a908aa5f304ec09b8234a1134224787848920d142868509066a5ef06d41e681fca5eb0fa40da8234a5e706d41d652c385721a9496152f18d5a03f425f522f81ee48ba96ac16725a94bbe1fa92ed90c221b2950c3d1254148861209220a5a706d48d052558daa1bd28b7c1ad0af245ba336d2d3038249541d6466b8cd617dc33652eba16e042a974c04901a94b8e97181bb06094b9e02e8274a5c7446c9718306a5cb1a0415d52e38dba1592970c4af25bf228c47152dd82620c1296dc1790a394b660b7851ca4bf497c2e952d7836a080296ac70506894b4e23981bf0acd4b3e23692cea4ef49dc45052d1837608d2967c79f0f46159c11290c4a59b013c06a52cb9012220a964c7e710f549f6123927ca58f012c8b68032a58b013485c52c38d064312960c63b08794afe0b6819ea57b17e430486f4a4ab0ae415a868324a94aee3eb878ca5733aec73c828d1d0d4ade31086f4a56b15ac3ec9230a567169c2f152b19192237a957c2470b5249f20edc3f503b64ab640e8872a557039c08552a9a4de105a906c7d924194a9e0b7851ea2a303348a852a5836206cc01952a38da6468a44fc8c9113d2446328808312214a860da91908df306bc3ad86f8a53f1e843d4878ca53b1a4494dc80912054a6638787bca52f117494ac69b095d1b6636c87bca5271a6c16252918cb24a3e3f3882ca51b4824254528b90e623942eb52898082030a943c7610b3a1e32942c7e310560992922c3c3248949861de9260a5071ec416c52818b1649fe3e285d4a4fb1f7c2f1527b8c4a42f2456c5c911591dee1fa877b24f32414436525382b6494a93bc8bb0a0d49d62a09146a43f090490f520fa41e1ada939c051217149c63ec85a7242149be41a8882a4db42dc2eb526b8eb611742a7526981d612c2933c76d0ad14996294842524c71c140b38506a4c31d542c587c524bf237c92ec9050ef1496e0b6835aa4b3013c06b525787ea488c08543038ece06e418183aea4ab07042b3481b83b6206c085525382aa00ca928c21d04560672927c635249b01b4141524b8456067a924c6a30d7d491e31a8282a48b1f1c1fa5243836e159a920c63f087948fe0ff923d844a047a91dc1ad0afe) (ReplayFast.packedGroup 6 0x34146728da31a660c6c0ed84d70395076e69983e909ea0d0470a41cb8a4208b410f819e8143027c6b48ce51af608b410f80470c3e028467d8cf50636049c0e58cf903b633fc19e828904c620ac41b884f05ea17bc36086cb04ea344c02b80671a12067c1f483ed0a1210f48cf860100520af20edc1db09f213dc68d83df1a2d11ae19986f283b7339467d81cb19f2049c18d861f008e0fec6bd83e907d60fb41998c251852306c177826904c620ac41a826e8397049c18d81db039611ac1998cfe88d735ec19e8772839735ec1f483eb07da309461481cb1835076e093831b0c3e011c27884f909ee344c68d8d170da6076c67f83df86660a863a2917483b735ec19e828904c620ac41b884f21820bd417885f10bde09c413a82a100ae019c68485090872137425685490aa611ac68540a187d202840ed8d2b09f20d046da41db8142187c0238d7b090a0f7c0ed84f909da13cc6a68d431a8e188436987410dea1bbc18783330ee234b46a782890cee1244919826283b7028424283df076235ec1f483eb104e13c427b93871cc2394c72d86210da61d0437a86ef06660f4c6ed833d172a2e5c5488ba3071e08e43e681da904f4e1c6a543df95562ac46a581fb104e34b419983de904f0c4c4134ab19af618ac146861f008e08c41f583ed09da13cc6a18d470da62ac4696833d0626098c415883704ea4f5c02b8067197e34dc08c850908720b8c5cc84dd0fe210345cd4ab18c3e011c19987450de606643b88d4f197e19dc248845121e52aae6bd828d0c3e011c18d812709f2098c4198815104e07140a448279af60a3430f804704c620bc47e83b107d20fac1ea83db0ee20ccc3c58ddb1cc60cf433b868b172a2e5c54886b5071e208e11c81da890b4dac1f48d2909f236641a0c1fb270902860508d8c83970a8441140a18c3e011c0e580a11a56209c18783df1a96121420c8883106a0d02413cd7b0ee60cf469684d786662e1a050c0a11af60fb426b8dbb0636049c3b9833d1046306c1998de09047187c02383fb04a209a413693a68ee70fac5ce44d78c3e011c2438419110620d4132830f06360f7c26b41cb9c52072c6a78dbb0c3e011c18d82650aa3049c8bc41cb8c3e011c0e58d2b068220ac41988a91102106424184911a9607ec3c585b70a92154c6a182a382560a8a1a0c61f008e35ec1f5826504c20c3c189828d1a5a0e1c3a18d4c8397187c02383fb06820f7c26b831b04ca072c41544d78c3e011c6bd83eb1b6a124420c8883106a09941308321051a36741c387431b710f7e1f481fb0f160f621a0c61f008e0c3c1998265105620cc45488810832120c24883411af60fac6da8ddb067a2e721a0c1fb0f1616dc2a485531c6e04a46d582a38d96135a04fc09f1bd9072e6bd825107d20fac1f68c251852306c17782a2813f35a4672821f044e072c6828cfb19ea07f4023861f062e09944158833106220bc41a8815110223f41a0833907be347c427812705ee1b042f882f1217e0fec6598d7b04a20fa41f6809f19f24f54243834308321054346877109ee345c3a286ef0bf2188415e8d1d012e19343f1826d18390f7e09383fb07d60fb41c58cf927aa154468f8343076e2aac1ef8ab08aa30e2c9ea83bd0686347a1efc2ef04dd0d0e24386750d2109be6bd825107d20fb41374341824e0fec41182a506860e2c1a08cf8868735ec1f493ea868335ec12883e907da0bbc1da8c1704df09bc13688270fc619bc04b82bc854b049c0a441cb9ad2339415281cb19ca368c18b8d7b07d20fac1f6936b160a361a0e5cd330086368c18b8cbb1c321874132882b106620c441790bf109e205447e81cb013f219c0938d7b071619dc04f82f1054e09a46cd41cba6d6361a04fc1271af60f7c1c58677054e0aac17b83c907960bc434582c30582027c36286c90fa2072c1a0916a854b307c6d580470c3e0c3c132882f11fa20c4433882b109e42fc41a8d8b27da0e2c1a182a7054a17c41e3c00f05ed0d0e1c583fb1a9e19dc1a182ab001e0bc21a1cd7b04de0d0c1a082c105860e2c65a825107be19dc1558827013e1b241e3868b07920f2c3e8823922d50f1e6bd8269071637241e387c71af609bc1a182c3071645fc69d8cb504a20fa41ef86770eee1dcc15588271a9623bc04f86cb10d2350c2a88553175d37261f493769b17011c30f830f04ca20ac42790bf024e36341c582f105ee17c46c582a69b370c3c1f493770291362e6bd826907d22ba260fc3e9183e362c695831718520e2c9f64d8b86462e1a60fcc1f1b55360e3a28386983f35ec1f58317183e4fb427884f909ee360c19e8b7c9b07187c02383e91b06362c33a848704ca20bc47e869116fe364e1db8b809b17378472b8e5d1b361b4c3a293ef2761360e6c193ab276238c46e485f90c121d1437a4d839b26360c6cc8d951b161b4c9c8874527df17e437a53eda6d634a260fc3171af60fa41f583ed1609305643a8920960b0e2c60a8b05183d4fae1f68c15160b09a45825391893a4e429f4c7cd07ed2db65b6826915d14f9e1e18bb4a7cb220c40b814a984312444924aad8bf21824377482387d20fac60f8c21076a2ab2051c0a3104533966728d68a7c720dc1394ce599ca187c9cac61d1c3133966729394a7c3006c9efc02901b14f7630185fb0cd14f6e00d802901ad4f1e20c90f10d19))) (q (q (ReplayFast.packedGroup 6 0x514704446188c234ec6b74461828a13c46b041458c4a107c9fc93ff0842338c0a08e651c52102c6b6805f089615ac1fe93b1049e186414c910b22321fd43fe87f70e361f9447c882d085a10bc32b93d70a4e1bfc3e4830f06460c840a287270fc6247c45a84fb098e20a423091751bd54ffe69d8e4509de38ea446c88d10654ff61178221033935462e485cb1aa14fee0fa889aa7f3172c2e48d7f23ea38829fbc349070d4fd614c861906424e5c0059322a7e705049a6c221045e4d329f8c26527df20cc40a8148a7db07d4966414f825213ac0a753eb80924f7e08c8094a7af0a6413153d5832235029e8c18d1a814f1e43e88fd0d114f060fb85b0a76f05048dc53b18c52189c71085c90b9610da9d3c03927454e6641b87f499930a3414c8cc8a72b011c9db538781520ae29c2c1f522c54dde1878d3703223754189831d1b62443c6f95345a68a0c4c18e8da0a68b370418b8d9ea5fb0d2418352fb8b8e172c0558480a593014485e4c7b8b8e172c24d9152957f109c2e285c90b8e31fc55f8c7b18fa1f2c0d681d69caf111c2218e129c6b094c30a93989b230c241d74427884e35b2480c57f1003162c65244279c9e35046c884271002392c3db87a50d7e240424b84951c8a38a470449018cee00fc30c85c50b8e38d4419882f100e23f49b28691038a1dc42da89009c6b00fc30c8e349003364401f8e4b0c32120c40081c526ca201c4198e3584c2441414b8ce3031a3742400c4831b2219dc213803f1c9618649a28e3526ca20044048807217e240c4198ef10d22481c1c48771061e0f646f84e35884e38d46c849018cee026401f86191c8a395c47d8901217e201c15482e5275d395e33b85c50b8e1a442bf858b0b223292172c2bf02020b9271ad345090619dc04c803f1c9618646f892fd0932395c3b8869125922404130910511020a5c71a92faa5fb120c33b861926ee1a4497e8e44a6ef23ec48190bf106a3bc49038389061e0f5297ec5c50b8e15fc97e8c02a68b120c72987ad04520ec41d6803f1c964d149e88da91b5d4d1633b86190b8a171c0e993450d2237f4722534591f6240c85f88351de20ee49034d91884e394c6c852fb99b606346e24d799cb6358a213c4271a8235e46b652c98b8a171c419882f100e4b226bcce4b1c9e38b433a848f1af202e473084a49af34a4c30a85c50b8e16c42d781c50ee235e44818690a597114449152c991fa030c34881c51bf909ce315805d052609ca882c6192209389e30c82609b0317242e5805f00ba389c8fa8d80a52707e42e285c71c2949b622893c0a4ab1c04475516386620f7271ac4151c5f11442218e211cb6338a6bcc03f0c32202441a80c304c2458c04d8297051a35e26a8cd5123ea358a712c2410fa60fdc89691ec99172b1c2b98c86943b1c6c8ea44cf831e339a266c0e7047e49b408644c38532442a246c1310615109e05c8d4124aa38bc2468e17094612240208e4b0c2e34ec72a809b07fe17242e385cb098632346478c8b143a106426684cf08be21e43f1882900ae109c71244c3891234ec72a85c90b8e2f8c2628be0891b38bc69d87ad1c6a123471d84ed098512362468d3b0b8e38342a58be29c6b02e42514e2f9a7638bc71a8e0309da124c05c84a917bd495690180b9094d4906671829316a5458e30c90fe9c4b189c8b18e249b531b54098832f061535e66f583171af2372c6d4923d869242c290bd365259624928eec723123623b226ac6cb09a946ae2e99179a3961caa884c06f22c5438e73091b91cc71d148ea4e618c4a4d1272dc5c90b9634b2655c48908312b662e285c715b232a42b98caa9caf17142e385b29ca7171c2e58e37816a1a0c2404e318daa0c2a714c4991bb538563c585b29bfb1dc42d94de1804203526edc5c70b9611ec23c80190bf222126e4c5c90b8e13926ddc047266e10626dcc28b082536d6199878c9b571b5437b4d9d81d64a4a6cdc23b1b0617526ccc537118621ea6c6cd4f07ed362e3e791691b07477435c4d4fa42e21c26a6d2790ef1352e44187fd2215351e2748d371a29350e0e2814a9a6f17242e38d369a771b4c8d54d378266137a272c40909c934b603784389a572b64694c57115a5347e3b681c107591dee3e387530ef5347633a861b278d346e03c92409a2f16f42c18eff1a27472c3934d0b879e4682684c7db0e9d33fe3eb910899f74b2432b4cf9843248f2457c6090575214e457885299eb189420d4cd78f621afa261c4c30ad6335a676c7610ac1335e2b0854b091a323a65fc323039a438c1324cbb857218041414cb58d0611fa659c09b091e02fa614c197030a08d2612c3970615305e04d8675182d10b6314844b00be10b260fc3490509307631592e6983718a42258658982f123c2334bafa2f2481a582c16f0a312ac624a841495571c5c97d482782560c5c17b848504c91fc619792548ee735ec1f5828d05160e1c0c6874319d917c601480dc83b71b4c0e5c5532365028630f804704c9027e6b48ce5013e02846d18d051a66010c18d81270396383c0ed83410be220ac9ca82628be335ec11883ed106e213c17a85ef0d821b2c13a8e0b00ae01740338cd71bfa012408c850905c613748cf84390fe24f7a26bc2f5090b213c41543419af60a241458dc30332335a0edce0f19ca368c6bd833d1b860fac1998d828397) (ReplayFast.packedGroup 6 0x1b0e09086c313c113569fc800d0b7601940a28e570c2e011420b8879115235540938d3b09a916ee0a280650c2e00349fc8e570b7636cc09391c5164f0c6c6b845bb9afe16ec0368065028a00349fc8e570c2e011420b8879217e171c2e58dc90daa39446b88129049e47141878321064637646fa8349183e09fc18483070c020afc01483970902365c48e8e32943b1c6c9fb819e89ab0c6c6b784ff09a9278609481271b6122d6093831b2389052e0a9814b061e048409386c31b6235bc36a830906420d246ea46c796a214ac5aa46c38b92171c26f45bb828200349fe406580ca10be69d8e0c80cb01949fc800d1c2613fc0a28e570b9231c2032c00d1c264fe46a08d611a6e383427f86191c264fe472b85c50b92019466d8299007231f463885312231019670987a50b921ecc321818d0e9e3714390829716bd003600680651c1109560fa91bc80cb01946bf93f9085e112c22f8145006e35b49fa8dd10e8a09548708dae88bf39846a0442fa696338a150cd2b15a9021e6b6829919c5019600680651ada003414c82a119c5019614b829b1ac24d2c663400da7f2190c30b8443001a021c032842f08be0a5c6ae8cf7084e00f40e6814502520c7c8ff445f885e0194043800d0b764fe42218617028a011409484171106205c41a84d71aba33dc18f845e8b77190c267c4271a2110be032800d0b76133c36186c70b760194043800d27f2110c30b8145008a04a420b8883102e20d426b842e8d8f063c6a044cfa7f2185c321803b099e109c67b93ad04c1133e01d93f90886185c26746c3a7f2110c30b8643197a331c213803d09ae051495445bb80ca0a5c043800d27f2110c30b864319ee109c01e81450252105c4418817085f052c2e285c7038a38543634065810e00349fc84430c2e35fc21780650e8a06446a08145008a04a420b8883102e16ec19991750d8606648e2814b0d8e0a6418d8ccc8d8f33dc0e78d728d870ccc9fb45bb80ca06446a0804527f2110c30b8145082e220c40b808702521d14217800d1afe09542dd82990332335465f8cbc8b7704a40228cf71aba028c22f40659ab2190c0068d01084e00f49fc84430c2e051420b887d11fa220c41a880910f242fc0438129197210bc6bf83fd276216ec1278299197e33446e08de3240e125418d8d9f116a361471a8677013220ec9d793650d861b1c34682a90fc606ac0e486b50d660394032916a916b0b241cb924d0c020ada217c00d27f2110c30b8643085e011c4f08d01116a109a4f0c42f008e4fe422186170322350445ac1450a034cdc20b44cf828a133a217c00d085e33da267cd4b082d10be2178d5888bf07340a8442fa7f2110c30b8643084e00f40a2841711061ff40cc910b198d021e00693f90886185c69d8d7f0c863454213803d028a105c4418835010e37543a2842f1ade190c213803d099e098a217cd3b1ade0a6421740878c86109c01e93f90886185c0a28417110620d404382971add021e01e84d71add00369fc84430c2e34ec0068087028a011420b8883106a117c6b7829709af0c84131445fa7f2003404380450886185c0a28417110620d46bf8d3b1baa1d1422f8d6f27ae133e187831b27ee36c222fcdd5085f066467340878c2e350469b81911ade37540239377052e098c9d684ce801b4fe4006808708be35040c88d771bc60a5c2178313063a36f48878dfa88bf021c00693f90886185c6bf8145008a105c441881708be35dc14c8297116a378a22fd3f908864ec430b8045028a105c43d87e70cb21c6c44188351afe35dc13183210636378c9fb8dbc885f110c30b8d411aee011c13188330ff6063c8858cf2810f0c3c00693f90c2e17242e380871a8206441978d771bc636f40238297164e1b2c095826327720dac26b4087861e4fe42218617028a47f2006c00d0322350402293f90886185c0a284171106205c3a280b91afe021c45a425586524fda051c0a31aaa0c8c6d040a386360c646ae4087a7f24ec402284430c2e051420b88790fca017c2178501085a220c3fe8817115204a46bf83fd0b76442c8e2814b010e0a64187823701ce32dc9fb8d5504aa1b2c15187e3105238d422f81ad014522d60cc81911a8204a43a28cc726f60c3c18d93f7199900366bf800d1ba20a5c14d8cc7098f012403693de801b4fe40068d6d0886185c9d88047082e21ec3f38a1d0cb100369fc814509da350402784c7001a0c3c45a89e11bba0c4c18e8db727f637da4f0c30f009e4a4c0fb889b268922d6187804f1ab235cc94981f71aba058c18881311aa9131e01d8047031e331a006c4ed0886185c1fe93b10b8e22d466f87e5098e20a4006824f04aa10bc6aa84c5065e2782263c443276217242e384c709961b2c2178c3f00be0cbc0c78ccc99bf17142e3882b10f2098c20a8d7309064f0245ac6170cde19d497d8d6504c64eb40c78cde8fef350c2d947f58d620b9a230c001082d0a869a581991b8905169fc814508c234ec3fa830f06460c841508e0d1b8a1fdc27581991c250a8669d84f709f213c47288e551be60a846ea47f79a76010c30c8e0d19b6379c27782992232385c38d91748feb11840218619028a4fe43fa87f719b6112c9dd47f79a76010c30c84f108864eec67347f59a76118430c93f90b8a17243fa84f709e239440cc8dd5052e4ee438d85468feb)) (q (ReplayFast.packedGroup 6 0x50fe0db85a30acd50f62d29242a8771f2c2eb481f81762a5a2e8c81f0ba150e6014802301fd50de17c90eea86b3f542288fcc82f305e41af527782ce14128efd1df0ba93d267348f0708a23bb279cc7c50b06174a258d277096134ae6958f9082e705cc2714f319e623ce42218f489a5734ac7be543385f2342aa18c22306bd48762c4921ca85f1f4c90ed21d10ed50b63e785d6a8572a441e18ba4a643084c2584ff39cf23df42288f90810b4c840424edf8a6a4d2276dc04708313b6609c82348c5b3fcc76f8ed9090e3b6a218c62d086150a60bc835c8a7f14fc3a75427808e098a9f1d3e31055509675e9099089641daa11c3d10f194cde0239336a6e34dc4417542191f6240c85f8835000e0982083d0b7020d436e86d9308868f21541a3541f82725002a0ec239078624a2a0dc8c910d9506697c84e2a66f4cdc4fb53af807e4ebca0bd36104c150563a6866aa827010c13051e1828e47826e4c8571b9150460008414a81f01d41424c25865a3092a06c49f21714ff605393fca8171f2c8bc540983820ebaa03c07905050d3603a834ca80b0fcca01cc150e55143e03b850f087950061cc830aa7ff1f043934de1802e37829fec1e301a94fee2438922924b43c4492434d869a0a129fac199030214729a4c24126914f7e05381e301b94f5e437885726114eee196835aa773150496c48b782da496c195819a9123141c45b8890a72f2bc49cb8aeca75b245c490885510ea0d1c10583f2a7330e7415d5397884a2bd29bdc4250a0d4dde0988308a6e707ec06d5357a3da44b443b53498fa64a2c43b5323805203528bcc53522f2175a062c7010e550306062800301814c4e0379194a603472c2eb52eb893a45021ddc3bb07820ecc5da43bb974e0eec5e44ee395d62bfc1db8ae89dc33b8c2438ee09dd3122477452db81520362139cbeb17560edc5dc40898076114402e827327320222968c04901b14b3e12281fca59701bc21d4cfb99f6105294bc00f01854a0657f8a7907862baa93ac0210571075e0a381d6997300e465c526b8c3a4d22413c6cb104d2ebe01f8baea41319ec90450f38c3643ca0a5c56d0295345e3e08d169a3b121c68e524585364e5a912c321264519b63b6866ca417091c905512b8a5644aa876d33f21d931fe09c8c7e983f08ec60f49e1847e2782900c61927ad47fe08c92e8a3fb00fc13044d78086135a655c0411955019630b806499ff0fa467f4773866a1dca1a1c61b068545ae2b99300a2c303ac94b5119835e49aa77fc5bd1dfd27de30f89f6a20b00e48824c1d85263072887c3bd2625438612392249e8708e49224efd84764a02499c24b24e90fee1fd893292630fec498491d84a6247243bc7d310ed2c4e0799160940f171c58949f7808e10524acca0712b227dc1da896e92b30edc1e18958940f27bc50383bd12b53abe1eb83dd036a0eba732c6172595397e028849b2429395604c86770551385e22784f7082d38562a9847e9bf704b40b14df78e2e4b6a6f5c6210e82474a6efc62f0c621ef26eec6d506521bd26e8c62326e5345e2988d169b931c041a24db78b3e49f26d7c5d525be12c26d0c1b70ac9365e12385de9b0b18142fe86629aff01dc21c4d738446086c0ff4d658cf612026a5c5a309c5351e31b843a9a871ee43d885c902ee147469ec0730469339e12280ef0469337e69e8cdf19ce112c82e4cdf99be3ac269ecd3d19be3aba69ecce7209534ae2218f8299fb3a447348ebd22ce39e2673c451088a41d266fcebb08863aca65fcd7b051a0a246ef4cb985164e840424cb7a352429c1424c7f8452089c63dc6d9061530fe2e580f30469307e2b985d2828b14ac0a24b0d898a15e47a14abf8d4a184a50ec59b08da4b3c2f18219043a159c3d590c493c30394975916892731f4c586488381ce1a5c258481781520aea2ddc24912724c642e392d08a77091406881a489ab1a5c6c544c3870a067a217c4eb09ee10ba0a5c523126e4ac42e841458f96422a032c443240100360068e411a7638ec032864302964fe422384ff0b9235040a28c708297050426740879a7638ea032c0651a76021c9fc938318f639140a58e3b0a9638b20a5ce3b0b92171c27f84e71945021e0068e4080cb00349fc83fd2762171c2e586431cae019430b814b084e350469b853b010e34646b88e5f1ca236cc12780470d96130c4148879082a120c24391531c65130e337867525f638ca043c53b0c86052c6a08d37084e019430b800d27f2395c0438cfd1a2a33dc6a386cb025613fc0239356810f14ec0a58d411a6e00340328d4127f2395c1fe84d5031a021c6aa8d6f102e13fc365812b09d234f2043c6431a82185c02389e110f2220c43d88a90ffa1f9c04385bb0986339c66684ff26a116ee38d8d4109e616ec29381f7157d27862e285c7082a105c24193c10b75205e6638d6f09d224c2043c0871df916ee27484f31ca914ee9fc800d029635046bf90b1069234dc26ac7b30c861e943a78e571c8217246e8872118fe13fc71d414b80ca185c00693f91cae35fc0a28045082e220c40b88350b7613546e486d50a760484094814b1ade050c48682971baa0d24361c329061114ee6e481450c2e011420b887f118a05046bf93f9238a0c3c361853b1c751b0e1178221143913569fc800d00ca051472b86170d86471426a831b1b5d) (q (ReplayFast.packedGroup 6 0x539a5afcb5f0dda1b9416f86a729ad2d7e4c98b5f12f649c4199833729e92d7e3d587a30f1a1ba49c18f4519be10146a38025298e0b7a4c9c6ad05bd25ee3d88b5f05b61eac3dc87b722ee25ec37686e513264ae43dc87ab0f6e1ec48f8912e932725f44bf89878dda1b948e8497b96be1a843d587b10f721edc8bb897b07a652146a3897892f72d7c4bd86a10d3a450434f87ab0f621ee43db917702361e8c3c686e524e651146a18cde92f71a8434f87ab0f621ee43db91770236044c997933328b225e69398cde92a3261c4c789930a62261c4c7897b12a247ac4bc4b5f8dd252ea5aecb5f0a5a14d45ae54bb8cd60b7c35682d12a0e1e8c939950507a644ec37294bb19be19aca85d2b915d9542659f91d71669541ea8382df0d4e1aac35691412889526e743949aa9332be48e08aeaa88b046c0899445293253d637494f4a88b1ee43db8db528b20e140c28547046a51140f285b0aa0f519c16f9505a9ba49e4a635503aa060a6c1478fbaaa07402c1498fa49d0f540c7438e78aa070a3c14a8f4ea9373e947b2828b1d2d2c065988b3f16022c7c5998b17161e2ce43e683e729353a1e1448e86aa031bb433354ff9fea3a5c228900aa9fb2cd459d858514fd535e35594769a8710dc6a394d72976155c6a152b9a9f64ae2a4cc19102fe0574a4c54598f721edc2878d4728b208d2a7dd4fb05260a647a754fb9f220a2c7dd5435a86a3a42a7ccea52076114480e51138072444c13154f79886068aa5ec25b297952ee6a394d70046138a8d9d1b3297653caa7ac24929cd1b7e36f94baa9e71e2c19c529d8cee026494e80bea9e3186491254ef86d624e24fac3b513e9531e37694c6a9d753ac5db4db58f561e8c6da54ed8f9e360a6a7c7d11a9e48a2a35c249023e5324a3554eb952e0ed45d454e98f56047c67c80ed29225392a22c7b9115a155ca2254e7833606840b78546a9cb0f3c1d654af86721b94a5754e3876a2eaaa62c7cd298a0fdaa70d2f909bd537e37f9404973f1bfc5cf54dd803a00ac06e54dba85a19346c154d98c9a1ae2a33c7ab0f46519aa6bc7b10c6e05dca5054198f721edca0c54d58fa20fda99bc61f266d534e9459128a9a34534163520f8f9e483aa67c2410fa6175ca66d12d2441075640e81d4a997532c551446d88da12eaa65c3b5176137268ec8dc92341532610d822b023d52660cd949902be0372a57d4af0619531e3728ef2a603092c3d1854121a5497e3e5852b2602051282ac223045602dc621505384220e4a775c5310b06497a49aceeb20a624d424b849320a9531660a8728a987167c92154c18092035a478c57511e1422e60a908aa97f09042eb54bda95e00ca90ec7d32439041e08385d4a97704f427154b982ba469aa43c2f9290e0eaa218c70106d65012033c067086136be3e28daea81708fca0553a1a742022aa5bcef708963c32a5ac67724d551163d587b1288952ce22193d2a96308e4a0254018f721edc3d8835f046a52bca004c4b8772312aa57c7b90f6e04d476c54ad8c6e10faa55c6d5061152a607984ba98c71f2c3e68c62a80b1f34a0254a781de01ea838c67d05793ade75b9059088a41c2a52c5730b0a31caa51ceb720b211448484f458c423d12a50c637086d1abe2fb86ae9f0b3e1473d844b1f2d527ea50949f294614ac50754a1a9422962a51c535293d528652585291431527e523852d14251abe2fc86ae9a271c04689549d8cf611f228bc2390a2d526e38088f0a9331ee43db9497814e029411a547f80a2035287ac7b90f6e51fca2490f4a92b005c00c80fea92701cc21d53218dfe10949908506a92319f415c548f8b122d0a5afcb650a522d7a9fad2cb27e952360588234a7ff310c9ff80329a2714c4689548b83ba0372a44c61109c5521e111835aa90b005c01080dca90716ac999548182ca0d7aa3fc67d056d51f645f8872a8f71174843516f877e45baa3cc545265d51de4d789ad0c2551d61349308a8e70ecc574546f884a51bc2eb54718c5e199aa37d2df24d151b6012843aa8d7066c0ab815f263951a6098935ea7ff055c0cd42fd86fe0bf2494c239078624a460a93fea8cf16ac1e9878ca8cb180c30486ae91e3170c88c875b11e1518ea318a8f076a2dfaa31c3bf07662a4a6e4c1bd05711ffe6e487fea8bf1eac3d8830128be0d7aa30cd650949517e11183aea8bb06d41e682f90755472e12b825b06b140d633e9386a04b472c3944927a6761d541de89270ef123c646488f09e8b18bc3314abf8d522afa774d0351dd2409279acf4509d23cd293cc01f005a03723bec3c51529145e2c787c90d0e0f0c3be927907e505de28d851702ee10eaa2dc409080a145a4e6c9cb139a184a4e2c9c3138a184aa2cc0170042079406e545786d60312a2ac16d0706466217ec2fd24b5514ea298c0b0a522ffaa29c5350a5a2ff2a28d4510a5a14945fb545197e214cc5ff478f8c9a194c57d472d8da61bd2394c72d0f1e1ca2a27c33322e9513607f823491bf1f2c46f4d138f961604689521d84820efc90e4f118b02160c5f548df8b9e238446f891b120a1c9c3ca8f108ba314bc11d85850ba1512e24b8eee82e714740b98516a89302b415c5447a12241642219070913f446444f9160a88b15a4111851e896303ac0b384250e0a12c2a21d00b1ffe110c7fa544187862a8a689cd130b9d) (ReplayFast.packedGroup 6 0x5cc27180230875541e5db837517b14e769ce8b34aa0b10dca5095038c761ef2a80cddf0cc553d68c081fea64314b499045e18fba15142f054f382b605541f691f3046a06cc92954ed84ae0b62a72c01d004a0252a6dd18d05b15366240875f0f194a0e941835ea97b17dc85e54af80e610e2a36c23d07e9210e34c82c71086519e3e494d8a4d31a6c94a9269058d4db62e183e70d364db416353218d2e1f2432686b91212243c45d9320a8b34c54085545182da066a597cb2f1e7d4fbe02193ef04c550f611e94c4a6432294990542d8da61372a14c64d0e555066303946ca80f0254034806f097d364e5bf8d931725500e0378094a73b2d643268b5699730dd465c52d38dfe414ea0183f6868b21bc435885710be414c1a2529d8f561e7c35f528b8c861afa430c7c929b521163e68241225214d494543958cc2197c8a24209908a4534430886b072a08249135269914a212a006c00d1c954806125854523fb1f7486941538c3e13c40949358829b054c002814ca25f18cc3334f37a73a09726cdc7cf1b3529ee1db8a7a965f3cb42218f36962b29f459783bd16292ade2c2856d156d44ae124815d263607f270bc0371c2d3f0e2b6912a9f83187ca2c4db58ec65392631c7c918c528b634d9268944f00e49004a1f8c3a47f217ec71105f927e63b0943c93271c5ca1449618c7e501a4a8c3d125a5155e3dc87ab0f6e1ec4374855722ee19aa2abc7ab12a21e8c3db89930aae09244fc90ed0dd21ec498789611a8e4b644fdd4e9200e53d474749f98f62496c0b6832f033d258635686a105bd155e3d889511326046408a811d0aae49c4a3387a324220244897911f0f721edc0c18235031e024c37492c50a4253cc4b081bd065a52ba4b0d4bd080e44dc4c189e3145a27ec4b08a0906da194c11c94c492bf18bc35d95008aaf2544376841f1326254408a811d0f620464048912f223e1ba4372895f095612947e0855692bf1ba42a386e50dda1ee43db8183046a14843d587a30f6236d435094511a8e44dc28f8557081250643c68987036e0ec44af8a2713f247a450f4db585be4a746da913716233a7c5884c49a9da50b2620cfc318920db41ba8c4096bb2d74a844c4998920da462d54f5a9ea0a5c1488f50a9eb3e5c1448fbea93f402c7d2828d1ec951de8068edd092a3fd2a28c6a1080e52740158986a53b0b7c6da862d136626c47794db58d5a101c94e949c8ba71f2c2e94c7d836e4c9a50bcfbb05123e424c9cdb50ad6264c34f89510d421a8c46a83610f621bb4374866903324fd49979477293e51444c38c7d142d53a6a288f4598fa2f624c9c9931b6a0d844a887ab0f6e1e8c3d88d470dd23d140cc837f25b243b4987856b28ee51447d45477a12251da63ed4e90a6231f2a74cc7518f214ac6384b75973a09a45ba5215893a485241cc83910dd51ae33d8478a7972ee4a718a98a53b00ac77951e3851a3c1a83ad0752096111c82e5075889a110483a4d4780de351a848cf8d1f6e0a3484851b3830208d27d7d0431f5e0a347ba5115973209a45b851139f5a3dc4146903a9f8318dc25992ca91ab01b4a2244198832165446a887c9edb15f42c48ca48abf02cc2af81c29603187c02393ca92f73df47d9828d20b925464a8897b299246644bd94c912a20cd4124819c92a325ec88a86bb0d461a8434a87b11f821ba44a8824d24e24ccc2ce811f0ad65324077944529d20d747b68e73160125464bd91150d763f0437486a30d421a7c3d894c9049252e408f94e901de524c8f89445081239cc4a8946a9f8325ec88a86bb0d461a8434a8db50ad63f0412692710b3a047ca7480ef288a51e41bf8f6d25722c027b6ccf51ed93f0688a86a30d760d846da837f202e148495c856b28ed3d4e12681a49d173a2c7a9829905163f0280bc639050121067d78ea905163dd233cc679108224727fec7cf23c61ada7e1cb1f167e0dac58745578f721ec48f885472366155c4564f6d823e06947b68cde9f532edc49c8bd49f3b2c7c49c8b3a9edb03bc6a34f558c32112c02f91129d3f2ee41b48b9a9d1f2bac57e836b15cd2c465a58b2106d62c42044ce9f1f523ff404490169d033a3c7b68f551d013a3e7ce8f5505123a3a7cece9f05163ea27aac295051e3d52744cebf1d120a3473d4ec5892a4a7274ece9d1f863e741458ec49d3b3a74740828d1d1d3a7614c8e9ca997532c5e154d7848208ec53e54c795d64d2457c4cad8ca6194465654bb977a2a741da8baca8ef2bac7128af89d173a2c73e828d1d8144564bd911505bd3d4e7cc82931ea544560789114a553310c8ed51c58142187c02392a89d3b3d541498f9c9d1b0dd41b68b969d0704a427891c49cff028493789f69ceb4e0c3c64e73aa063a0c73f8e73052239d2741ce83052e0a247464e839d063a72a2cc61b0c2e3e72836c6190c3a187c83654458c720a0a953cf93090e3e1a897c63905a20a0a741c28d1d05022614980888be3006c2f84d439a863ab473b828d1d09350e6a18f7905263d326a1c28b05323ec2685c1c11a1532e632794c498fb149c63e4b5f80ba32e24bdc6e9023625ec9388b5f0f561ec43dc87b722ee44bc9538db51a854a9e4bd8b5f0f561ec43dc87b722ee1e2c897c69f0d3a1eac3d1878d0dda1b9424f912f19be51da8f8d2a70a8d44be35084051a8e00944c34d43866e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec446a835c8b5317f430786ee8b3f2fac1db8baa8683167c12390d30f42024c1a087a70b8a05bca2d851b0a3a01bc2d4813b29124a924cdc4951f251dce01f826526c202f2345cff9201e13c479145a9822a08d21a0c1191b2e16a412390d30f4e1e8c997859f0b8a0d0465a868b08f6328423c80ed046a180416f816d235a0b62345d32f01e612fc68d82d905bd0d069978d970b524b1412390d30f4647f425e91370cd634b49628bcb0682511c292853319310d066468c930a5a511a198c25929d90bbe6fb896113250bb61f581711db209be386835a84db0bec1ab426ba54a07f2128c21710e623bc1288c45244e1a2a128c7c70f820de2104cd5f16da082413593c5007e09b469993b31af60fac18d826f04a22df2136cd5f04d600fc9e2820916da35ec1f483eb25ba368c137825116fa0c4c6e1877315cd094612882ed05d609a4136899b1e6d09be1f583ed16d20bac5b5426b84122db41f48d0519ca027c9b58da31b0e0e2c9b48de484132db41a08da30412341404f936b1b0e0e2c19b8de484130c3c6af8209240e3862104d3c507d609bc5cb83ed16d60d046d1830f16da357c1f4882b105e430447e826b024e34cc1778d87231a0adc7008e190cde560c30e8c17246a11a43468d9d076e1d4c10442ef87d609bc1a08da316da357c6bd838b1bca0cc46e1828915cd09ae4158d5f007e4f141f5826f13420fb45b58d7b04a21f8c1358ae684df0d046d1830f1af60cf46e1826f06663792137cb6d05de0bb46af83e907da0e2c6c3918d26d60adc7008e191a0a19bc1ff95830c3a481c01f9235105620d41db826f16dd0d061a0832f1a650d061f5830f172a2b9c1f583e926ea382c0948ce50682357a5cac3eb07d24dd4705812919ca357c5ca83418682383c2758baf1c312e561f583e926ea382c2008d5f1af6339401f93c5025209441f6825d10561f8c1368ae296db2e546bd83e907da2db25cac3e907d62e52ac2c61d220e287aac1c3e9231a4dac700848f1a0942763158656a0cb1d0490c4f4b809637ec0f090e69e6b3cd47a5906909e2427279acf3509ee13ac832517982da0fac3de911f06be0dfc1d18c7e89631a6c25843478a6a1f2c329836d04d203148bc891704160d1a348c6770d21560694d9364aaff094c04c87e2aafb17242e59574aaf718d4333557980a249ea947c49b00a2035a60dc619053244149478c1aa7c74f8c130512d8d7244b4a6a48c98aee24da45cc8c911711aae1f686ab0f7955de19b8333033d452611d9148a77705b49dd55758c6610da2cfc59f1b2d06ee0df81baaa7b0124a9e555f8486067299ad55f097d154699a80430aa155ce2ce923092530dac4945571910a44daab7c4a12592129aab6c633271955ae31290bd003a184aab4c6210ddd10ce3548433097d1b3ea8486d30d9e08b428d41bb837600caab3c3850341559633486beaac7092c2f252ada55a0fca6cacd950c25558625c84bb0f62557e115851ea4cf0704933555d883e12923b2c7650ed2184aaadc6a121891c3e318870f0c25556628485531c2a182426e555785922582232c5c30b7e1192aaac8d70b2d554e3ee85dcaaa30104a9888970829553e3ec930eaa9b1f642ee554b8d4255263ed86beaa8f02ac87d554590661fec0005543896a524aaa0c5bf0b7a168c2d48c80aa7f02ac06c446591121f9444c887908ca000c20a55318b8616fca98553d815600caa9dc0a721cd54e62e085bd09d614dca9788a9118154de05280ab2189118e2e185bf0cea118a9c9c5c30b824e4aa9ac04d012954ce14b84d6aa63026c232519da33a54be2df85c10252134aa96c7df0bb954ae3ef915caa53017c21555278d961362a92c6cb05e9548e048919888d319d42345521906a4412936c05d24d9547e34b85851b3550be2a1808ca4d303ac934467984a619e23ffc241285d04960928123024e1ffaa8ec6e10dce2afaa8dc3eb0e1a1ef265ac0b51969545603c95148bbf092c2ef55198cc2197c30955178fbe1a842f1821d097d429e00e802b01b13c3685382869def3bbc77b84431e19545631f843aa5cb0e7c97255138c0217e433455118db20c1aa87c6db0dae1ef2a86c6350509542636886cf0f79534e199874322e9422e11e87cd21160fda8e6c763075d376607591cc9baf37646eb82349033206443683eea7571f4498ac24129a51c1e38487070c253b1611e8ec4a61705b412591ef070636a40cf50df870a19aa801c383223d32ce65990df182d3b1698a810c8f330b8c07e86ad29b6432a35cc7cf261511de3cc86b8811f1f5c350808f200611dc2d686bf1cbb4d0c25544778d421f5c35f824501e6400c16d8b13011e101435090c50b96520c0808633271a11dc31086690e16437449791650ec23656015847e88ef37446b493ab045a1ed43b886210cd21d043a186e10a36397423b8d950c2539769a0819e9b2b34346ca8d7b07d626b44e289710a5e2dd26cac03f1cba383c6ca861d1d89400e08c808f81e61a848628b130b96091408f853b011e172c350950d0fae1afc3eb841d2a11023e3da863b2a1e400c89a8235011e281aa87c7d70bf21afc3978668aa1b1f5c49787bd0ec244d2a84c0b90f5e027c0fb81f50f19144605c809e811f144403b843c811b1c2c28e4001811e00040465217892a485a0bbc051240905ce2fb85fb02ee) (ReplayFast.packedGroup 6 0x28fc5114035ab6a10142038409041a28cc01a8a4114ae294c7e19561149100d61068a33098229641f195b5006a16fc3ad82c513da27743ce890b28ce284a162c75b0b7e130452c83e32b6a149420284070ade173c47282c52b1e23ba162c6ff0e02262c37c8942806b0f8cada85250806101420384091476293c4ed89e9129e16042de85cf01ca2ebc34c823f13c223744718ffd229a23ac406848f092a0b143ac810d209200d4827420d935629642928a35041a28ec5278a53129e16042e7824125c2238c7fe880d255534168f589aa93d3101420486ff0e0227a2478d4a91466170c52c83e32b6a101420489ab11e228845148a2b13aa28947e182410ada1d6c5118eff147f2aac46e925513c523c64d594a91466296451a89c1041b23c42b7820c91e30f8cada89ed11e228fa51ac7970d2e295c5298241035e3412519d5b5145e28d45198fc30ada274ca7789aaab3f1304acf52ab891e4aaaadac60f0bfa182c30289cca0df109483755b3805a007c906927101a956c61ba8844a817194c1b6940aab5339cc4bf55918f96307aa37c69b28dd4b5e1b58844a3bb0dd44d54a4b93da292c29289dd0c9a47724f6c40508121bfc38089ec93cb0f3496b49d3880a10244f28aab1461250e20284091285262e202840913a62aac4ec4977880a10244c58aab12ed418e20284090dfe1c04ac84a458a4a26ba4f4ca45155627a2797c36528e9291e2759062941f139c7974525ab52283c52385249433100c202811919bd14962928a18ab5f0f0c6af49f593ea25aa17bc6cb05ed56b612181fd0446067aac7c6950971286650c8a1294970f844d54a478a52148c5064a43884a28b250cd58f147d277634b8699146a13044ee4525948e2864292852d14852866506852724022862523c52125da283ead68a47146e283c2999201149556b651b852f141d56ae4b585ad1451275e26089d69487480452155a98a424bb620284091609443e976910eab4f08a43de52dd866e4b72a13c61f284d2146386835885ef04ac1c582f710a245fa4d7c9af004e100c00f8407012a04642528eef136513662e085bf09b14a16127803f01364a12983c24f0c3a19d49838264a11302544d74dbb8c3e36ea77dc30f0ded3bbe8448efb20a2123c7774efb890e3beaad2c0390c3a441c1304efb892a3bea4d7c403080a3adc4d74d8785f20d641ab87a91b0d3efe7df828b1f2d3d4614c82931ea14b76018801f25b94fee30d93faab47187c13049d58d321a5c4ea84c11435516e37d86ff28b6288aad0d103082d567e016860b05724a82acec56f113d52a62028407295128460b78a10ab37100c2039279226d562620284072b1156662ce9260ab2f100c20380d10b5a12a25cac34f0509284620284090a8214624f8c407081227c49338a1093db27b45558a46929b101c5ca494392862aac4a655958c9e366a6c1c7cb0b9e14d44a24a5b9b06173a52cd59514b21f3c52d55958f921f2c52b55939d3a3a2c3bb8d42ab23255c5558964a4c3101c2048ceca41f1a5c9074efda4c23bf2992c02d0806007c20380d50945218629a88608bc3092c2f044d58c9e1352260c6ad0981499621292650a524c92260c405080e03f4260558f881214bc299852514b229ac523558d8c1e17f430586051389562e3a092b6ab131a8425c50c981fa4322ac3c24302ba0802137c2f904dd560e71891330272435aaadc383257d549612192f4a9db05bc2a184c2a91b29ac89991ee8abb1ef42ae900ea91315042f2544d86ba18ec38b938c868f1c041a3543ba1ce07fa8efc23b0ae6477a914d229226d50a62b785890b022b4a9e2c5a1090112b6059848088cf12b423353c38b0e16045ad4d478d42351a8fec24d23f94ecea4b944c8a03187c28053958da61bda9b4c7d50e9d4d8e2a985b29b2f07dc6cb5361827a4392800c48720014d6e3ea86f6a0db1b4c2714fc1815a02bc3424f818f621e8c3a74f7fa0da3f047c086151efd4ce637086e70c2514060238500a5bf0fb407a80b304694b760fc8162a5632da478352998e16146a93ac09b017d48d60228414a45303cc076847ca427185c3158cfa878f0e2c1e382aaa2e7187c9ca512781e6556a535c16f0e16150c28d482581ce14a490992df0d7117d611f943a897b1ab407e833107da172c25e92f100f2346c2a088ad02de434c05991270f424c6409d851a899305b4a07414da2e605320bcc71702f100d602f8629080200d430a8253013219dc2fa8825110e1fac264935a903f207c53552278cfe156423f5223816a1a0c15c500faa1e138a331c6030bf6198a801c6d31ff3154c2714fd78e1a400a791c5270e553b6691181089c334c2c707c2f923dd382e37f852d285138061da92289bcb17e430486f69b874d8c18b90bf1056481a465c2eb1fad21c62e49298895f1b64186420d88ba1d6c0d791190a9e232c10688a3095d043e167828282130424106810e88ef1f2443788711236242c23b872a9b47087c116819c9b0f088c1d54d5f8f8e06b42bf88229a67039c99c4d058ade11742a7c5d52562153a672c451278532862fb86030ded324e140827f0c0249d2646c2b5015a5232622c37522512fae386874e975f1a643e78d830d7115562aa84dc97571b7c5554b95880644da5b6c12b2a49121609584852a492dae30c825e96d3417424a90989343)) (q (ReplayFast.packedGroup 6 0x29746af8a5092d71f444b5896f14aa25ce0d6882292d725546af89be92cb0464aae44098ca210224a7c3b1129e25764d4895792aa0ed44d24953847a53524a7c25b04b20e9c1d482250f560cc24a5c9970bfa251c2ff86070cce252a4a6c59b0901252e4a194190bfe095c00e90bd29ca337c95c897c928f250c2ff802b0c1a095c12c801d05b61a8c3ef92af05b2035410e85e30b36120485e84a48bfb265c4d885fd1286251a4a4c3b728d9251e30685ff214e00ac23e801d2ae117f63068943005611f416d80f106621e8c3d5894529ba0464a61920d261e17f44a389c70d0e273a4a3c5ff04ae181c74e8e810e9a19922fec60d005611f44c2898d0bfa51ea4a2c24d023e4b1489b494381fa1ab419848b9917224da0d7c705035d25062c4921e8823070420846a78d4e0b6249ec7cd1d89242e00f824902b6494c98e80c7023d23c629793aa91df007c1ca917691930bfc1d74827803e33e406692a4901b1f2c0624759803e046489542f384ea17bc17946fd87560e9c34093868df30b2416f46c78e621cf43de46b783ee192e05592588bdb17b49e34641a3ae1b1a307cc89158615fc640460b8d462682302c62b0c320a3432c45fd9302264434389948b531c243204563808a04a49f284168a4b1f1c6a683f089ab3adc29284d508823aca2a7c01f0ece1daca8c45259d621356224844f2095132e2bc85910b0a32ba260cee52072073c793441184b609643b683ae881f15a42b187610b7110263e88d8c858b0b14750844b20450b1622284431d59007e2fe8605003e183c30582c51389007e00f89aa880f09a47d2401f803e149420144058b0224e2201c7d326290f8e2a28e18841b1c14106401f87c6007c292860f0bfa182c30289af0a8a27121f1c9ab003e0f8c4b9836f0dd226721f1c9ab06c2007c2928973137627441b783690b0626744d191c102da09bc1db89a6858b480400f414b914a4582097d2ef224500d6a66930c80631f6c171402d898a13f2013c3712115007e0a5812f006a10142038409005a007c4f98a290822499c16285b1004e05bc28f87a107c5007e016801f0806257420780311429103ea548a0b0d2e56d40a58a13006a27c450685792b2a25fa201c01f006236142018407143212921f1c5a90ec6183c2fe878d079e1bd2018c14b080a102401887b123e22912018c5a90fae132a016c01f0b52565c00f8245029616a409780352b6a1494016860b13e628a42088a0907d24a840da959f058a286c1f188e111760ae407888ad0a8e288c260945b084a140a00fc14b025e56d429284050812007c4d7854723e22aac37d8031145228244a389e32816260a018c5a9006a16b401889a6803f007c09789b2804f052c29284090a8e130484d401f82961494013801f081e151c844440fa5da4c942b5854f1b0a052cada80270806007c202809519be103c5098945142a13544bf454f880a10240b7851f0f621e84265c5fd0c0a55920a5ca110b5204bc20284090296288c26084cb143641bc50444cb8b52052c09784c12b1228ac50495b5081219346c2908c898304bc51090a90821128e2c18e24882304bc01a8407081227cc9338a24842314141089196881f101420384090a8e558450543e38f96173a097c12f137600d42fe8403080e1024826907f081e104427884ed1e76420c3f892dd1fc23e1c4139030825f04bc01a8409080e499c4d3412f825e56241f189b687f31c041b5872687c711744e04031836a183c01883d112a2561c184412f929a120c016801f01b216a42fe80350906182c08c9279134e4a844a8812f1bba361450c95a8806b183c2fe80350ddd06be10688b9119100d601a959924c215ac0d785250c1e17f4305860513560ed48e089c4835f00d4930856b0812281cacc95b512d6254c3e590630a4a173c470891b12ba194c8ee872a806b00d40a589b3006a052c906959a8297100c20385a72b66128a01ac9c1006a052cac689ab058a14948f688dd118e0f8c88c9589035d0f8e16295b50a4a10142048a211f86288c55583e313c50b162b6856f144106beada8525145e3f0c1fc414bab6a052c24181af0712100c20384a1094a15acad585ad017226ac3e689f51045052e4dd8403080e052c2d684a0829715b4ada8fc30a4a1014204814b12ca2aac4ab83e31355052e2928d04806b272401a89c10eb6052c2df8a592b6a292c509420d898a49da0a5ca592b6a14940a5820d29520b1434b8a2f1f8615b44d583f993a60f8e1b58e24858b26ec52c875b0b7e0f8cada85251f8615b42e788dd11d61c04162864f12ed0b162928a5a841b1d6c2df83e32b6a252c7e1856d12861c0410688eb11ba360a106c6970d3225242608940829706bc3ad85bf07c656d4292823f0d72237410686ff02960b12106c5250d7223742df95b5080a10241068a371556279c38082c591d61a5c34c89d7145d083629286b911ba231c11f85bf09061dc42b6854f0a9a132c106893d058a1c0447586970d3228c426089d8858b149435c88e3121623741fc86f911d61adc6c586fd0cea192c880420d8a4a1ae447488dd047e1014204820d0df223ac37d851f02ca208407280e705891be634b8699058b274c260898a841b149411f89ab06d644b201aca5907c656d4202840911e200d45108a291456275451289471f8616f42b6875b22d2) (q (ReplayFast.packedGroup 6 0x59425249659af635d41488d56844f089cad3495d8bfe181c33449498f8e25224acc7012815255e3e48e0a928b1224aa846cf8b921b3a4a1c529096123260dc88c88703011cad1426f870209ba49fc7d3297d155636d855492571864a99490582d6548a44fc0ab251d09b60b8826c90db15149854863803e0afc0eb91f2820f08fc08348518cfa43d23f7c52928dd1e4630e942087cf163c7b642e585323d52160c23922dd059e3e6945682cb12ac2d18480803b059401583b1139e00744d48969243d007600f802b0c2217fc3068607003a270c957927d1b6e26c40fd888507cd059601583b103ae2644a41808f1352270c4da824124421f4c34d80eb10e6238c4728269133e175c12d825702f226f44e186110bfe1834303852b120900ae436816512ca00ac0478990805721b40b2860d05ca00ac23e89f902ce075c4d889b5137e567416042e5932221b44b287d702ca44ec2d6802b0c1a023c0688481094d0b0690689c282cb2554160886d02ca49c4a6e82e487cf365489b42e5803e21b493889b10c2217fc306860705ca252c4da8d9501e62512172c9b104b6096443691d9134a075c4a589bf0afa227a0b2c165127d059e12d825910da47644d2416584b6096443691d9134a0b944ab89a912860b040d685bf03ae08dc07283e702ca1fbc10b885110d6212c431899f28da0fbc8918791067a24aa0b2c25b04ae05940b3899f06ae0d841f7887306fe20744dc916f1331059e0b389bd049652224abc2c110da1f64ab989be90a3075c07283e704b6095c3f7886b28da0fbc3e6836110a2272a4a5c7d9250d250e4a183b51351250e12d825910da47644ab89ee85cb0b940eb48e3a442453c16342c18582096c12c886d23b22572160c9c312aa08ec12d825910da47644d281ab11c6250c12d825910da47644d28f5d0722075c12b8f4d05820b0c4a5899f135216f40eb83e704b6095c3e9922110e621ac10b897f11d5252e4b681d69287270c4aa823b1286095c7d649158ae624524a1c1d71286096c12b8179137a26a44b88289051a25cc4e5852b29bd250e4b6899e91c7096c12c886d23b2075c15f82571352270c4b882dd05be255c3e98f9f11c609a4435899f229a05e46ce898b162626d2465c3b306c6232a482cfd7139921b64b88991128624140e28959139e25944d489a512ee1f1c7a18755266621b42b5925c920b273c4a1894b131a2644482845b1286075c15f89a9134a0b7c4aa87c7224e4abc47189b510d61a6c075898329a1252e4a589a89323075c15f82dc931b26a4482894303ae0afc4e78971134a0b744d883b704ae40f47d68f71091e0a2c77281191d4924164c68905128626a44e78955134a0edc12d825703ae25c44c88269133e05e44de82bf05be007c308802f0bfe183430387df255e43844dc84e31b2a26fc26290329323007c0eb82bf0c2217fc30682570c0e3eac16f92af1b6e36524c6c94303ae0afc12b89a9139e25c44d289c30f8e0edc910886b12ca0b744c18fac93170094303843c930745340eb825b004a095c3038269133e05e44c18d9d136a10f4589498384b6095c0eb8269133e270c2de82c326761bec4c0c16d06bd25fe37d948091c7096c12b83f124420d84471898e920b250c0e28959139e24144bbc9a9134a270c3e38f430eaa162c6a64905939e250c0e2895903ae0afc4d489a50f8e3d0c3aa886d120a259416e93330ad61de24b9c1d704ae09a47eb899e92cb075c15f82de9287273c12d8259074e06d44aa8943078626a24a1c965128525b6134897092cb096c12c83a7036a0ea43a88411135225c44df895506d215fc2924943933e096c12b825907520e9c3d4943091c70da48e789ea8bfb0dfc12d8257239d17560b7942e83af25c42fe89c312da095c12c899703ae1a8c16c80e1047e26a43e989431272175474388e300fa486a4a1c94312aa16144dc49438ad6095c12c86a305b21f4c4a18965139e25a62c189b892cb0384112825b0bfe00ac3068259003a47344d2897324ae02e44b4847d12c925a62ff801d217a25a24b9c3b10766561c4cc496f9da6478c768496d932e075c16d893e92d70f4cac349698056183425293c50955259e8e683d492c71f5c35f41d7932e18344a1802b03ae11f42ff8257003a0b9c4b192b902322596ab889b092c7075c3068997128600ac23e82e712c6181c89e496384ae526c4b181191ba244dc4d8496392c6095ca4f8257142d258e12b8643293e0a4414b8f4e92b7039c762494f9ebe3d9418a8f1683af0b9c0eb8963132e253c2fe895b135225544e789c30b16487a4adc99701e20cc43db83ed12b5253e1d8894f0b4631f24adc0d1048a168c4ad496383ae16844cb80f10662155c20887ab0f6e1e8c1f6878d07aa0344122895b836e50ec08f41d7932e17f44a1825712ca02e408c80d1129e075c4a38e8b12d6190c4fe8a0512b6280ca8f89fe928f258c526894712d1258e4b689670ada258a4b6c5730b0a28e20ebc997129e03c419885fd0ad616cc2ab81d712d7271c2fe87d1243e29344b9896883af17f4502895b1402280c4ff89df035a1f3c0eb4965805618344cb8943090212942ff801d2179252e1db89a4928f15e451e45fd932e250c2ff802b0c1a17f44a3894b24e2093407883310f464844916856b0b36253c2408965023e02e44d4896b12da) (ReplayFast.packedGroup 6 0x117e72d8e22825f117c097800d1c960a346b64345a84e187c9378eda825f04bc1a2856b0f5a1e943c6869b0a960cdc8dc454b8f5a0d143d2856b0f1a1a6c097854b045e08843ad81a28d3718843a1869b06661bd2097c56b1406152c09784ab094202ac8ff47b785d6067a34dc54b140615ac34d454b845e0884273854b033a4d0c725800d1ada0a3422fc45f025e17142e387b68a97139c3128345025e280c2b587ad0f4a1ecc2e385cb00a6152c9a1818d0e9e1e3419b81630dea00a4304848123fe129a2a5c05309ce189422f8d3b025e08bc2e285c90442171c2e581a3066a058c01488e3142a1bd430484810a96286c56a8ad10a562b5a50dc8e308be17142b98bf4942b117c09785c50e86392c0068901150615cc5aa48e3825e139c117822103460d8422f85c50b8e3294569823b11c61d0c7259241001924061338cc91ad9238e2e385c919461714652925f194d1ede5418b550ae62d4a273d34b21c5117e273808709de117a273c08709da139c27787ad068a1e942b5878d045e1ecc69a8e13066e06446e2818f19b61d6c725800d0526099c6b0835d2162369419e831316051d6e501856b0c421d0437a869b8c1212ac97d84a087e7392c006926d1cc90d1609783f3068a2b621f9c5c50b8e132c1f9856d0aee2b7a1f9c5c70b8a132c56e858315b50d1609785c50b8e0d146948ad4868b17142e3890085d71d048ea4145823e0b9a097c3450b8a04bc0a282eb0aee1a6c1f983d318191a6e09782eb0aee05141a283b1140615ac3db85c5044208a42e581ff0172034c0688a6f17da303450a8bc31a66302469d8d4509f23834902896287e7051409783450b8a05040fa8d37142a2e345e18d15084e0fcc6ea836f15f10fce2e285c917fa0fcc3a18c0a87e7149c0c88e5085d705142e285c71805051609783450b8e15b41758b8b07e605145e043f38b92171c5fd42eb87a6285a0a2c12f0a4615b41a283b12692171c1b78af6825f171c0978bf281d703ac34d88e2825f0fcc5fc834507622ef42e48bf107a62e1c2e28bf50fa60f445d6875b04820bac5ce822f0f6605141ad82e9025d05162e48bf1170e1f4c3ad824105d62e741b0887710de246c1c1814517ed0fce2e2857117e90d162e3834507e6285c50ccbf90ae22fca50bc5830ada301a1f9c3f3142b17142e485c717fa300c2628bf487e715ac1108229040234dc71d43458ad61eb43d2878c85d71c141b182eb068a0fca501c5c5140628545f2454b9c66152c7284a158b8e280c5ef856d17c5284e5a68571168d284650885830ada3272508cc950ae2323a506cb271b65282e2a584ef191d28268a18acd0ada2b2a502c05d00be4fe2501ca031c9e122c7164a038b8e172c8a98ddb1406386c24b8d06940712442498d20940314c48e449ff87061c347eb874f0c6a493414181a1215e44c24fed0b90836005c2fb843a93eb161c49c49f38b3a48424b2ccbf12c927c66bd8df9051a356a4f7c0b1032646ca4f6c6eb0dc60f3a4f5c49d26e527a60e0876d1a3e0eac911911b24cd279e9d3910493c73d1c7338f3293c31d0c95b4971803a25c24efc411033927462d181b713a1277631086f693b730cc61b85231861276603b8d3c93af07043b6931f09c20eaa4eac9a503fd274e3cf87ab0a9e1afa4e8c24522f9273e12191bb03f9273613391a90c6a00324e5c0fb006527261bf92be938f0f4c0db85a52b0d271611f8eea9387090c11181fd1383031c0668410937f06b48cb941b283926f64b090cb2a2926ee330854f0eca070a4dcc84d124126de3e6816706d61c049d649b5814e522a4d9d31f25d6499a4d8c24f1e6d242e0aa890a935f148ca67465d8192047a32dc65d0bce196a48cc037011518de31b950289fb1ca427e88b19162246245cc8b90419007e00f9338897b007c25e49ad803e55aa4d5c01f2a7926a600f8d948ecb007c3b2470f803e1c3a0ddc01f037509ae00f826a934f007c8a849a5803e4a921cac01f07291c1e00f87069347007ca79499f803e54724cec01f2a31266600f94f6932f007c9544987803e261a4c8c01f20a9263600f93fe9307007c55f45bb803e16ea4bfc01f263125de00f931a922b007c98e481d803e4c0a3bdc01f24a5184e00f91248c23007c779460d803e4b1a2fec01f23a115fe00f9164840f007c103445b803e45120bac01f02e9104600f8c4287df007c85a4033803e00ca1e7c01f0c2500764c885fd003a0da44d441d9866e53b200ec97712fe04040ec89a50bfa35ec01583b103ae0afc2ff82570c0e0b7c4d4801d131a25543eb855704720fbc437887310d6215c434914d261237644de89b50b92449c4d683cf0ec21ef438589cb0cd2194c7dd43cf803e116c30885ff0c1a181c4df8d950eb649c448a89c283b300ac1d881d7079a0f3c2088955139e26fc4d482391e8615fcad7877b035a21cc435881d10d245340ec923b1bb200f4659497f8bfa00ac1d881d7057e26641b282df135200741ea8955082208e44df83ef12fe21ca2fec25b04ae267c2fe8982931b00ac00e83da92ef25dc4c64995851a42624c6c1d704d2096c12b899f1307473c4cc802b0762075c15f836107060b7c4d489cb003a1f341ea895507e2104443989bf12ff207416089b892ef075c13485fd8bfa267a4b9c5ff0c0e199a4b6c61b214925a62ab896282cb)))) (q (q (ReplayFast.packedGroup 6 0x50411487b705d6133a114c4830452111c73082eb07e63822223c221045e08a41b0819a885f1484213423384520d8411782210466068a213c22906c2111a119c22906c208bc110842f084e349411987411c95109e2e287b3084e392cabe84e51a4a34dc8f844e584520d849db442784520d841178221033608ce66382290c8604bc7228141084e33dc9c187b71ac2120c1f942299ada13941198ce30452475401c80a30e361d3472593b1053211449d2422989ca08cc9ea869b09ca338c1148d111c9e120c01c80a3240e20cc40a88070fee0714061800f02911fde0518483025e39142e285c70fee38a42d98771246e19d471647f7890604bc72285c50b8e37f40519207105e23f430e8691246e362433a8e531c0508a60a08521025e39142e282210452171c2d785b103fa0f4c1d880a3025e17143ddcb8126ae2e3234dcce309ca04bc72293830466028c34d8e4b140a38246b6804708a20a649d18a268f6f04bc72285c50b8e4f0234dcd6d025e39149c18e092afa1a6c2228e208d37187c0c886599a82028c74180868c83017c4b644e589ca39022e5c82d0fce4f4a272c4e519c500367258901001906b60d691de89cb139411980a30b8a17247a2838513b5139622984491c96117eabe8e20846708bc1108233085f05040cd42339ab23344119822f0b8a17241108229085e375c2a3871b0e8200e4051812f1c8a392c21393b1053234049d2938308a23712223c22f0442068a217c22f044214840d144138c061bd2188c5c50b923d12051cd6d088e0c440978e4507be1edc725842f0146104c501844d08a233aa051c42f088e04bc722878b25260c441ef80a3061e189437b86d5269a36ca209c42f0f6e003472587bb0c82111c0978e4525260c441ef8d3b01460a3430c845f082632f468c8e1722b6172a209c28d0c3219642728cf31e6a360467285630176104a32cc495266d117e66d8d071c36287c88885ca885f1edc0068e4b051a1eec2238311025e39141ef8d3b085e117c32c8d071c1a384c3fb85f72212386c6ff8a1f111a1a6a3fbc42f014619646d286d5088e04bc722878b1df519662238311025e39141ef87b71c9610bc22f800d051a18649d8878b252634ec051830f22ea189472d871b0dee196436a88f31b6236cc50a87e50d35117e9a58a02885f1edc7258447062204bc72283df081610bc72b844d08bd10be3db800d1c960a343208447025e391418883df1a7610bc72884f10a0110be20587b7001a392c1468641085e14023ddc12f1c8a171c223878b0b8a07ec2d946419456111e18884471ada37c419193d0888f0c44051830f025e39142238cd5198e333419186d5198604c49af8cbd13c2109a223c7b7088e0c44051830f025e391432087bb084e35040c88db328d234623ddc3110646398c6fa46418622398c6b844478f6e0c4432093f3088d19063db8e4b08a6003414993b10c32190432c952111f1190614985c50b9219023dbca1b06211eb6274844f0a01172e01c805d0516022a188c3110146367c187812f1c8a08bc2e487b30b8e172c36a87ad1c960034133835d21620c240148023144635643c5828d1b5617dc2fc8625087e12046e28de31b8e372c2438443266d1eb63d6822f04421eda3d6c6210622028c6cf86d504b60c3c0978e450f761eb411787a504521ecc94990b11b5228a41ae40a38622028c18c83171ab21fdc0c88d248fef111c3a18d251ae2063466385c50b9255f47a284491ac5111e0978e451a7617142e38e4b1a82109c0068d6f032233dc6b8938303ee35842d884e9089a06342418cc71202104a051c2e9144a028c512831b06223564512831b024e0ba40978e450b8a171c5178e4b07be34ec3c5800d141a35bc27584471af2331c480803700ba114c48c87f910261fda223c447111528be09794d31c8928965128a2b9a8204bc9498e44944b0c446e08a251a6206446fa812f1c8a34dc6f985c50b8e392c213800d1aba340c9c181f71bce16c422684e9090606346dc8cd4944b0c446e08a1b861e0c563a193dd256d0c4618a83111c960a44006431186220bac5128a1a862318841b0830f025e39143dd87ad045e1e9411487b306224a4c8e5835b06ba1b546d48a298fe227341e783ad0e820abc4ff4a258a420d8411782210f6628a4133835d144928a61b0822f04420034310819f06c20c3c0978e450f761eb411787a504521ecc188929323960d6c1ae86d50fe236a44e683cf13fe0abc1d64315862a003417583151a7617245148d711ade28bc6a84a298b92172c1b087b3045e28ac1ae91f506b61b54187831d145204bc7228d3b0b921e2c6fa8de91be628be27f8af494570d841178221144b0c440cf431586c21ecc117826706ba289418a4a298f4a1ecc37989dd0e9d0c561b08a23025e39143c58d3b061e17142e385b31a8207140fd8321062a33dc6b78d55007a1b5437b83070c4a35dc1cb8d611aa613c490b4a2586c21ecc117826706ba0c461b0812f1c8a42c494993451aaa0c446ae4a2394462894697831d1a61289619083231b81288e6ac8d25063e3572510c633087d222e27f869b11164d4250dcd710642352250acd390636369a501ce570b92172c7098dff08a634b466d48e39916320a0a6c04502991d6e6d481fe8d3713fc88b44e58b92171c6de84e51cb1152e32686511511) (ReplayFast.packedGroup 6 0x2cea188c45d06210e7e1cf8ee09adf2c1c58f8363161d35b60588032887f2d24a678b20873f123c80d435186a20fac1cf839d087d0d461f582b7140a1a041a84d639f2e0a6c73d4d61850209fc2fb93a89abf39cc4b289cd05013576a2f94009ab318c438c4d5584ee00ca6a9c9150c19354686295148e231c441ad46938d26067207cc21d045603e40d1819f009602526a6c0b127313526255859b1c6d1fde8dd94510fed1a1634283ce9a8b02c415d4d419436147a494d247006624a44644d3d809e068269dc65f08e6117c1ed476b819e03244cb4767875e1d9c3b547f78c6a1fda4c6c15f131926d602789b49a734d84877487187d20b041f9887099cf1ea469c41178222045c0248977018e339a4d3c0c7134d0e7e340839e9a731a143884613826a184a69bc76d281134d668c87b681bb223406e443f846a0d461a882c0801b003421f439f873e0ada0cbc197032207fa699c3af07b534c64e8876e9a5f003421e4d29947209fa692c24503fd24a63d4839b06bd1e2638089288f071e0c3c44d218c324fba68fc711058134663d4839b06b5345e1ed855707a9345600684389a230afc0eb81e3019a3332683c7d50f6d34161bf925a938b2734142434f869e0b02438c767079d1c4e4388713079d1e5611f89c50f2a345a681d4b71cd51dae3b583ce86070c0c1d7876d09b934062e3919e8f131e241604cff83f6435267dc39d03c60f6a67bc5b926c61292679ce972016112c7ff47118e2a1c441e74ceb857e075c1f682ad073a339e208823499cb1e0416045678376159a671c67f0581336e399873f0581288e1218a2299ab3bd477684431e0d334639c874b058133361f684111071145610e822b1496066a03bc0770a29332605680fe998f090c0fe4cc3a03a40ec2219026997b3a9465e903a997f31d4a528abc994705fc0c58234858b0b146519018997b112c8134cb7a19e44da37ec0a90dfa0ad2657c0a701a92e5631e8b9482eb099c6bd823502ea1fda653c225043a0802652c1f103ca08d24d9c0a90d0646344d98480994740bc2288ea2993b090c4564c958c52320a646d0271d4a111480e4c8b88222852644c0470c324f4c9df88f69907185c67d4c7d832606044464c7b8326310e0c08234986f0d249cd4c358306065411a4c33934a08d2618c131006530a608d811304693096312939498130894115813e980f1d9456b4bfb86ce2df45c0836b172115960dd856497df4b64a7442bd8c020af25d7c03f282e2eb601f927496f719d4ac24b478e020db2593c37f13752c0e36c86688c27184c18449bba23e3f5c3188668804b008c01280210cbe26ea56cc6bb28e12b5e33f848095a73f5c52686690c62280a568cf931f1e1ddc7b8429d86d209a414e4acd98022f6c5f78b7b181a250c5d2447387d2153c16040b7837611cc05b4acb8cb20f7255fcabf06420c4c78d4abf9e3e0c6c7ec4a899f1e073c7684a5d8b1615c45604a5b837a28fe0dc80328a2b145496040d7809e05ec0c3888d147e035c0ee857e94b302cc23f4a57a0ea511a52ac171027d0db6134836d21b5294e0ad815514a3245408f4a4f848a06744e181fb299129361f5816d0469292e0ab815f10c520e612480f104690a7614e8839225129261bf94b8948b46fc2524a41872e44ca51fc971111a013c3bd80d6947b218c16c4a3b8592488a51cc07500e208d251bc451053245ca51ac05f0536112c48c4a33823a08d245ac61f116928c63d98a2f83ba08d2392c7c906da193c96a90d90e4928ae1b188768d0f2f5c5e5868717b5276630e825e801b00344ec4637801a18da4f7c00d13dd23be00688ee8d8f00343634a29801a5442513c00d25bd289600693b294470034a1d455d801a157250dc00d201d285600695248e8f00343a34a0d801a30a2502c00d191912be00684ae8d5700343554a03801a45e24f0c00d2a75276e0068f4a85db003417649a3801a5382497c00d18f52406006950091e700344d1488d801a525a445c00d2a1d206600695088ff30034a8247f7801a3c323dec00d23c91ede006951a8f6700346fd47a5801a439a3b9c00d196d1d260068ce68db300346ef469b801a45da32cc00d19fd184e00686d88c1b003497a45c9801a184a2e3c00d25f11716006860c8aff00348b642d7801a0b5a27fc00d21ed139e006892e89cb003487644cf801a1d2222fc00d0afd111e00690dc87e7003489042eb801a4342096c00d02590b0600687bc846b003411a422f84720ed495691e6845308e41df8819058108861ba85311c4904be86592c2810f00344ec843a801b021c00683f30451021e17580871c81028e36a8c24801b021c2e285c9001a151c720400d810e003405181991c81028e0438229001a1e943d980a31c961d3c30b818f0cb1028e69d80a30b92171c3a08e51025e30cc61a84c51861021e117822109fe021a117c45f1c964fe4114844d045e35b411480a3051a45ca188c26924d10886110822908820c42117c22909d2021a110c2290882148405185c9186604be0978e45045e171411085c70dd20e142d9815d033d10be0e68772884f481c01f936e8467180c2fd8666845338249a5800d884e17142e485470e821c6c21782290466028c725800d2762139c9d2804719b510be11485c50b92109c2a384e70e82336c1f9ce2f1c9508a62178e41088e)) (q (ReplayFast.packedGroup 6 0x196480b8e2c82c70924997819700aa1f5c1b0897105b6107c19983d5070e0fa43b1816d1026058c32186bb0d361bec38b834b100a067446485a11c26044c1a88621064a339a2d0c56b0b4224a43dd89d1140a2f0ca588aa2940b4d5c5de906b152924a649489d1140a2f0c5518c0304522fd2502c5310a562fc24e8cbc7154e2fdc1148c0492532e245c88527170d23260798a3f034920160b683e9049204540488093140a08d40de892882c705b44b883d50ec609243eb82db0d7e457442888c9100a06740b18e6d11bf047c69984aa82c7168473681630032014ca30481392e201540cb841f06660f543b183e90fae2c0c4b88055032e107c199838702da0f541f48249265e1f5c1b082db0d7e457466b869f10a220140ce8dd718da38b40438bee900b045446a8d5c8edb046472e47538f6a368c71e931317dd16965e78bf70a6a2fd2292c96900a9107e3eb838507aa1cdc0ffc6e10d7e1b9c2fe419780aa0d844b883d303fe0e1c1f5816d1886065c0c88e4f0a42520c04782450fae0b6c91f8cf9023e15ac2d685a50e9203b458b847b226e4de435f94451c5907fe3a281fe86072edc9a48bd483ff01540cbd483011e09141b08971032e04644bb8093031a310c0ff8e3d0ad616b43d390b9262608247d484411c39065e52781f503be242c0be914b0e91015602a833307b905ce8d28bf682932aa42928a9481c330345e18ba115461e24605405586c20b6c02a92af01c205242908199032227446f9856b02e630345e18c030ea614920b9d357178e237c5e4414985b6015495780e101a2071412489711be2391408a89770122024c0c68c431b3a29344ea89d10f6a35ec71e830f25b205240b99313083e08246e5911515d9052624189710202449c238849912fe027c1048121008203044028807102620cc0a48d2281c30344124836112e20e0c1c283d7036a36cc6f8853b023e14840c88543032e2b3407089d10ad638ec0fd8bc316ee2be45d08bfd17da300c3e382690e0a1d4c9b641fba6ae38a202ac24903f64ccc99787df28f21504870920b03f2079c2908199030a452c8af874908721db41c383d712e20b6c67a811f01da452c02a891505fe295426e83032922222a3b6c37f079a38bc3b68cf519bd1db69ee95131ab21dbc34d45af868e2f545e18b7715f22e8460582690ca626da1a3c403172e2edc5e38aeb068e2dba0fdce4714a606440c281990a4209241b082db1c9607ec1eb838707d206d430687170e9230a407681ff0b5e1db434d8e2d069232ec1d741fb94a6391c0c88185033214841b0837f03f6452c05c9273013d07ee12481fb247e393e0f18c2883f7092416d856b03f6079c58b811f1a5238b4a8993792451392e723854714a5391e52981990a4209241b082db0e9a0e0c1c283d707d206d46948e2c94a725c4529811506663672691c0a11a4539164b894e91c7a310c529c249149e4e145294a4f8492067452789c11ae5310e124811512ee310a714cbbf1c522e5a188cbe516ee2be45d08bed0622300a720c6371a5d36ce12481151b6538ee5db8e2517a938de5ed8bb7152e56bc5e94a5599f2047c02a8a55122938ce1ff93069c5f2f6c5d48bd317322f440d78bce9c5b4ae4a634e2996de250c5dd4e1999be3862424cb6f177a09a442447378fb61aec39b84729c472f2c5dc8be91dbe2f92710cd470d7d386e16085590b5d386689b8bca9be303448a580d119f253243a48df09c2733e42539223075d2cde2bb8c02962f2f948e08bb891732c5c5878b39166e22e459a4d85a8923612706c44b1cf1382e5a08b3b0b1629fa704c24d023d380e7d1828d1fdd296e52d8c349bff00ac1018205009626926fec90b259d209e0158827040137ee6368ca2837f06fc0de876e94b306ec52c4df980560244049897704d6080c0c6818f02f642b43a74df581a25324a5c4c618ed653248ed48599d36405414c8f6890934c2442d8859117e21241068dd918c137ce0688cf91a4937c61249199033a242c8b14de987ba0f6c6f3c2f91a092ca64da90c6959f282464d8c910af22b3a504d42914112c8e7128b2116464c445944de38ca60db26efcddf150216045414ddf8b0a523a6edc521228e2d72698cd3107b5375e14180171baa28e2006c24d19f23d4c0064dd5a7be33e2636c9b519f111c6238912698d331a46368c6e9b9711347234dc7808a3b1a075c26901d531b62958c6c9b8b369c5264dc18e0e11ca6dec3e9046936e6015801e94bb1f5c35f87ab1ce928fe02787b2810b00e4042411b8236044c61488ad1afd1ee60fa8a3f07b9183e3078a5d294a2b223d3c7a70f721afa56ec56d15b9335e3d08cd69b6f0144a0693329b63011c3158db09b6706043064db1851a320a6d5c30f0de534ce0298914947f0cac6994a0584b202440c08235140a02c451f4da7812225dc6d2ca5b07b5367ea5e924c9b3b0f5c1ee8181142936562fb86030ddd3636240855b0955362683b905f088642626c2c2b9016230d269ecd3d133105d632f87db2186491c0ba80250f6d360e06780329b03033c0648410864b544c8a080ab09020344192878116071884581432587ba0f6c1928d369af310f421b9485093a449a23acd7708ea20644ce4d77882200cc096819e968f1f345a34d758d020b02406d129182a20326b8cb1f299e2cea22ecb1f0806) (q (ReplayFast.packedGroup 6 0x46c1f945198a422fba08dc115049225c416d816d023626844b143f3809a075402a82db17f64cf4a4f407585b609fc80b807512c60f741eb81b50e9107664b383dc83ab015416d81d50cbe0764195824907e6375ca4d43f38cc21aec3ed897118c20d7c3978d3a86bf092406881f902aa237a195cd7b0ba20a3c1448cc483b30754026805502320d7c0ec86bb12e20cac1ca874707e50d7e16d81d50c86493c02a804d1fae01f4a3c829d1ba214641f48d7b04120f5c1ea808f16ea4c4c20685d506bd146635d897106560e54223432b85b6493c7eb80930122045408e86610d761f6c4b88da707ae30d411a854f1b8235dc30982b31d5d07661f483d707aa16b472e41d58fb6013402a82db12ca09241958e7303aa47bc36a941f14720762195c093022a1f6c4b88cd70d7e1d3c34e869f186a007c6d341d585b607520ecd4450d7d07563ed929d1abd013602a8971009a1464195805503b20134321824915fa2bac3e6897104da26bc45b836b15ce05b4524945114f205040af8157047224541fa811f149a21cc05c81a703a922de3e683f110de246c39581670df622dc57349af849214849978dda88e3099c4b08dd916262bc2136cafd15d625c416d811d02320454927847106d62b9c13688c9226e1294577447185b6493c08a8119023a25c4a3b8aef0eda12944d78aeb15fa1f341f8886f1236190c57384710a420312195c04d00aa25c41958519a6864de49a38c60865701544b8832b0a320cdc630452585b6149228cc32b009a01544b882db023a046408a924f094a14644d7c26d11932934059897e8a33076428c88519d1a2f1c1b48ba28a330764026832b0eda0464252809301220b6c08a805512e211c429085110b5e4c5c95783da8a230fa452d44718ad604749ee8971265e07ec0b7819f02ae072c4bf851908e24c4a0fdc2db0c8601f414e956d29d22c4c0fd85108657013402a897105b60924195852507d605b4a28919902be055c48a8dfa8a4b430ca4d432b8492076402695130c8601544b882db023204549278091012614948e78a4d223e0cac4bb8a590df6272489b852117722fa454c837529611496049809105b6493c08a81190492544c4b8840718822c4489b8a590a4a4cbc42888ad1c7a082420685a48a4b063c2928c3490a34cbca7487bba2aa424a203d47716e6101c5cd45d19af6333c1458d5685032584a2640e19ece404414c8e98809b0134070804d12d225c408e81150237024c6e240e192d2335c0b68a491bd101360ec805512e20b6c08d852110a201343dd8969049237d463083db0282057c0ab83e9217a245465185f7023e069c0e08281017236dc7398e3701c22bcc2e88a788f7701540ec811b10a2013429082db1ac239cc5758afd15da2b9c464836b1b6e3d4c4fe8cf2809b25c408a804d0f7521460ec805512e20b6c42889b7135e09244b48df507b60fa4630815f02ae39cc48a89611a52047c66f81c1017238da4d7c05503b221444db82db135e09344c649b795d62bf45768ae706d653fa4d7c8510236148402a82db119209244c6ce7312ca09fc69480171ba924a69ab91491529232657c8aef2932161c2c48aff07a629e23ddc9691b4e1eea428c11b0f4e060c0498091022a04744b8823514b6369c4bb8d1712c51eee3d38c3488eb26946d2411b83b201544b8811b10a211d44b4932f12e20b6c08e8115267a01346d387bb13f5214608d932f03b2015416d92c51ac2204e739880595f22bac57e8aed25ae2b9a3ddc7a71159046e4b4811a8607155c35f411ba65e076402a811b0d421eec1248905228e52b4a7483028f771a8434f87b1265e4b2c5f7830282374cbc0ec805512e21eec1248905233245ec0d09147045a53244c694e9060654dc08d47bba65e07644b8811d022a1e9c0498da7115a53a41818d9527190c0e9978a5718820c0a0ecc6e903b11e0e9b8826483b351e40cb874103b114966bd809f04120a244cd441f83362704a6441d9832e01544b881d9083e0f6c1f4847507e74d0c1f94475920a09248cc81a1299203244c643f3920a092435d87db12e2046408a809307e5107e48282490d761f6c4b880d102ba37d40cf811501264d0c11683f388ea129214ecbb715da2dc45ea829d173107660cb86bb0fb6015412481d907e61cbc19b8cf52aee0d7c20f822d1ae6386c89b441fa6f20d7c2dc893a87e7046419b81a086bf2ee45f28be1135e2f7a0cbc9710fb6065c35f4325976e2f545e889af179d065e34e869f13d9058eace8bb880ab065c02a832506be0fcc35d816307aa0e1c38b865882c70fcc321816306be1504192852106c20b6c1bf83470a210fce0b1835f0a820c940c28199049214840cb80550fae0d8416d852507aa0e1c1f487170d7e45741f9869f10a21e2c20f878319f2029c0e080cf090249ec250478387d2461461489ad0955107e6eb8e2c86bf0c940b181850332065c02a87d7083e0f541c383e90ec60d7c2d0c6d920c90d7e1ea83e904921f5c16d86bf22ba335c34f88512942151c98b89f31bae51ac1af945f283e30a467a8e18883f0c940b18191033201542ab837f0a4a4f746ac85a126664c5c3c19379083d1686192854702c514465e18b7715f22e846058269136d107e288914a86a335ec4e6432582c60664290819700aa0d8416d9479070a0e0c3a6873907aa) (ReplayFast.packedGroup 6 0x21ac48d914d03f6092457681730e56059c37d86ff15ce280c57a83eb02da293461f80ef232a3b7c9dc8af882eb1d0c0a4c05502922bf41248361023a013457694f9197a05cc81b817515f215040eacdb7229633e40d28d1482eb01544228aea82e7148429a81d482930e141c1805528f22be45758ae515ce28ac43788bb023a01345768cbd08460d7c81b92630a862bd208ec05515d6013416d81010232052408e817315fa4d0ca89840704da2b941b88dbf1dae3fc47b194771fd6361430e93af1f8905ce16d811d249e01545768aeb28f23f5c57c8ae72442090443988e502e60d8c57286e915e62bfc2978f3882e70524218411d80aa0524575804d12e2047457e87cd1fd20dc41b58ae515ce1d640b68a7904720fd4435914d03f6335c1ae411d8292045408c811d00aa2bac02687db1bf251e453c8af904fa14848f48af28293046408e805515d601344b88199031a0244049932f04d62bb457c8a7929ae488443988e502e61d0c08c811d00aa2bac0268971033206340488093265e09ac5768af914f2535c910887311ca05240b9cafd0a6a174c79481cf1dcd052602a8aeb265e2be43e98aed05b62b8c2928b130baa2bc43f78af480ab013416d810100aa05240ba824902e60cac21a8851051e51440b68961248e466400b805701de4d1c08f8dfb191a120c518830f053a0a547b7896d1ef50a7673b8e7f1d4105ce0b981758292015416d8175249e10d442882818c4226ea0bac0930292015402682db086a21440b695070502330c6cf808682930154026897105b61f6c0a486bb053a09241958435051e430c92387f70e1a47bc00b8021004603bc239892f02ba05d2147c3f3052a0a3c7a6443580aa10c60268fe887e739dc1448e84853b05249a182db00fa0524321947900aa493c33089bb053a045408c865f0d7601344b88fe9086a0fcc589807508621d1c61a84a50166301a1f9c04d02921aec4b893132ada449c2a183f2886b35ec1448d5a88633a7c81e8ee5092a40721f9c7db0d9e267433f8ded088d05260a48173809a015407541498fb6015402682db010e235435f40eb81d605247bc82951d59052614b829b1ced03ae7f78f6305323a52043c0871ec63d341488f78810f380c14b82891f6101560438361009a0b6c1f985d10c76021c2e893dd00aa0dfc95b400da66618cc0068d2f03ca35e202ac087070e174432183f3009a0b6c29d84350a4203ac34d87510db62c4c02a85410e22323416d8361010e17443218055266615ac9bc9271255e166c0a4817308622efc4248b96886308e4a028431173d05ce5e38c05182605cc4df471197b22edc5b88b99168e2f4236dc63320c903aea8993dd009a25c416d86310e32143438785411626188c64680ea886b013429d824912e20b6c997884129d205bc995815f02ae24542d2811f111a00cca53843501d614cc2978c0a8ba30fcc0438361009a0b6c36d826712c22c4c65e85d08db70fcc0268d428c77099c4b091d31626188c64685d08c271f341f844ad82be055c01943f3810e0fcc3098b130332544c9a18115023204741b08971265e06040c687530b7608d42569137094a388a309c3f3010e18cc90c43f383320fca2e8cbd9176e2dc45e687cd1bb2453c1f843f387e6021c02682db265e17446fb94e9206d174699e911287e7066499782db12c2045408e8087009a25c44f88faf29d2060445685bb07e64b2c301863b230e16be2e384e287e7449c059897f0276335c8c340f397ca533c5dc4087809a0b6c1c19479010e1d340cc85d0810f51e41c1804d12e20b6c2d786130d7614ec0438b1307f203aa043c4cf0cbe092407984370876524c043932b07e6047a29dcd7b19a60a2c6ad43f383ba0092079cded22be54dc89380f30cbe19841c28249099e0fcc29d80cf0f66277a309c04d05b617466a18961162632f407545af87061d0c16d933d009a444a292c7db1c4111c60dc897e87f33a9481b8449204d03ae5db8b7117322f540758bcc87e71d9433f89a908fe44d436d802129924a6421e4075a06e409c220901c80ab21442d7404d80aa013403a8aeb15ca0fcc57e87cd06e20fc4437886b123645340fd840707f2190c062872b15ce1bec88f43f980aa01d41f98afd080e2bac0268ae506e21f341f8886b229a07ec1fc8ae719ae447a1fccaeb06e21f341f8886f12360fe2203c521265e2be429a8aec87e7013403a8ae515d651e457c922110d645340fd8fd715ce0d8c576840306bf14bc579427d8fb63e0435f41fb85b611c457141d5a65e2be208dc1191ba251da03ac04d00aa25c416d807502360cac12481d518c20d7c13e81fb023d09f61248113019e1eca0eac24900aa01d408d832b05b607540b69451233237ec0fdc0ef248e526a0eac05500ea149408dc07503aa013402a897105b6047408c81152686493c048809327ba09f45fd811b0eda15ac1f992710b5a07ec1ea816f07d214443d9819e87e7015408e811505b6493c9ee827d17f6024c048897107ba0f5c23a92af07d222b40fd427d949a507c8e7411b97f6101a03ac04d00aa25c416d824902362594739827d00ea31840b683f312c61ec4a22835f24b628e468b8301283d0fce1ee83d7121603bc50a427d9ce62594124897105b626346eb816d28a217dc30086030d3e1c5413e890b0e222b2c246411b80aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fe5e38b8106e62dbc5cb838704d2241413f8fa685df09240b68a4d0e9230a408a8dfc818b013417f8055178600341d882db05de2f243eb8557068e169406283eb02da0dfc2a3871721de264c251869a818b0d1c321804d05de2f245e182ff178e1f2c02a82db16de2e5c0628269123e245c472914d0b3e376454a808f177516963218bc70f9625c41888a950b3e238448d80c506fe241492386ed164d167e3e591c91779128e17d89610ec23502218c16d0eb229221a3c04d05de25a45e442ef809a0bfc02a800d05b60bbc5e18431068e05b41bf8a49152a151c1de9437174d0d1e428834688630ec44b881150122024c3ac851127022a52177c04d17860bfc5e387cb00aa00341d8897105b60c4454a823b2272238448d8bb70ca610c45df80c506fe0bba062cbc710a203145cb4431978e194c99842ff80aa25c421882ff0d761c5217fc04d17862edc3ed82db16de0bfc2a18bbf0946250c2128b97145a3f5c4538267109a376217fc04d17860bfc5db87db05b62dbc4ff954b172e2eec13489431bb22efc42585d5114a108c5164431809a2f0c02a82ff17021f6c00683b112e20b6c1dd8bbd08621aec2a784730f6e1c2c2cf8bbe886301344b8800d07622f0c02a82ff17022f241e28a95177a0eec0da83e90fb6092416d87530862150c5df859f07063f5ca288a4d147203b43bd459f97022dbc5cb89e91e5e2f0442d88bf041910c600683b1009a2f0c02a82ff17022f241e28a950fb61d4c1dd81b507d20b6c12489ff1a520a3a17fc2ff0dd22f2217fc971176e00341d8866d152a08ec1c287db05b62dbc3e283bd174e0fa421886bb0cbe153c23987470e16241417f4431801a25c41d8866d152a1f145db823b0fb60b6c5b784310a862efc3f784a3a2ba2eea218c971176e00341d8866d152a08ec1c287db05b62dbc482874f0e161c2417fcbbf087a1fbc2184055809a2f0c5de852f176d013600682db00aa0bfc35d86bd0b4a167c42484a3009a1d8c2018b8d07662ec2026c84907621e342b58e2516ee0134367c819256d167e2d282ff0d7a1aec3218055049200341d8897105b6544c251859f011e05743ac90c710a2100c5bb8c0b174222dc5f6459f8762237c2cf885106ea2ecc2e9c2f91b91167e1208e250ad61b3a17fc055001a0ec425185a5108221242cf8055108221242d284a3049200341d882db05fe174c1f5816d171a0ecc5d892a1036a18343a480ed022a32ec95c48df97aa532c5518c0b0cb208e41ba87cd0ca61bec82948b784d2059c4dc8dd88b3f174c2cf484192d2128a2d2c0550a4b16942928bd50a66302a292c52f0a622f62251c055001a0a7429284a307ea1db4120837507ee21bc48d81490ca61ca2251c055001a0b6c42084a310930dbc1ba8b9090830154124800d076225c416d875902ba270c863885108062ddc606804d076e2ec40da87c798524bda292c055001a14941fa876d0a6a05223b6caa70786304a38cc3b527cd1496290800d076225c43b6831184921d640ae89c3033901564b880550d7614941ca86e91a0e0c443a18dcd088d149602a86bb001a25c438c83f5023a21244208249070a1f1c1b48e250a4a4bfc2a1816f228e38f408a85ba909305243ed85290a5e0d7c385847329751c6602a86bb0fb600341d8897105b61c6433684a306de0c445c9870d076e11cc5bf466d8eb219b23a8c52f152d015602a81ff92e207fa17fc08f001a0ec416d82ff0ba60c461b7836916f90bfe1d88b8d07662ec48c789e9062101563ed800d12e20b6c17f83f502921d4408e80550a8614941b487c710832e4c3fbc3c3151d1f1e3e38aa9174a0ed48f782f917691f1e1e183b71526383c54845258482149202ac05506c20da43a7870d285501561fa82410fa6128c7129129070a21cc3a788e50e1601523a8c00d07ea1f6c290852906be1c2c3a783850ea10bfe12483b10ea61c6433684a306c20dbc1b48b9316fa0edc8f7945102da2dfc17f815b1aa519b61c2815d138652e2251c3b1094630345fc8b931c4a3c441dd856b0cda285a251c3c1171a128c5c347198762148438c876d8ea21d323a9c249023204546fc47518ea20f04606852f17f11d465c6852f170d1d365ed83c117051c663ac815d2acd1c561ca87411c7a111a367c3b10f1a1d8ca628bb28cff100c605463b88462c4a2e9c5d31c4907fe3ed81fe8c2717f435f45d38ad614ee3eb853a8ba32a7c54694751521167e5c683bf154514ee94e878c8a4b1f4c8948e2510e6239402a443584ce25846ec843196262eea1fad44118190fce1db8bb086bf2a7c1e18c0082c30d7ca648cf9023e07f43a480ed02b305640b0803286bf031c06681e5082230a2181c7df06050a763e687c718250a3e7448f511f7d07561f48d7b0412167c2068b7482eb0914068811e82e74c9c0688cf882932f6c1e18a96823b0f041df8aa880ab15ac1d892ff13ae52ec8e48f39155101361f58d7b04d22e82006c04d00aa2bac08e814902ea2bf40ea86430492101c576817315f24cbc2a08af315ea0a3c1b58ae707d65144006934719190a3e37f87cd07e23054791426d94022bca0eac05502ea2bf408e804d0492101c576817315f24cbc2a094f903aa32f20bac05515da51e457c835f02e70154a678aea8293015457583610292190c35d86bd02ea2bf43e6861310de) (ReplayFast.packedGroup 6 0xfc0218ec88e9b33dc2554435886a12aa395d01f1cfe3dd2393d09f20ce110c83c454b8a962b843298a868e4b260c25f47158ca219345964713923a1fb49c54705843607f2239c7db08e5149e3828724885f0c8c21740278a4e009a2b1c4f10ac51c4605289e084d700ac13546fb848623ca361c0c71a211ade30e86908cbb00ac4e144bd81da1972126c24d0979023e36e808e8d0b1b54361467987da20e2336c16d149118ee3ec89f28bf7011c98245d3893a1ada2e8c553093217e423f80290bf6138a1a8c26706a10f961ff9284824b0f9409245898b12366a2d5c3ff0cf1169612194f48b43472c40e459f8056261a29dc76d178d0d7e1af8bbe89fb120c65b44fba00240321fac3f51e3a13ac7fb4435929a1292136c97104d910c605689ee880f0dfc88f43f589d213dc79043ef9b1a12921ddc2a310a62db21b9c3bb06e60dc44248b4a86e72c841b98c5e87772c244248c2c877340347fa849120110db609c823485df34f48a382ef03ad0d1e32f89ec862300ac48a4303805206f46c842ff960e29fc59d921d163d0b6e58483c116990a7616d829c85df263c4be8975130a250c4c442db962a0f0c1da8b1c853b2a2c53d8a7c845f1f34117427fa0863dd475482e52055027e04f8818841b0834755426f87de146a136c5fd0d0909a65578c2b078630e2106d0451eee306c81641fb87822bfa0eac5fd058105d638982c082e70e54267411d823a2e4c3fb8b8082c70eec6c9411d823a1df45e441618992092451c88390505052e1fa8bc282372f542018bb6818b0dcc4248bc6811f0e6c1834055816611ea026c871061900b651c8282801b0b6c00683b1009a2bac047824900aa05b457f87d7018a29e41da83bf15d22b943b182f92866174c137837f239e07043008afd080e50dc0fd924d15ee1e3457a8847218e15ac4598141005a2bca062c3eb076225c421882ef15ca06d4a39408f809a2bac0068ae700aa2bfc3eb808f15f24ccc997947913e616ac290854115fa2bcc57b8a7915ea1f341b58239041a51f41fb408f809a0034575805515fe2b9c0478a79077e2b943748afd06d61f4c894887311ca09b2047c04d001a2bac02a8aff15ce0b6c57183b1011e2bc40628ae507660d8c5749129231e27a44398aef02962bda062c97102ba1d6418889c71386469c2908af706c238942b5856f02e62bba02ac249076225c41e083c3076e2b9453c8ae902ba0fa40da89c30f8d013600683b112e20b6c0269333265e1f7ca3c856b0a42150402a8b6f176e2f1c5de8bbf0ca6046c0628a9502c22f244f98bc1098a058c5c08373028e13f20b1c04d265e01545de8bb702c22f249388bb9081a15045df87df13e62f0426294790a420b6c5b78bc70ca6046c17e830309ba4de482b416180aa25c400683b1009a4ccc99787df28f2148416d8b6f177a15045df8bb7178e194c08d80c5152a1bfc1e287c1077a2e043918ba706fe245c6c3914d0869046e5e386ff10a22e5c134836d26121f0442d8bc9117e27cc1068bc080ab013499785410a424ccc2b594790fbe00341d8897100aa03140b089f324e2046c424816302ea1f3432981d5077e08e49698b8883ab2a7454f8aa1153213142068729116213ea0bac9d11721058e54b83bf1705046e026816124e21f7c4f98971001a0ec4999932f00aa03142a0947905b60bf418184dd26f2544c2e994eb2976046c1ba8bb282370dfc0b683eb0492058ca71947702362ca46144163953e2a8454c84c5081a3fda0b0c971001a0ec40269333265e015406285410a4251e414e876d06be05241ba86ff0ca61cac48f8921117e21d41fb820b04724dec283863b153503161f582ef02c6079467c4055809a4cbc2a0852128f21f7c00683b112e20b6c42880c5290601543a6838702c2430ca4d8163849204640488093031e09aa0b0c2db009a51e499785210a8221443ef90e102c6194c1c3900a80ab013416d800d0fbe4cbca3c85210a82214406292af29064ccc12483b112e21d6402a93790c8605840ea8710818b03144f981630f9a05d411c83f710de22ec48d827f0ca6059c5cf872a84ff2f3c5cc8bd1041a2f4a0baca8d15222a5c54f87011bc5058e5bc8bf717fe2e8c602826923f60832062c29d0eda0d7c0a486ff0ca61cac48b892110aa21d42e8823907ed01560269333049200341d889710eb21e9c0b0404d801a01345e182ff018a2e0437987d704fe0d1c1f5805502c62a541dc8ba70ec616820b1c3eb0fae0b6c5b7800d076225c404782ef22762eec1128977036a2f040ba8163174d01561a3804d00aa0bfc5e18bc7018a1bcc5c083730a762a545db865309462ef229dc3eb05b62dbc00683b112e2023c1778bbb036e06d45e08ba72b3a2ee42d6853a868f0b6c006804d00aa0bfc5e18bc70f9603143798b8106e62dbc1d88b9704d20d1c42388e11bb22eec0478a950772307c5d389e917810d1e380891b0e4d09fe16d800d009a015417f8bc3178e1f2c06286f30fae2e041b983b112e238f413f83470c861aec2cf8a9504760ee45d387630cb21e3437d856b2355167e17789772302077467c434785b6013402a82ff018a09fc5e38b8106e600344b88bb70ca640441a38a950b3e3e5c147831706923f9a2cfc119031a4cb2251c7cb204a28021a3ce3d07620bbc62181b7036a460485981e1213d)) (q (ReplayFast.packedGroup 6 0xd40d690af07b645ec64e81a102ba068c202918906be3e040ad824305ba27bc1988ceb199a0ac41fc83d6880b2d745fd8280834706b412181a302d6068401a802b12150fe69b48709003d0abe5758ae715ca232c574428195f2100c57541ad81f210147c083db034210748cc82dd066206b419b83d507ba1f5437382ae835b03e42028f8107b6107416e8331034246640b792a328aa42c41248905231200d410f808d22f60eac14089ef10a61fcc3ea829d023e09240d0814122f634f41fc80ab0ad206b2140c0f9080a10747c083db05ba0cc41248280883b00d41734405806a0234173919902da05bc57c8afd15f62bac5738af506d614ac9d54281845a047a13ec3370de508b61ed81a1099202a41248d3c806b03e413e954b034200d40ae824312e2056c4cc917b215e09f4116808d0f9e48bc140403584fa03e4aa5800d011a10141d88af915fa298c5758aed0a6a00d2202c40501f202348bd8af9083a29e2202c27d01f2552c202427d8a4603e413e47cf8342057404683db043e45ec64e8b5d215e03e44f882dd17f60afc74c90111ece3e9c809861500721a5e315805d27c5148e16e86a307b6101416c82bf2a2a148a2c4caf915fa2bac5768535299d148e11680f9011a201457c8afd15d62bb46fb9453108a3e1468193971fa20dc48b3907a883b003494e896d075a1f5c5748efd15fd101616e82c901f2023466b911f100908b60d083db001a132407c821f045a3e048c4840506be27ca202c7db23123e040068de110a627ca116c1a112e2023411690af0486057469e80cb05032fec5778af915d61014579422d801a068496680ab07b6132407c808d22f6335c94e82dd12da1a8c3eb82d90f720eb414e89bd25b232f45ae8b3b163e382c8e041ad96762cf453f81ad167103e607c822d05ce46640b78249043e0f6c8bd8a050f9e12fa116c22d07b6092408f822d2332068414082ef83ea00ac4e04281845a24148cc816f14420924140945501f2190c04682ef0192107426a8b3316762cf453f8b310d2e162227fcb49168a148c5a1422d81f20b9a10fc21f045a068a07cc9710502068416f86bb01f23f5c515827705b903e604683db0502038435d800d09fe03e43f984bf15f22b9c57a8a6315da499457844ff8cbe270c07c40e18d760b7c4b889e901c1132612c804f01524dac20884fe850319ac1ed808d0d760a0416e82d923a6188c4248a0f1a361322507c6bb0d7a0b7c69c871721ca37dc2ae89bc9093474c31187f309931354576428193f60a021edc21d23250a06140808d15f22bf45758aed15ce14d41b5900681c30d1c507408d90920b7c04691891ce603841afc1a122f642bc121815d03461dcc425940e81c30b7404681a1109239cc16480e123123e0416f917b09920b9ca2a8905233242c4429816f075e1f541ed80eb29d6532c294835e89930b7404681a1109239cc164826723123e048bd87db1a121edc38590b1075e28b42648a45866e0f52264cd090e16038407594cb0a5e14a45f8408d83420b7400e884905be45eca4d82670c6a471c0b084c905ce1984515801700f209dc0468a2d217a1352516cbb717aa2e645e8836927ae239a515c7db2a1a214c8f7854f1b51242e48582e6941f198432f89be81f303e40068a0513dd03e616e82e701f21aec16c47cf8c6634ba0d6c7cf0359281631094709093212429280e09093526c31091d2818b21240628b80897b12f469e42b185620b62501c6ad219203f4a6d49c795f2271c57d4a018db20f3a4ffc1f501b51a9e35689fc81c303846b182970d4d27f607e82d893f70b2416e49f385b20b724f8c2c9192506fe0df82c093df0b7417380f105b127a633e8681088d278e1b6830c93c30e840e149d7a0163a5c14c8f648d4f0a5475f42afa3123e043a787b70e121c1ca0782af0d4d274605489cd859a52424e3caf314f2547c57849c38fe6503c04649bf8e761cbc4df46d18da21dfc4ee49bf88be20644ee49b986da0c2a1e2c4cb0b062b721e0c3c118ba0f1455a474d8e9a31d216fc3ed05bb0b7c16e48b38e1a22ca4dbce67136e13d450749b79cce291c4f1476f8e7e20643b749afa31a432a4d4c763038522ce30888b28ab312ac252855915ad268662d864f18b126765b18b6487830f041df8ac88e9b3894629416582ca1d324cacd490949263e7ed831b1e4d26364ca8fbc93131afc8ae949c930b0edc58c497fa12a3ee41468f8e87cf0f9c56a49758c0246b435348b39166117a4b6c2dd24920b9a3b7c76f19b50b7e00682de92d33f7c830905105ee3f3a4b3ccb5219525966b682348e0b088c382494d83e6079c11a49438f021b620f7c1ef03c608d248bc7b119cd0db609a836c91e71f743ec86f291bf1f745f5484b8bee180c9ad47158e2a212a45bcaed17b2193c5eb48b384f216a2458c61925220982438ce150c123fe2437d4ab0daa04e409a8dbd060d11fe33d847e90b7007c2d94855a8ca206233dc67b19c5137e2a984de8fef155409f46aba0ba1fdc842434d8d560d3416b48538f6e27123a9c0470ea51c56329871518c9212e38a8b2a908f05245db484187d6347a41cd0391e0a073479e481da5e213f217cc2f91a151fde2448f068fdb3c2c0e68f468fa7489c16047c78c0217e43048a448efb2c6459083b716991db630085f90ccd1d660208dc68ea7) (ReplayFast.packedGroup 6 0x2c44f049db93b6100c4d04a558e2a0efc2a544778c9a11da524ca55023d268638a89a093b7296452489da94b3194c3278c8494ab03c416e499d88062672529cafd0f1e2bb24a0cbc7154e2fa44a08c0a949f2f845f48bcb17ce4c845ee457995fa2be429a852a863315e47af83191ee111c60de847094972f2c5e9857b17b529263288c86948f2bfc2c58af88baf1f142eb457195ee2be42b88afe925324a45e18823154504fe4b88033027e0352518c5fd05c128b65758ae714f22bfc3c48afc94574f2c079421f843e0f62083c0e7020d28867378f2b05323c4a148c2911f21275e4eb89b71d760a5c73c49b785360a547c841af835e3b0414b8e7c8fbb0b646048a3c8cfb15bc2c38ca8827f269409f4577888615da29fc521136d0ac63ee853e81eb03d415842d58cfa0b524f3c25b1861209e14989e69037063c6fd4237846e206a122c245104d232612488c88aef0a6464444a3809e28c21e2c53109450a8615083c50aed283e2c58bf4941302649b2918b0551281673482991e0d20e64d282028ecb273416041d183a220e2182c13126ee1d941824247848e09aa4b3d3e101b64a8418645c792ce1a9a26ec6df09ba138c0bc82cf0b8d27f6a318b8085ab0b54a2449f185a60b8a4edccb10806319225ec7a10979272e3d88a3c8d530db418244bba18a12ec354843c92fb01b4a9a44c1807a010c76841d183a2130200ec01d12f907ae0f581df0afd270e09d803293830d2c1cd82c0931f23bc25f498598ee193c63c498193b607f24b4c7d924211c3e38792d883a307440e98eca8af3263c19183171e3515d62ba8ab918ce15e463545758aea31cc2be8abc8aeb15d42c78ac092cb09dc1c347d38bb21f4a4a5c3492769250e121877b13bd16766138c2b076a2aba17fc2ff16610f9e504859d07cd24ce28484e0924b089410e81fc9217528c485844d08a63ac2485d05d089e3aea18cc3191e2d23be07b89ca87670ecc559472b86da12ba17bc72b05ee39fc4b448cb93020e1a409c1ed03c208d2402c62b27c51d9636e92f2874708d41d189b88ddf0a64752468d8d1a16442c78b4c8d1b2a2c2c68a808b6b3ddc73f902087cf28241f38ace8b4f29ac872838682eb05bc28d87a102e9167656785750b1e2b6a2bbcadf0aee2b6a2afcb5508062c920bac7a90f6205d2193c327061205a40ce45158276157a17bcf951eb63e2417b8f6089f7010476844bd8f521ec43da817481a74bc43f986a6818b031406944738ef6469a117c5b50d1906be14a829b1f31009e0d780270fb600d42a185a7045d0fe633a84c8835f009c01a866105be1cd42a185210cbe3f5c4b886bb11de1a6c2398765293606ba1f6c6bb08e50ee643182dc8657017431584fa856f19dc33a8fc8804f00340138cd712da447c3ef8812845f39cc5764209993e14b464b414992864192069caeb15fa0dc4572409f8b0a2a5a046cb1f167e2c3c5a0878914fd01ee55c822f1899009e25e86bd01a624cc35d800d00f6009c0468bfb07d61b3a013cb8517d229b45f08bb9004e2f7a03dc6bb0a2a034c35e9231013e1674499824b23060fe40bf86bb097a25c465a82df05ba01ec8659574813f1aec069893304961af491883f9097a0574006809f061e00341dc956907da0fac1f482090656343430482b70dde0524588840d12090fe635e86bb26fe0ee43bf881907f1027e05c80db241a057404f956887f34dfca2883f8897b034c98b86f30d76034c40288cb097a1452482cb9d17ee0dac5de44bd894a1af48c1824b120a12f2402c0d3255e120c35e92312306092c499800d0d62378424e9353119605fc40287a7061e08241958d690142187c580882f279223f467890fd19b924160af9223231a292c67544bd894a02d425e48cb81a61af498b86bb26fe0ee2429c9250d1d207e2c28e248293003435881491f8e3d94a5a900c8a2b0b7428a82d8900b39b4208c01b2645034e31089bb2936201203dca4b02ae057c03d896505b1032e06980cb08211fe60bf87a7911a4b32385c131125d1bbe40f8bca8a7f1c2c29f45a7a53a45743d387f919bd12f69ee87df0c421bbc83285a7129618cc250951729b10236a3b84830fbe003406d90e1011a12f465a86a113fa0b720d7cae715fe2ba45798af7035e2bd2428c00d12d9212632c87cf92e21e7e34e869f003d07ee57281fb15d51c263a080348c9719dc26443c183ee4962134c3c104d117b69b58d75102d16d6878841485b70b6c590456996422d3497989848a572baca678af88a4710542f68c828a27148401a44fba336195a264c61d220e099225ed47722a602321fccd590d350ee640c9568843f34dc2da414989060524a3b81f707710526046864b28ed05169b88260811b13ec7fa4035829200d40d0808d240500d616e8145006a03e41734149843e00d417391fd07b645ec01a824b149a0524116c8511d1d052610f814505ce0f6c0d0917b12e200d498783f92a9e53fc6cb879f045a1ee445b8bb702923fba046c3db12e200d404683f8883b0cdc8ba44058ca2303a0a2c97102890fe6ab18e0905cd0d7e1a8802c8663144c680421faac600d20d6c1f701b5051616e917b043e00d412583db046a05ac526950d035a0b6411685e5028906b63d1918283470b7407cc7df2491023612484bc80a7014c3d94035806a0b9c10f808d01f2))) (q (q (ReplayFast.packedGroup 6 0xc320cdc00d080a1504335931712d24b142e3805580aa1aac527412f80aa44da06ec0dd2739022600680170332060c2a3808906de1014335822d2015022608a933f04ae02442dd8089050a1fcc301863d011a147a044d33f04ae0924877808906da23244de40dd995a2612069c9af01a5033e9a58016811b09242dd85ae81132eac8774077847616142c18aa8802f022403b8017001a1be4a4d8aec80ef022400b800d0df25054a854017915e02249b581130492005c0bf85c900ee27eca534077849222bc044936b0226005c09680a9009e0a6c0c880771326150c5598e61045a53fa03bc8af022602249b58017194601dc05489cd26d61cc439e80cf0d8d01de4578113049202249b58017025a02a4027829b147e328c0c88ab30a8e023408980a9139a01dc67d94f929fe39cc14e8d87045901de72f92c9218a17dc21b4017915e022405489cd04b2044c1248947002e066c3b5807719be1d04559407782de05ac0b4936b0152346c6bf850f00ee10cc09785c70c0646348cf931f223a1f4c2a387d50b71005e457808901522734089936b141a03744a3800d282a337c00b85410a1a06f43f08227819e089a0dec947115e0034a0a8cdf002e14242868541011202a44e6811326d6283406e955706c214841248277037a1b9437683a5078a33b486283e71d162c8c57c443381524e1c9618601087509de4a388af001a505466f80170a12143404480a9139a044c9b58a0d04ee1b9437683a509420f164d98433237d0e963c2877f044d09de4a388af001a505466f80170a1a022405489cd02264dac50680dd2aae09240dec3a11195005e457808901522734089936b141a03744a3800d282a337c29082490a8e023466f9557015233eca7c811d218e365421b843d025e005c90a8a2d2b262f245548c11182608e465c40dda6d61ce43a58cd1019f0e942f6408da56618eca428cb50379022600680cf0a8a19ac4578113019e1504124808902fe013c06e82df256617c4446812d0a8a14840468cdf003a00cca5382dd04ee0f12046c089115e044c16f8249019e05fc02780dd2566223409681910a8a1504290800d25924e0c2ff85e300661e8c16e89ef073e09dc21c89d7011910e61168cf2878b2e645db8bd9152e1e245ed41bd897610e2044c0cf0a8a22bc1e281bd103623c466f801d0ed6337c124819b02d6431c006810105ba310415f85570d0e3654a0780888aaf0b7c4b487d90aae1dfc4e248f18a82044c2f8c39f05b906f612483c5218e0b7c06785450a8222bc0898521001a0614506888d05ba0e7c0de94850be249cc66f88f1011a1a1c74e8d95050923c616f87d90c76155c4d489c4837b0f140678249115e4acc2a0811305ba0e7c4a38cdf108e1514241800d02020ccc20281bc88db2d445ac8b5726422d3a1e2c0cf0a8a092400683c528a22fec202900a878b033c45783c524e617c4a4282df0a8a1504089824906c20614506888d11e6104c3799211087a18ec8ba8cdf03864764437834917064ae458f8a7f166a08a459c43c5819e151412492b30de5033e06787411566033a172c00d28290a6e12b8079006508ee6068591154507068148ea71ee60b9481f41b99d863e6c83e82e52145033e4578249019e0b7c1e282dd038205b4a2891ef1fae09dc0dc41c1878a0a6c16e88af0a86044c1cf82df019e1484124823b02fe128c37481c1108e398466f423b873e46ec40d823b19be4644a758a5285370b7c457811304920a6c0bf833709450a6e1e28543019e22bc290846c8477206c00682bf01a60e7c0eb8cdf0ed61a1c11d900d1d7a0a6c84c481ba4e64b242ff876a88db0ec408982dd057e0e7c0eb876b24e6337c52943c585be033c457811304920034a738547009e05fc25181571036328c44683c513261c5ca1b85a100f2070c2368aae878b033c29083c513ae28b21e2c8af05be033c12494e702fe044c25185570fe6398455c41c181d632f457641b9911a013c4f340cf8e8a251c06781b906fe0b7406981c106520f1442391d929d50f163778aec8383003466f9515080a4ae44e341b9819e251c0c88361001a06e42028bd9078a2a5a0dcc3611fe653e452a8b81170e2e344788b8e819f22bc0c282df0492223419982dd07620b7c61481a706c2044c05c8521001a06e41ea80170036033c0e089411251251eabc88ae9283251c6c183e6925325046318928847729fc59e8b33167608ec90749fd93fa2e1c5c68a8f23d22e0255cccdf13ae2bb2557c9d7155d2ace006866a8d5f1abca3840b3816611f242cc7410cd506be0d78858955f2bcc5788af914f22bec202951e86df264c7eb854686cb0dbc1b28b968aaf00342ab89ee882717dc2094a8b9882046a0dcc2bf03ae06e23a6ccbf0e990f165e783c517a922be1248a48869f0b441a743a181620e8445789b8950f12f428f46efa0761bbc7b84a558646295479f4a81a572117253ec323238929ee6258ab494b353ac8d0884694a7275c6b849cb9396447a4a7cabf129d22de08a8c348f1f12ec05a80d28c832cec52c8c86880b294c45b878f0809156e1ea82dd08e20afc0eb40558ab601520dcc1b9070d0e7e68d82d90d4e52821cec39f1dd106f6823902f2046190475641b987aa0e740dc81bd073235549414a5b85f623223eec079086e528430082bb0fb9037616f80dc93c3) (ReplayFast.packedGroup 6 0x30d452688ad0f1e0d04696934b14ae0c9202ac2bf05b9007600b807902ba01eca5c80551bea00744bc94c880f7005c03c866d02ba09240068361070a22bc06680d1018e49cc04380b70fe614840c2807b0056044c61482dd142a32940d881b7134a171c8a9809f0d0a41b43ee8541257202242af908d210a417479f9095081a282a04fc7f30b8e14841b0868520da1f742a08a80810f092403c801702ba19b41c288af01a249cc06380cd061e00340808cdf00f600ac32e89df0a42044c6148ca5036e2a2c9068687149606e203dc017011a22ba03cc0170492027c03c805502b6055404380d280ab005c8d381a100aa181c2874079813e005c124807902b605540be807b01a70694a0c8a5080f30d8404f8017049222bc06680d1018e02dc0c280d300561d14379920d0a8e044c61489a7142a06c403c8e3102f24ae414e40d38492005c45780cd013e031c06980b6813f005c12488af019a03449398cdf013e0074064c155010d007600e8054813f005c45780c701a2033404f815505de26d488681910e9200ac4a1409f813e22bc00b8249030a1d14379920d0a8e03240158113134e02d4a5340d3830a393a064ce4f002d02de4ef932b131502d64b282dc816307e418888128113276c044845c813f005c124819d0cba5324046c6c305b9021e177807b894644341884055802e092420f4053811e1fda00bc2df002e0924006805305ba0afc07881d700f6024404982330eda19ac02a818d0f4a1ecc6bb86210e5e1cec3749471037d015616e805300f6005c07882bf03ae00343358233056655b497882491a0247f49a180930122556c8e180551aee067c11181190c421cbc39d866728e20b0416c82ad016a129427e840f0b620f9c9e591710f0240e202ac053001a015203dc053002e003401a80558e8619aa029c05326960924029809105ba03c4049801700aa0afc0eb8d77010e0c3c046817b0f4a1c442dd8a2708e202c486580c914ae53ac03d91fd0dd20cdc04f860f126a16d203dc01700a602340bd82dd01e20924048809300aa0afc0eb8d77144e432c0648a570e221e9405884710b760504043830f00f60bf426e8aab066e0cbc92d87a121a63d1477782f680f7295c620862d094a01ea046c2dd010e0924029809101e2024c00b8055057e075c6bb8029001a067c4e4816f0f1e34b408c808d23fa3e048c486e9279a02dc37c89751322027c2b284ab08f102de15f81d70b5203d44f6408d9a5a295c62093cd011a03740cd8c7718f2311c6388ffb1ed63c9445a8526810f0924029809105ba03c4049801700aa0afc0eb8d770f66067c111816f02da1e3c6968a57016e47f48c4827f10de07641348161010d02de00b8249033e05b40b7802917f6104c9e6940f011a527c59a409f8b6602dc2dc408d87ea1a2a03dcc5118de15d403d405580a6005c0c08055011a0dfc16e82bf01e219e40eb847101a6032404f41a79a8a0b62046c05305ba015400b808d013f4d2c52b408d857e075c0c0867908e203c400b80c92196463428a85a7073d01560298119001a014c04f838506fe060416e86790126024415f81d7037611c40698bcf002e03c4064808d160a53ac1b0833300aa553c98785df1b2a16dc3d191ad13de4d2c4ca405585da3d1402a9042811b0604124808d1346180c36b93f4813f069c00b91fd06c2027a0d3c05303020b7433c82bf03ae11c40d3801729d62f3c379954f152e2e0c5ec91e117a9032696585f71a5a4b2ca0c86010c0602340ba4053802e00d41248a492af2014c19a801712160324015824900a629241c28361001a4cac0ce91811b020b74147954f03821a1c1268e9d04ee2c7a147cf4508ba1bbc14794eb108e1be46da40c98666014e00b8249077e00ac17f83a500a249cc0648052874b0bfc00b8249023e398492842ff802e242c4578249076622bc1df802b06c2005c124819d230205a40b68d81070e47f417f86ef14b204743ae83a4877f005c1248a49077e242c0289273259203242ff805393be044c02943bf849229241ea83dd0ec60ecc1d2c0172a9e09241b0819d230205b41c387d50ee60e921d9c113147d0e9695c82ec856705bc046929882c30584425877283b3088c1ee83d503b21b9c9b482590e0e0acc6bb436d8cd608cc39786210e762774a388ce484ff35bc1764277966a29fc59e8b41167e145c598426984d2468413b409f97aa3ea404f8bce8383005c124819d02da0e1c187932b1afe05a48c0810115da2f3c1998329279a29640e0827f09d62882193c6e1064d0bb6a7e8f9c853b2bbc5798ae715f2344c57e42778b3a29ec1df83b28477198c95b41bda54e3df20cdc46d1669033e8068edd084e3d9202ac0551342207c32040898e2a276c4ce40558a9629fc563864f1589005e00b8115019e005c049809112e2144416f8c35023201542a2818f0332148412482dd01121cf40cd82ed1192129489b8a2a8337066c37186eb06721844395419b93fa1aa44a740898126024423a86e90ab5015600b80890a8200342028093012204544b882dd05be30d408c866b031e06640cd824d00aa11d49a586f31b2a4ac419c91ad149e296c2524055801a10142a0866b262e25a496280548337005c0448093012204544b8851105ba092416f81830b7630d408c818f0332066c23a86f306720db44f086d51396)) (q (ReplayFast.packedGroup 6 0x461418142ad84860fa40da82ff02aa056c12581f7015202b45118034849725c42e2899883ef057417f81b512e207e41a08311060a092c0fb81f902b605740aa81b507d2090c4b88863055a26044cc4305836a0c141d3434182b6055417f81b507d2090c00b89711fae42bc5268a3910c623bc664924f23124bca188c31121620eaa188c54f23110bfe4b881170fb6214439a83ec85ef14fc5ef42ef862e39fa176c00900ae0aa415f828285cb1f341ba905285c71f6c924411f843a08ac08f42d594ae4b2c48542b3843a492a14ec02900320ab451e428f85325514495428b839a020a13fc66b23a6009a12bc37f235909369f781c523fd062e0c5824c827f01b412b8049023206340c0819318fa04fc4e1823484ef186414c91050896172a137c6190b96504a134c6190532112c063c05f018d093600b87f88497005c17042498d76263a04ac0170129053627b844f0299045608a8a328187026441e880311fa3bc406183bd0d21084602493fd21d2236c3de4179870e2aac8998178840f1e8446541e38c421d040dc956883b30b0436392bd040d070695e86f5040e1b4c13741bf81360d0c94d92888377184483841b98f0a1dfc40c8a00834f017414580c68123024461741458c3a05120d2c9710036008c9f089d4833b1d8ca11419b8c220b8a0c2d2e505aa0b020b3c7451bb905869b2929b0d21047e025819e822708940da81a681eb05ec37d4093840a024c0414089a2364c7c9714083953a02245518113153a0224551811f154a2a5c3ef80f5010614cc0b08a9b02ce2a64ab192310a82166c54f8aa10dfe10942628503117a1afc44a864308ad059e54e80891546047c5528a97081a120c0b08a9b01ea558c2a08a9f084a33d47588d2d209505860b381611531059e54e80891546047c552824b0bca150454f86ff0fbe48c42b58a970a66020c50e92b315422aa426287c10d7e190c391891f117e21a41084161953a0224551811f154a092c2f28541153e1bfc54b8533152a020c07a8a9d023e2a940448aa30fbe2a5c0b0840d049617942a08a9f002e297c11e88cd021a2a3410992f10846224422a4161881a202c449928b08b1047e3588117802e0b9a089d201154d044623b895281eb005c0898a5e81131d4454a80891522005c52f823f02222aa42eb88e910ea239c53c4089802e297c11f81111552175c47488750b9a045c553870d01ea022208bca95002e297c11f81111552175c4748875188a29e2088ca95022e29e449f840311ba0dd44638111154d045e53c8a91152a0da42014111a3de020c68387630ec22a745498aa10dbe15b449b8a6b153d03d654a801714be2aa408e89491bce2a4a041c0f5154e2a5c04185350a5a2a8c9808a9e8107044455286a3151a1a8454d800d14be03d45538a97022e2a8c9808a9f0dfe109452188a1114e22ec40885070416020c8ac411782222a943508a9b001a297c07a8aa7152e1f2c04184cc822303d45538a970d2a1ec4a33890f11ca229400b8a5f02224c844418a9f08464b649dc85210d722a8a07ac0f524022a8a089ca970107020c53c40f592aa173407a8117154a1e7c0894117802e297c11f8a970f461a543d88955023e045c54e852f1892190c3a78543133e2a7c4128a9a823f005c52f823f152e1a541b08a95081229e208bc5cd01ea044e03b8a9c81eb005c52f8a970d2a044c55280f51b15044e08987cf1551044e00b8a5f0d422a6c07386a3151a08fc54b86950f8a36bc3f784230baa2a7a088ca9b0d5a2a34072811302222a8a089c6ad151a1a8455286950f624c0454b8a9f0a5a519c32688431212099c48d895706c2447c54881671529044654d86a1154a1a5411f8861152d03d63288a7881e34b943b240ef8ea61d62076d10f1e85034685080d1289641a2069d0b70211034624984911e1d033e27c8491068903368128f3881930b041a58a28818f00e49d040b78036008c04a40b194722e5204fc6811a89024e0498ecd0fd9024e7948ee7039e4102048cc23187630f42588c18811b112c77a40899546533c54a4087971a2e045c289f5172501e633f8bc680a74e045e4401d8c5609d200bc2df002e092402980cd003a0574064401d810e005c02980c7019a01e400e802b022e265a00ec053002e078c00e81111869007600b8053010e007406380cd001a25cc4cb408780a6007400b8249001a437c044808d031a0554177910d094600ac043408d811201e600b8053018e033412480790056045c4ef408985ca007203cc017011a014e00e801704920034080897304661db4335920101120244049934312ee027c02980b10f4a22b45268d77198e55b48e18097076202dc18792f707a60b7431089ed0e7651c436c89ef1a6220740678e9f00f102de00b8089003a00344b989770122027c02980b10f4a0db466340b1802e092411580ed0ef6067a029c017001a00744b9808912ee024c3358249031a060486f8383198e349411a8679187e24543579313099e1754029409f802e003400e8973011225dc45b4089801a00744b980170492532408f8cf90e9203b4043941508e5021e00b80ed01de1dec928407b8de2277439d885480f313fc21f401d803a046400e80930122005c124807902f605540588dff03be04543d24079803a024c0488017049209ac1d8811505ba0afc0eb8977199a) (q (ReplayFast.packedGroup 6 0xa447a744b9814a029c23942d99aca0b6216fc2df18f512c616f89e284970b7c12541c185be0702257c2df18f907ae16f81ea83b30b7c0ec41b985be06e208ac2df0229078e16f81e2827f0b7c09f40f185be03c2064c2df01910e8616f83a0869f0b7c1a744a385be2702016c2df0059127e16f881282eb0b7c0ba414985be0522246c2df1949086e16f821a86bf0b7c1af43a385be0e8a245c2df137111fe16f89e888f30b7c4a641ef85be07ba23bc2df0cf505ce16f817288eb0b7c720447385be30d2238c2df138911b616f8cda88d30b7c64e445f85be28e222ec2df1851116e16f863688630b7c218445985be1b1a22bc2df0ab9115616f8a1a888f0b7c3a3443b85be12ba20fc2df12010f8e16f888c873f0b7c40c439d85be1ef21c1c2df11590d1e16f87a486030b7c36c42fd85be1a6a17bc2df0afd0bae16f84e685af0b7c22f42c585be111a160c2df05d504b616f812c85430b7c160423585be08d2106c2d111a9069616f87d70ec21b6208ec06f27d5043e9ee956881db0a848b584cb100232a203bcbcf17a22c345e9407180ee0e0c38680710dce47bc36a89711fae4da42a18d1b073e0b72038c2df00ee01c47eb870d0c6a045c2738db880ef08348f786d513ba0b7c8f78077041a38c400d813900461b540388163291a0ba40b68fd707061c344b881171a12346c6508de5135a043c61a843b058a2ea40418bb701da2f6a03bd1ef0602083437b85f70c42069408e807683ab012c44d411d841a05b47eb91ef07061c3400b82e7249a1f6c68482cf0f6e06541154077834a18842fc85f7041a01c4018811d08aa3f5c1c1870d002e25c438d82e70fb6342488e854310b6346c03b41a59fae037e16882dc80e306940b68fd723de0e0c386807100620c0468c8de91a0e18e44b8878b0dce267c0ea861101be55ba038c2df041a05b47eb91ef0706005c1eb83d50faa16b412182fd044a01c416b87ab05ee24bc05b945085af0b7c3ea870d12e21edc1a882d7003e1a94512875a85fb0b7c37089b8834b47bc36a820d002e06943868017006237a442482e6834b0f5c1ea830b091a1e2c0d242f785be34d438541a584860692106c2df08b21c341c181170fb6115c8f782fb1bce0bf41f1816d1fae005c4b886e90dd617f43db820d1a1206841a3841f00da25f49f5867b0ed20db42d9839d095241b417b809284f309e416e420d822e1d043ed897105fa1bac309407780ee083222cc70d23de379c6d44457865a47ba22ad1ef07060f8c2a2886d11be0c044ee438782ba56b21b6c08300a71c6402941f786da07dc5b0409f85be0b741658259002e06240be82e7046a0e1c2678737013d0e1e00b82e70d7a0b7416582c9070e06243108ad2887b1864402443b85be090c619426b970e2e342c2856d0106281c5c5421185be084212fc24304d509764328867217e20c412f825d0bd2000c1554317862e43fa21cc2df0ede1bca21bd2f105b910d624d953e885b10b4483443385be1b3a212c6590bd90fae16f83ea883f090c26143bf89320efa207c5090a8d1036369935488131dfc3c28350880b14249e643f588a624621f6c50909be00a4aac429388a20a4c90942e5847a1c04172423984724fa21f5cc7d21f50c9e1938f17006e39e21b6c36d14210fa630182fd05090f9e22d878c8793127c9b943bf8ba2221400c801b10e10bfe1df82fe878b0cb471843bfa10a121c82e9383210a122c84a43b3802e036a17fc2ff1e0d062e16f818a837709640dd43af8c2e52ca058c7b501610db62c0867c84571ebc1b6421b843608aa06bc2df01ad043e038810e81df102c07741d592e2099c6bd87d703a90eae02780d5074f07a416f8a2e82cb10d40b243a58c2a148a1d1c621137d0e7e1f588b282931e1c0a4422f8c3608ba1b6c6dd07450cc616f87a6845708ac19842318d421f7c25c84bf2a2e087411880f70bca222c23f850b27790d16015824310710d0e7c88e0d1f0501de0418077141e2fe21a0c24313a90c9e01c80431ce10c462a48468818f0a640634305809254fa046ce69011a3c1a17fc48f21090ae64d5802683a3074404142ad9a361a9ca57839e84672c140b7851b08761ec4a9b41c1a53e46bc22f419f94d607020c2c5830b0e36ea0c0c2e705ba1a8c16c4169942e2cdc60640ad8f861f441e44031815a00c417f81b507d2090c00b8743034205a418292f682d302b4018824305fe1d0c0cf81a12ab608ac31081b507d2005c4b8886f12a2379465086f70ece26fc11990e90d460ae2056c2ff015a3e04aa48116815b0ab40188169030228540da83e90e661cfc1888cc7015a0ebc08b897113a502b60568184862305a400b8243036a0fa4182c0490f790ab636a82ac86070b2c16e42ad848600c40b4801705fe556c1c280b7061105ae2d693e082d30e1417f82430062556c0b4832712a105a617f80312abe05a40b59251070a090caad81b50d0a0ab41d787ab19420a144f942ad822e1cfc16e82cd0d7d07de0fb8b670af62d220fbc56f142500c60aa815b006205f403dc3b9142900c60ad815505fe06d41f48243002e25c41258021062203d403d8fd70e1a493c018874e80f70fa40da83110f4a07dc12182ff02aa056c12580a5215625c4477802101ea0ab4950815d060a0c0c2a7807a86070c0c36a8eae86230bfc01a4305a312) (ReplayFast.packedGroup 6 0xbc703809b19c200ec22285030fca21e4032409b80ce1f9443c88891132001471c802f1c0e005405184431c921d040c7937d1a7e1dc4726841908c6390c24e8e2a80cf00bc70380670a16026a051c483005e028c703412b860a38aa051c9f71ad5019624184150c363932017c62525920052002c0152af2381c2e185bf0b82019427484410146134c2688005005d028e2e185c111561fa4443887f085210ac2f3846080cb38fc03284ed09e204ac26c88ab110e028a095cd3f018300546d68e43065e51a2032c06510f21f94454952f018101962df85c100ca54bc26c84d309a200142f586c1082e110c2228e3f025633046658cef065e562a095c18f1a7d0196455888700ca030671f80a38a16019c2878e491bd6063c69340659c7e0194455888700ce026e6be8deb1c9100be00585eb2b4210aa00ac0151a1e00bc69f80a31c9a030409b813b1b5a096c85886d5065e1c34095809b1c921cec23b8160827704dc6878e4d013604dc0608e4d005e34fc05180151a1e076c71c84d90fd221fc1fd84e91c7e1d0472484510a1904de00a8e4d0c36028c0178d3f1a1e0104283894510f238ac45481371b5a136409d41379a1e0054726861b128a38ac060802f1a7e028c12d90b10daa04dc3868e490e7611dc19781618e7627743688301003d04de72681371c3e343c00a80410a0e21ec3f38879217e030438d8495005e34fc6d48d6b07124cdc3028ef1052e35f46c78dcf059230da060cd0f002a393424a802f1a7e01040608dad0daa0cbc6b586f3256e1dc472481371c3e04ac99b90f3051a19dc6be95571b1d04ae22684510a1a38fa060cd0f1c9a028c00a861b018204840958e39200638ac04d89448183343c72680a3005e34fc20e8def002a125430d8d6b062e0bbc415809b1152030409dc1db1c7103062df85c12a4d028e7268e43002a102c28a802f1a7e343c05184f309da38fc71c86d326aa387c09b8e492b1635ac19b80c11bdd028e00a840b0956390c28a802f1a7e343c2df85bd07f621fc46b859503a61dc46f78337014638e436991a319221bcc2a095528147005468783fb10f222a42df85c109a60a8c0908dad078a028c1c4883b1b1d00be6878015008216fc2de8e4d092a00bc72184f90a2e3082017c0151c9a186c1078e391a1e16fc0178e49027638fc27b844d091238ac2a98c72827739340178e49026e387c1078e391a1e005424a86d3081617042de84050a1204ec9de8555094a325c2ec85db08e904de68780150082110c28d402f841e38e468780151c9a125430d86d30082188401784f71c7e1d049be87710efe1e143c58301005637bc1e781cd02c206fc6c786831c5500be310820f1c72343c00a8e4d092a186c36985c30b7e12247159003277a154c017813709b6323c2378983097a0f3c0f186330a39083e687801509e254bc3f4887f07f6393200acd0f002a381c7308625041e0efc69f8e49269642f467083a71ad6006c2258e3f0532387c2028e39079a390c24c8214879b13bc0e784830b7e16f42cb88d9106a287c72643bf99ea381a1d3cce108a63922107ce070c4a343c1d3841b1cc2120c24c8d3f1c8639340e783bf0cd61ac410743bf8b7e17042de871b0e8238fc27a85970a72230c469420f8c4a16fc2de820f0b2e166427783be841f189446888d7115223fc107868f077f38e43b8937c874f393400a809b1a1d0856726809b9c5635ac247809a841f13bca974143860219a204dc5c3182e430447d889d106a20243cd820f042a1e4c30e8a1f175a244487e40158a46343c7038d3f074e005472181cf19ea170c2df85bd15762b0c50e8ac0802b34fc01e85c319ea120c24c8e2b1c9a0ffc04d9531113a202441a934b1ad633841279207143e4e24659814300fe00521d3c527074e0c3c0e28d0f1a7e00f47218205079a35ac1df8bcb1a1e39342539207231a20cc9e78d8e877f125c72643a7838a34fc1df8e3f0a4e390c67a934b19c2120c28888d111b21f9441a83a71c3e35ac8828e490e8246c2288c5bf0b7a16642cb877109de1442293d54119e90efe69f8d0f0b7e16f42938e432a7238e41df8c251c5639344fc85ad241a123c64d45278a4e4d2c67045278a4215ac03e85a48a4739847034511984a38e20e9c5bf0b7a074c3bb859889b31b2c09584d8883316fc2de84f9008a186c248841880cb110c2888064874f170c2e0952880d701ac03483a68a33170c2e085bd088214dc46088c50fca21fc28c451f9bde07d40c540678b861704033451b8a22141a28cc4610855145e43f81cf2aa912262449531112e32aa28acd0f1c86124c7034511a2064e4a287c50319c114360c78ce08a17110c9c945078c362ac2281c5c30b82017c222842a88c7121c23140c18f3616fc10782150f2616f43bb81d30b32236446b8809106a21fc47f80c1143e27dc488868e85e70cf418982f284571ea4115835a89ff544c9ee802b2ad2188495b895f037113764ac8bc2898b13147d941a3822e068c26e8545241a043a27ec04327e1139e11e94588873379421c44df809207941ce44dd802e558c17344cf88be11c211dc23b0fae10ca049c7430c464c5c73095130cd219ac8d8895d0d3e18c43eb81b905421e0428c8092899b0c6c2a844cb8c3a48cc13044c59da612547de44c3833212eea4f829185220a2414b8fba8523))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c36a813d09c648ac25987810f0e545422d9493148206020cec0170f0e05244b6402f81062ee45f18b8517be00bc114419b8d460b720b5cbfb01062ee45f18b8504522f7a07ac6d5065a1bd2078c0f1003649ea078c6d5065a0c2431287870f02096c07885fd0d7e1edc21940f18daa189412d819b0daa0cb418486250f0e1e0412d87b7257a210206fc2e70182037c2088de10f0e1e044b686d5065a0c241cb825b0c421aec17e84a306a6245c72f82b881bf1b5419680c108220c2a064c3510505030636a803101821e041e987870f160f44ac1830b060e00a4011817101be03d49f081ef093605ac09b80c906a606743cc80f0833b084401340f1a57a120206fc0c10daa0f4c1e8830b060e008c01487870f02037c97e834b019203c40c0816b85a606744f840df8daa03041e983d1060e0c2c0b8816b026e037c1ae416b81820f4436a83d3061600a4183817101ea07bc0b593e10f16096c48b8625094105ae16582b481eb03041e88da90daa0f4c3c5830b0036008c12d834081831b5406086ed01ea0c2c0d88da90486331c0b58200833b1a8407f40f5836a4a8406086ed0bf2090c8fb8a4d10dd030601880c10fe224943828a1500621b5417387d7018203d437a825b0bfa1dfc1508ddd0fe206740d9830d241a090c1b789c88367006c011825e833b0d4c31e8285004610ea07ac19d1b520812060c6d505ce1f5c060819d01ea4d9c194822281eb030417387d7033a36a48da86d504b64a7c1f380310dea0ca413c835c81831b5412d82e70bfa1f5c018877f03e210846ee86f5054203041aa82fb06a612341f1802700d2012401940c183e207942d687d7099e009c02492db12cd00c637086e7018200c204dc9710bf900c60188781026e1f54374809b19ae045a060c2dd057e075c3084031806208cc3ea86e90dce1b8407a81c1018208143bf89250056005c1218cc7139e56b424581b30e6207641ad81bb09ca06020e0c0f500561b8437387d503da005c0ad81c10efe0a843088a308383090c01587d50f1a07041a282030ebe351413d82dc83db08cc01586e70f521ec43988707253e07b40f0815502b6092c7e0817f093d03d6119802b03fe07a40ee823105ee03d416e4231806a1d0411841ff84d6131c11981ff04a208cc01586e10dce1f5416e80350c221cc415082d70efe09ec122426b84a208cc01586e10dce09ac0ff800d05ba18444f741ff8e1207fc173426b84a2046413585ad194e0602135c11921f602940c04251846600ac37086e70dd21f549ae881701521844300875f03b2070401a85ad21f508ce3a1823183fe045a0bfc17d02f605fc01a422382ba090c1e9929f236a329c4f291b707c612c402485a100da0d7210bc12909f908560be86fa800b00141284125800a0492107c005124d074e00288ec8397001410b41bf800a20820cfc0050f39058600289128277001447541378f0e1e0415040c5a16609aa060c7050f1635ca053d3e120d9026e162843280cb0314032807106ca2bac1b18ae680e7470c349406788be0a12032cae5170203141b4807116f900be5dc836317350056310839f079d00160328e3f000a1b6c0394005800a387c0538065002a019c71f8d6b1c92373c0178e07018204dc71c809b09da34fc51b831d0a3d04de0328e3f005e381c20684051a7e048427c92448183392405380651c7e00bc70384511ad618640338dcf00fa275c00a80c11c721424206840509c234fc090894f051e2c049f78101090607149ed40c1813634fc0608313284e4e7c26c40a3864204a4277935880cf028c05380651c7e35ac724829908a204dc69f809b1c7214242708dad06362c048b9848309f2390c1f68e2b00ce393209bc065032238fa053c0a719c104ce25c80d8813713c48ce893080cb35ac0538ce100ca028c27b844f0135029e039811d0029028e0178e0680cb34fc032852280e7001470f406580ca34fc03980a3030e06242894073802a25c4099804f000a029401980731c3d028e00a80170146088c05383aa81471b4c1c191a280cf4fec44b846280cb34fc0328015009e14840028067089e392470f8ce10c6601bcab6823312e218849a984ad033d019e6b5804700ce38e204dc5c10b7a36642fd40678b8216f427485370b7e170446088c5115221fc26885eb082d01966b5804700ca113430b80150b8216f400b818d01ae120c20a887f118a14dc29e84e90e42374a032cce1089a185c2e085bd007601946cc841680cb13a471c4005800a019401780151c0e38fc726861b0882019c715849d1c8613cc28c40059c9a0014032802f1c0e38fc22080671c56551c00a40058136019401780051c0e38fc71c8ce10c36019c36985031c561f9443c89231c2e124469f81cb1c85026e032802f013638442248cd881370194222844119d1019e2e185c10c36121c2318465218210ac43c941080cb00bc00280151c0e38e403285f90c4239347248d6b0886142c44487e5113221e423189f71c5612449c88e4280cb026c670806711122264032802f0146381a095c4c70985028e00a80171c9a118c095409b80ca001471c802f1c0e108c00a85bf0b7a00ec22285030fca21e404d8e490e824df4726861b27f6105471584910156390c3bf87850aa6107c640823108f5026e0178e070a06223c3fe84450076442c14c8d6a80cb) (ReplayFast.packedGroup 6 0xb3c526806681df2ef45fb837515e503461b582708167033c66a4091802e0b9c21b8cdf14ae335c00b81950332510c048839d08e6525417182cf223e08b2048ccdf14ae0664a21818f165e34ac1908183019e1484088810d01661754aa4819705c6182c04840b38222337c52b8521019e0664a2180f301660434358818f165e34ac19080ef0306034430586bf0fbe36240af829707f24212079c10d19ae1a7417595490d7e03441b987df1bce09cc079411199be295c35880170332510c0c78b2f1a560c8406780ef21d2120c1f7866f09923622068c10d1621033e067801719be295c09984b9009203540ca80b7098e137c1ce84a1036a06dc8c682e110c6034416c40cf99be295c0c78b2f19be295c09580cf1efe34ac021811119be295c0958263105a1f9c358905d209618a432a871b14ae337c0cc84c70306510c66b835d0459033e6958111008636247bf8a57002e337c25c804901aa1ac413180cf105a1f9c0a383af025e41ca0a3c4b90092035484a812f83e2137a088ca5719be0c840cc9442821b04bc49d410b895e4ba2075cb8117222e344228b8281bb0084aaf40bb95e602ec0628581241a2be2062c0bb021a005c2b5927d05cd02ee24180bb0d1a2a0c2c98b5a817703ac085858f16aa15ac3ec92110ad6042c2c7857d16a6051c5328b35164a2d5c05d85e115fa0374aa685410a422d4408886ff120a0dac1b88b0b05f22c6c0d583b51c02353c439886b0f2e031442f83bb0725051eaa685e10a82051a085c0eb256a2a12075c4831bbd039600b818902fa0cc2062c8bf101e1414109820b021501ee3908afc80630dfc1c283610346005c03d8281006203140728a6f14e2203453340e58806302c1728ba0818b29a45cb84dd178d02d6010801707a60b9c3eb859f12d64a7c6538205044e060203dc38500f5027e4be87f314ad01ee0d1852480630a043298078804305540ad817f00f605fc121815502b600841dc8234804306dc0ef81e10042027c0ae81a302c601940728fec8043027c0bf815d02aa056c0d18243002e25c416e82e710c61bec35182230fae08d424f802118fe077c0db92bb26824a7c018823b045608a40c0806d055e03ac06281ae813f05740aa815b002e25c416e82e710c6085435182c104b602d40c08219013e081c924425b806205fc121815502b60b74431860d02ba0b040db801705ce1a8c21c424b8fae1092058c0b10495080630e90f883d700ec1494019803207aa077c0ef04010956312872c8433089410c421b8dae086a128c05d104d092e1a6835e837318840dc4249851a10f210cc2190741091678b82971e7d08ce8468f8b052e4012118c07123a5051e3eb814684530b3415d875f0541088e4a8800d0181057e5a487a10fae2c8421f815f0efa100c6f38b1083ef2d245a681f70b16368404141d1840a07420f5c029015228f2070c177004d01ae31281668057012406f825500d600aa064c7810f0e11c41a780c880e31d043a180e1002e07ac1598071238606020f5c04b012a061c17b818f031a198432f87db0e5e088c304847f08ee0bac136802503d60e1c6f242238cbe1f6c4b882098d760052101c203008e00fc776420389f63df2100c7531d9e00f478a41e98a924e2a0eecbc5001a29a2096cbe7001a29b2019c01b08a900ae01591bd015207740f489e700661bf4165812c83ff18a445841efa0763dc414b8fe883db045442c414b8a76211c29a814a83b30cb436a802f0ded075e3a09065021e41b40d2866a83ab1d049bc90650c6618c46ca931723e1072e2048d9483831a9ca4941bf8ac2368444f41bb837e233a0b4c45d27b504369e18b670b1a2d52072c16914322fd2061c0510869016e09484010cee187404c803f04ca459c91b84c9084e20ac419882f01ca1f0c85f957f100e030c77893650eaa073c0e481c70ef224b440781cb00b604320d9d58121f105864268160836300d4310874104fd033629880cc833b1cbc23b801482d70e5422340a5809604649f693fd014a0d1a069c0d30be9057e16d843e809b25c42fe804c82af31a410485290a6a32620a4c4911f1d051e9188546827b151c23485b28267012409941159bd6066400687410c42063c83293dd016e043c34f8631082626ec0a48659061a0ce2078c313090a276206fc0a925d1034650182e080ef01dc94f86e909fd02261248ad680ef01dc0d084070b3e1f5c150800d016e1d7419c407782ae057c0ae86e90b3e188403b84ff253d01de3eb800d0cb20a843b090bd004e061c87481c3049500be3c08077005e1e1c3db86d50dce096c30882dc805f01dc373878b0f021b541968309003642f43c3819d2236022485880310762005c2ee80df005e14fc0418b9d17e62e1c5de8bf506c615cc3ff402f805203440789209095200ba078c01708da06c203bc19d065a1e2c36a807726ce0c2404483d1005203c437a92bd0c4a005c06f80d1251a05aa078c78b033a1e1c2ee852480ef067436a832d283e1e2c3c3813d01e204dc1a5835506a603d4310862509c2435c08a80350182037ca2681d500ee1774a74407789c206cc0418bcf1706051c03b41b39dee1c9c79881cf010506c605b81a0822b045401a40f1827a0cb436a80170dea03c40ce878b076217dc31082e70d4254b416a8324827b005c38b8137033a37dc19690e52266)) (q (ReplayFast.packedGroup 6 0x1602d8f7d0cee026400f905d00463fd414b8a1f105642fc15482bf1066201c40a803f01720e24796832100e21e2c0029365017a120c89b8101009a3f741e2832d26ce44cc014817107b2415c9138479029e50e482c9175096e1162026cf7d06420a92002c05b1efa026400f905d00463fd414b8a1f1066201c79680710f160c841d88677105642fc15482bf105e23f4418885d0ff64304427803f01720e240e281c703920f641968fdd024e0e4403a8005067a01dc1b58fb30c7e00f2002cfdd057e007c82e8f7d1fea0a5c07882f520ae17cc36086c519ee26c402b8005009a43bc1588d95050d0136a1693bd009900160748fdd1fea3df407890570cee18747028fb30586018c002835704360d6203acf2d1fba3fd47be8321003e417414b80750e3636541bb807786760cf47d9939b249a412c51a8eb080eb41747be829706f200f419d833d27363eca039c71f067e0de202dcf7d0132007c01183890c3a40741c58fdd1b523cb4217828b0202030480e905d1efa3fd414b8ee28047026405c83891efa1874702836100d240741c58fdd065236a48998e311e5a415c00d8023064610bc145805b048e04040608483010d01a600f905d01323df401f8069057e395441f90bf100e20ac8828e271d6225ec0c6820d00da0b3c7968b9505be01c40f3812a80d30ccc04c8f7d007e19dc30e824f00d23cb4039894b12c23f74825831b024e0ff4132882b217e1f8c02b82ed01923282039c333003e417404c8f7d007e02e430e8fb312f6287c419882d100e1f9c03883df0f1641641ec81c503ce07cc9b280bd226e04040398eb105ee0b7c17080af0d6203fc84e84b5012101ce229825080e33df401f80b920b624ec8754069803e41747be818d1d6201a47d982510322242a034c01f20ba3df44b081912096295c063404da09a44dc0f4403da096417404881fe804b403476e8fc71e3e00f433b81cd1411007e00b803100321884038801f0342131c05b8ad91376084417386bd004a043c03b8432804b1af41cf897100621884397865f009a0ce41d1401f802e0b9c038804f1cc2005c4b880310c421af435d801f2a2619a413f810f028618cc06b80b721d206e40d280890941007e01082c5003e4fac0bd818700d2009411a407192e200c400c862100e618cc334873b00e206841ed8e6100ea1aec013819d1aa101d6310912f00e501c631980710ccd01ce01880190c4201d40d08073046255ea039c019006201d40d0934300e63ecc7db8fb51f4a3d3c78c844109ee0c848e24075803e3984039803100321884025809500da13144dd8fb31f6e3ed47d28f4f2162110473f83131f41007e018801e80e7006401880730342099c7308027022d01ce0398071022d01ce00c80310c422b6403a801721d24d0c4b895130cd61c3cab1807280eb005ca03811f097d01ce31086690c620bf400c86b12a2600c42ac847d226e055c8038f031f1a4204849828916f500c608b807312e200c2039c31506fe0cd43a1801900ea090c0398133016901d63eb8315002a0dfc199801712e21d0c1b080190c42190ca89866909fe050c31981a52a9a1d8c38794e90e9a029c03a8093117229d41108a7681c308f41208a6e806718743c140318e8618846ca8aad01e6199200cc01900621d040878133094212ac0558032814f321c62d8c4f23d62b1a049c729287a247c62a8c57156a2394ac8407591c61ca4490887500ea50f411c8a6080eb2adc62b403380621d04310866b15b2056c16e40318e822acc3a0803120ca18bc31881371b2900c601890650c5e181c3a095130c06078c01082050066450483286310db61d046ca920d13f2029c8f84033a0ca18bc30387412a26180c0f186db0c421c9407b80fb194e0564ac54031a0ca1d046ca87410cd641943a0862f0c0e544c30181e30d7a0694918803120ca18bc30387412a26180c0f186310db647c40a393db20d900c683286350229007e01a81b1003349ec0ea801b03ad005600a863512e2007c90c869d01250056019800d002a1aec16e80190062036ca3f815a8063003400a80330d7625c40b5951301c205541118031102e01d40bc854682b725c40b595130fae188407981b90db6050c0d284a125e22b5a0aad20d262e036a070c03303da038400a40338d7600ca03ac633001a0b740e08180806701d400a80332a2625c4079863302ee135203ac0150fae00cca89800d12e243a49a18049280e188407981b90286069456b84a121f500ce049866115b1005635d80150fae188404987810285005600a89710d761f5c31080932a26050c01981b90ec601d408ac11519ea009a03ad2190c6633d449d807503a200849e5409392e20e541624033a62e188435d89710fae544c90c8143037206943188763095639841028033268600d2019d51312e2151c0b780930c4646c49028033150d024e0068027094a43a405b85590386115c99a84730c66550a00ac0930d7625c40b995130fae06e431081430f021aeca898971002a18cc0a38cf509aa06340e8414783220742049c6bb028e25c40b987d70c46050c3b087a923624c5c902801b08aa47c404941478d7625c40b981330955007e00f921882671e2c27f412f8042469a095c333026e0f62088cf711d4a3eb481d803900ba0922072c02101c904367c38299210903ce35e820880cf) (q (ReplayFast.packedGroup 6 0x3c77684c1121a20bc47e88330ff601f403980691dba022c31281671daa3c2430c86430982023493d841b0036120c2028f0109de1b2c78284991df243f43238e3280d33bb40398625001e1304486882f11fa20c442e882b0c32190c03e824f244a3484042808d24f6106c00d8483080a3c0420084ef0fc63c1407181a909323be47848675046e43f4265864d07860df2005ceed09821894007800b0252049c0348f011daa01d473480771e06006428481671e0e0234a788edc80ef39a4038890d22220fd203ad34b1dd901ce00793590c3201c600f8f0680d3048409493cd1e01018e00c8f07140a0a5c0cc8edc80c33c1c4b7829722ae3b7202dd50715d9015e05d81f6809b126467a403f8932421a01ec61b0c2e007c84c403387e63032017c615219a0512015c119005500a630a8f92801f003c011ce610005003e001934b001d007631281d8802f091478f4011a12a0a5c804400f801e0b740018011003e4ae41648f591f2239e47c98f17064e0afc00b801d19ea3b4472a90bf11f620fc403809904a618546b3848321f202fc9b28649020a01fc08181c7039e2a2424c8f8707fe1c4c2d587eb0eae048c09481bb0a9900767ac8f931f221854939848309363e1c48e90bf11f61fd487e401185ba000c00f8017064e008c95c82c90022004c30e82d1057e00a4312801d04ca33f441580c3217e247475a4029864e008c00992b90592004415f829900520c3c18d8fe305ce0b8c9fb40298c3a09948b3882b140a42fc061891d0219008e73882991e7d0076187832306363a94749834901ea023c2364013a4724262008cfd505323a42007c01f13ad00169a58003822e0b747be801f20ba0014758829900723dfc0018fcd057e0b2434b8fb2800b007c66b800d0d62000c7e6800f231a004400289d101520124968824b09423b8c67f901c8023007c82e80031f9a3df414b897b1fea0b2492684310579003e03e801f001a000c7e6825905ba0afc17182c9059a0b2c14e8fb312f62bf400780491916037a007c01f20ba18ac82f8f7d1dda080c50f8aeb14c609244158061106e034449e4005a0be413433a8f7d1dda44dcac24003a0be3df433b80050026003c7588011203a007408c80231fea0c7400f905d052e2dac12e882b217e0aac8bf8003012e41342e9905b0eee132c1e58483038a5302011c00f1d620634009401d8022407400980051efa187477682031de2370c85f8fdd10560984903831d1fea007c91e897a8023003c7588013000a3df430e80111dda080c77890bf105609840c68ff5052e00a2008c00f1d620294009400f8026001433b8f7d0c3a00e40178eed00663fd414a8261105620cc85f87fb0556002404b800f203a4f649f6400f9efa001401c861d00663fd414a8261105642fc8bf80230cee0a9c34c82ab013a025c00880091062219c42788370fca004c0178eed009e381418e80ad001e3f74098803d003a17bc13a8fb324d20b1c14d914d085a412a00ecff51efa00e430e829504c220ac41b804f049e20a4014801d0c523ecc14d904a807b0cec858400f863a0aac04e800f00120a9c1e382f105e60cfc3648161058d00ce009802f01ca3bb2017cf7d000a3bc485f882b220a00a2011cf7d00460a64014c01f20b9008e7be80390026001433b861d04c20514ad2882b090642fc77882ab1dda025c00b89ff078240743bb905a8027007c82e80131d623df488280050cee20ac85f8055054d004e7968013003e00147be80430c3a008c80e832304ca20ac85f8ef11dda19dc15382ab002200248bf88370fca0d8482e8029098e3ecc161862b003a38d408e870320ba3df40218e05209600f404888f5222e09bc3e492951142228c42b819f0d924b52014c4c712f5008e7be8043000a18740c980231dda3bc485f882b04c2481c034830f0636007c7ee897b07360e649fb873f0161008e00b8677009212bc17382dd01b21ac415f8483054e42ec10040139efa3cb402180050cee18747fa832104ca20ac85f8ef105563bb40078097003e417414b824c800b008c0028eed07123df430e801f1b521b5482e8f2d0086004c7fa832925fa0c2c1838fb312f604d409c833b04c211744158837183a02dc75840139efa008c1c48da91e5a007c82e86d5000a3bb4190892b052e20c4417885d11fa00a400981c5077a0ed435b848306ee0cec1868135027205a2009c023071236a47be861d005e007c82e8f7d00460e246d48f2d064219dc021803f00661acc35a861d00520e34495883110ba20ac14b82e91c0a415c9ba833b27de0dec009871f0c8a074c3668e34807f3df430e802300520e246d48f2d003e4174495883110ba0a5c19083b7005e415c9ba833b06ed00be7968f7d0642085a014c389203a0cb401783d68047001477683891efa18747ee838b203a008c79680430636049c1328833102a007c82e803f1fea0a5c15284cd038a00a414b861d04ca20bc47e883110ba0e3c1c5867709921adc3e186b30b22208c039820e807f3df4021861d04ca20bc47e8833102a0ccc1eb83d50ee248343c581c50d6e2e3482d858102a100a624183b280470014776838b203a07d41c48a44800b0e247be801f20ba008c7fa8297143e20cc417880711fa016c0028da9066e026401f80b9053e00a49a786b680530cdc241893b083a07e43c59201043d) (ReplayFast.packedGroup 6 0x4e010818a8003004c001800126963af2000c037201a004c00786190046006441988071e820c8401780030c8601f4a128031000233d42418043003a073c84b8499210e2ebc040803f0252049c0144037805e004c00780030c32190c358836103323af401c8037284a008c67a8f41007a000400489611c4e3ef44158833105a18ac02e8837100e1f9c973865516be04140818125007e0c6c0358fe4807f120c00e81cf212e0f9401f403d806e00bc0cc80311d7900de0178199006b3af401c802f0026003c30c86b11c4e20b43f3909d006a3ef2017c017000a004c0078643005e2bf417182dc805f190c66b800f2126000c94e89710e3618949c1952d005e258c4c382eb04aa05d45ae402f80064e0c84b952d0c4a003c006897126fa015c0df80ed01960372002c0050027190c66b801306c20a5c0178d0900f6424a017c01300820d8400b840b005e0474013402f802e00bc22884c71d7900be009803d0081004e8068013005e012a009c017008e186432186b1212611340098fbd131a427447b8881082e13dc01b4013802e131c3219093089a004c576403781ca3d02017d00d1f26190c00d8053006e00ba029c45103323af2017cfbd002e1ac46d8848307d6039475e802f1e81012e7c990770082403435881990aee3af2020d07708163e4c00b80b90c8602cc00d86b1052e4f4c47c8835070100f63218025006f3e4c290900d0332258400980f9050100d67c986430d6200d413b9076806b1484a8a80252a56046a018c4512af2000a017c07d0c86004c01b86b1065500a684789331fc90096a8a954b00b5007694b84fc8037186401440199f26135c7a0401780120b72005c0350a4214ac116816d025e4a02004c01f05c603e40048afd00160d845768aeb108a2be2005c2e300122bf4351896301f2335c94e800b15da2bac57c85890a6a100c77181fb290e08b2005c2e3001203e41d8858880131a8c4b180f905c6335c00582bf001a0004007840b00820064255801b0976275c16782c9016e01b404a804b002e00741ee8de9061e08b4004401d8b4607cc0f38525027a293404f8a8a802f005c25d89d700da003c20584ab000207bc01281cd00ca020c1f48d4b01de13c4119401b801e102c00582e301f2006425286a312c6006c00e8a3b231a444c95c8199031a064c84891f90295007600d800f0816002c17180f9003212ac2b583611f521a8c4b1929d001a000400e911303024ae4112821d031a0eb40fe836c803b003c205809106c24a7431f9157075200740c68257063203aa00ec00f007a010420586b10dde50d47f9801300a606ca00dc00f0816002c17180f9003212ac2b583611f520244351896319ae4a7400d801d0fe6455c6828eae803b003c205800b05c603e400c84ab0ad60d847d48091001a006c15684a50d46258c66b81810d4e4ae499495430332461c30081648037003c20589fb05961f1c95c8d4d05bd00665e58bb917d256c45f2400b8d460004005801f05c6258c00c80bb0926003a00cccd7253a006c57680190af20d84032822d0762521c771401b8002003c205899b092a2da40098297201a3ea40cc844d0f7500665758af913ea2bfa005c01f01f10026358900d1eca192c7e3400180e2045c00c8ed10012002c1c0882d0fce3b943588643075e4a7477a80011dba0c7400e801b089a351c78184590d7e063c3ef8ecb02a6103c780401b80023b7400581170d623b440048381105a1f9c00d401d80023b7408b864300161ac47688009070220b43f3840b1e92006e32d871b00b5000608b864300161ac400c8ed100120e0441687e710661fec7728f090816080c1b0801b1cd23d240458001005e01643ba84e715d5006e00581170d623b440048381105a1f9c1d78ef50c8606640c68f03003a3b2a005c0191dca3b4400480630062007c7818e691e0e0a5c2268edd031a002a00cc1171da20ec400c8e690036007c783929d12de0a5c1068edd08da01364b1846a803701c47688009070220b43f383b1003239a408b8f090d62187c20582030c860ebc66b8ef500de006c84e865b266e195c0178ed30e3624ec31387710de60a14a2793ba8037045c3588ed100120e0441687e7075e3bd4321929d07620064734844d1a8e3c0c22c8963033209f47658edd0642054c7808d95271d0066018807d022e006c7818019009a03e4295404d8012102c00c8f491e0e39a4768861f04d2069c77a89611da500c6768807d052a28140188edc803b002427b8ed11e0e113428088b500c23b5200dc009089e3b442058501266e1eb427b913f12763c040ed8eca80173b2c27b8a7c8013007c76880231d963c1c00d800b0011006e76880231d960c6c1918ed5003a3b92004cf091dda008c76584c1009a3c0c007890d00e620ac41984eb09ea43043fd934b24f633d47808f051cd2006c241849908a624648368ef900120c4200ec01d1dd901360118eed1d96189400c934b1e0e39a47688619009a3bd4046805f244a3b740b38ed50636049c034404d9da23bb4765934b1cd20064783862524f633d400d84051e0204a40268edd02ce3b5418d806900e601742778ed31e0a12644de404d9d963bb493d801b080a3c040948cf509063c2400c8f071da218649a58e69001e0c8449580a300d220ac782800900ba43040268ed31df2545433a846680d3)))) (q (q (ReplayFast.packedGroup 5 0xa6400bc109047e42dc93f40118c860b7492487bf001202e4351896301f20b8c0028001253a003435883b1002e000c023801905320a5c00e89eb0046008400d897f00223ae497880fd22ae04fa011cbc314de3b641f8402189221ac40108bc703ba2f243ca8bbc8043003435883e110ee533c439886b089a203c11781090ce619c4538871d02750076002864305ba03e435189630762003494e8009002e000c00c8297053249243df80b900021ac4865801d003615ac24884a1177204b44ad8bdc803b2f0c537895b17d9006e90f81dd020e2eea00ccaeb15f22bfc0c2921e802f0ec4205805101860f24007801715d62be42b8921e8027190c16e86a312c600240028001253a00347308003008e004c010804f001a1ac48de80db01aa32bc24180ab0f720eb4117836d056d004e00c80131215001e3218a5d000a000400d929d001a1ac40038201113e126c2b48fca80330124a0180ce802f25c42b392431bc1001e87e82011fa5001600b800100361ac400c801d1e2e00940158f590cee008c002822f21f223ec85f8055000d00963218019003a3c5c0728f650d6239e44eb80230816001401d8c95004a009a00ec01900021ac400e9383000601140148483093a3e1c33a822e80530034321801d00520fac017819b2a9200b2017c6431cf200749c18003008a006400d86b11e9e4ae4195402d81b607940f881cb00ce00b2014c01d00524e0c0014029805e3d9400c801b0d6201140188483246a21ec3f384c7005100c620580490032000400686b1060a4b6c0de8f57045d00be018802f000500c69c1801c805f190c4eb8e790d6200640a0832700363d941958f4f003a4a74006840b005e120c0de80db26e602ac4c48a3b1ee24bcc3eb8ee2805f190c73c86b100320504193801b06563d3c64a8025804a3e0a014c6430051007632180192af2000c017801d1f16006c66b800d12da1f5c3ed8f651d06158c18f8367038a37a47b8402f803a3e2c00c8f8f2af2000c27c80450036105c43e88fd00020524006802f1cf2042c0e28562805f000400d86b103d63d3c16e82c9005d007600c8f8f2af2000c27c80450036105c43e88fd00020524358801d0d4640d4017d0f91eb100a67a782912139007600c86432a92007402d8f64803b190cabc8003008a00040a480191f1e13e400d841710fa23f400e85f900522b44aa4804c8053190c00c8001003600343588689074a19d433b8f871eb20b7418180ab14764ae425d92e902260b7a00ec6d30c86026c4b1954926f9006632180192af23fca00cc11d0172190c059934b068500162058001001a06f42e9814880033e4c00080050069) (ReplayFast.packedGroup 4 0x15ac0038013002a3f5416482cb002e2be457f8a470ae22bbc0c28083287e126c0014017815200344b8800f2572102c02483eb02161284645918c802b00047c890990d6208044818791106a003c6d580a080270b7417180011f22426466b86b120160194116830f223e0b247ea86770c9649ac023800e800f000484c82ff00024264006849709223c1c0618002800b00143eb800d05ba25b40048155002a2f52002c2dd003e002405c8001001a4a7484a82e3249203e43df8c0b17862be453780e106ea139c1fb80e710e62fb440790cb021227ac24e94fb2076036c16492f30065000600686b10c864a7400282dd0d460024171924901f2258c05c87bf000e0004009801717862be453780e107ee0a6476c40179272006a009c29700ca08b4940945d1dc500460ee801717910006003864305ba002405c86a312c603e4171800500020034358877718262bfc6068a73001e0a640698047092213cc42940078022190c16e92490f7e002405c86a312c603e417182bf000a00343588023003a004c03e8299220a044400c80c5105e0b2400188fd000d004e3588643000a0b743518963001202e400682e301f249243df8023003a004c0088f2700860004752934b0006006414b80208047302c5e18af906ea0a64011401da43e006e57581dd1792)) (q (ReplayFast.packedGroup 2 0xc1475d9095035a3cfc06d81c50186000c7c8861d26e640ec191814d0b9e238448d80f905c626dc3948078801f001c0028001212a0b7400480b90d46258c1718f9121321ac40098361127207745758bc9178e2ee4008823f001e127401c80cd1a3a4212003c2dd0d46258c07c82e300120afc0008f91253a) (q (ReplayFast.packedGroup 1 0x3c24182ff01b606b418293730186071479f8ebb2076000c191814d000a0a041b0800a800b001c00282dd24921efc000800d2132003c17f80090906) (ReplayFast.packedGroup 0 0x8b801f0002003484c8f910c3a0b74351800905c603e44b18007212a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31869 : (runProg 6 (evenMask 217) (s31869,get4 s31869 0) p31869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h40 h76 h82 h84 h86 h88 h96 h100 h104 h106 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R (R Z7660 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z720,(R Z4534 u96 96),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5407 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6538,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z148,Z3639,(R (R Z7798 u40 40) u104 104),Z148⟩,⟨(R Z965 u84 84),(R Z5064 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R Z5779 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨Z1274,(R (R Z5212 u84 84) u100 100),Z1274,Z1274⟩,⟨Z2204,Z6056,Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4218 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1424,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1424,Z1424⟩,⟨Z2359,(R Z6288 u118 118),Z2359,Z2359⟩,⟨(R u122 Z3210 122),(R (R Z7255 u82 82) u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3460,Z7693,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),(R Z4596 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u106 106),(R Z5510 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6576 u40 40) u104 104),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R Z7844 u118 118),(R u1 Z213 1)⟩,⟨Z1037,(R (R Z5083 u22 22) u86 86),Z1037,Z1037⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5818 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),Z6829,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3864,Z406,Z406⟩,⟨Z1302,(R (R Z5259 u84 84) u96 96),Z1302,Z1302⟩,⟨Z2242,(R Z6096 u118 118),Z2242,Z2242⟩,⟨Z3091,Z7112,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4263 u22 22) u86 86),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1490,(R (R Z5348 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2382,Z6408,Z2382,Z2382⟩,⟨(R u127 Z3249 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7723,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),(R Z4664 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1820,(R (R Z5598 u96 96) u100 100),Z1820,Z1820⟩,⟨Z2645,(R (R Z6636 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R Z271 u22 22),Z3725,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1141,(R Z5152 u100 100),Z1141,Z1141⟩,⟨Z2029,Z5959,Z2029,Z2029⟩,⟨Z2912,Z6878,Z2912,Z2912⟩⟩,⟨⟨Z459,Z3992,Z459,Z459⟩,⟨Z1355,(R (R Z5276 u84 84) u100 100),Z1355,Z1355⟩,⟨(R u76 Z2275 76),(R (R Z6144 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u122 Z3111 122),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4296 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1513,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6452,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7392,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7754,(R u1 Z100 1)⟩,⟨(R Z887 u22 22),(R Z4758 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1887,(R Z5727 u96 96),Z1887,Z1887⟩,⟨Z2684,Z6690,Z2684,Z2684⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5190,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),(R (R Z6003 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 Z2992 122),Z6982,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z502,Z4156,Z502,Z502⟩,⟨Z1394,(R Z5303 u84 84),Z1394,Z1394⟩,⟨Z2342,(R Z6196 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z7222 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4401,Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5384 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2503,(R Z6486 u118 118),Z2503,Z2503⟩,⟨(R Z3316 u96 96),(R (R Z7605 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R (R Z7669 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R Z4556 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5412 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z164,Z3645,(R Z7810 u118 118),Z164⟩,⟨Z972,(R Z5071 u84 84),Z972,Z972⟩,⟨Z1931,(R Z5785 u100 100),Z1931,Z1931⟩,⟨Z2774,Z6774,Z2774,Z2774⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3828,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1285,(R Z5226 u84 84),Z1285,Z1285⟩,⟨Z2217,Z6066,Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4230 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1447,(R (R Z5334 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2363,Z6312,Z2363,Z2363⟩,⟨Z3219,(R Z7267 u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z7699,(R u65 Z28 65)⟩,⟨(R u79 Z750 79),Z4608,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,(R Z5525 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2597 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),(R (R Z5087 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1975 u118 118),(R Z5846 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2849 127),Z6834,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u122 Z1318 122),(R (R Z5263 u84 84) u96 96),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2247,Z6110,Z2247,Z2247⟩,⟨(R Z3095 u58 58),Z7123,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1495,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1495,Z1495⟩,⟨Z2389,Z6420,Z2389,Z2389⟩,⟨(R u127 Z3253 127),(R Z7341 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7733,(R u65 Z62 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4684,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1827,(R Z5615 u100 100),Z1827,Z1827⟩,⟨Z2654,(R (R Z6643 u40 40) u104 104),Z2654,Z2654⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨(R u88 Z1156 88),(R Z5156 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2087,Z5968,Z2087,Z2087⟩,⟨(R u49 Z2930 49),Z6891,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z480 u12 12),Z4020,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1369,(R Z5281 u84 84),Z1369,Z1369⟩,⟨Z2295,Z6152,Z2295,Z2295⟩,⟨Z3115,Z7164,Z3115,Z3115⟩⟩,⟨⟨Z682,(R (R Z4304 u22 22) u86 86),Z682,Z682⟩,⟨(R Z1522 u22 22),(R (R (R Z5372 u22 22) u86 86) u96 96),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6462,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7436,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7761 u118 118),(R u65 Z115 65)⟩,⟨Z922,(R (R (R Z4788 u22 22) u86 86) u96 96),Z922,Z922⟩,⟨Z1896,(R Z5755 u100 100),Z1896,Z1896⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6724 u40 40) u104 104),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z317 15),Z3764,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1235,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1235,Z1235⟩,⟨Z2138,Z6011,Z2138,Z2138⟩,⟨(R u122 Z3004 122),(R Z6990 u118 118),(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4174,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1399,(R (R Z5313 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2347,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z7234 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,Z4452,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5388 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6500,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R (R Z7636 u40 40) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3399,Z7679,(R u1 Z14 1)⟩,⟨(R u15 Z731 15),(R Z4572 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1730,(R (R Z5416 u22 22) u86 86),Z1730,Z1730⟩,⟨(R u113 Z2538 113),Z6551,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3652,(R (R Z7824 u40 40) u104 104),(R u76 Z172 76)⟩,⟨Z979,(R (R Z5075 u22 22) u86 86),Z979,Z979⟩,⟨Z1941,(R Z5798 u106 106),Z1941,Z1941⟩,⟨(R Z2778 u22 22),(R (R Z6786 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z380,Z3832,Z380,Z380⟩,⟨Z1289,(R Z5238 u84 84),Z1289,Z1289⟩,⟨Z2230,(R (R Z6076 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z7032 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4242 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1465,(R (R Z5338 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2367,(R (R Z6324 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R (R Z7705 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4628,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R (R Z5544 u100 100) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6610,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1065,(R Z5116 u96 96),Z1065,Z1065⟩,⟨(R Z2002 u40 40),Z5869,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,(R (R Z6841 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,(R (R Z5268 u84 84) u100 100),Z1326,Z1326⟩,⟨Z2254,Z6128,Z2254,Z2254⟩,⟨(R u122 Z3100 122),Z7132,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4278 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5359 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2396 u106 106),Z6428,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3257 127),Z7350,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z7743,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4698,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,(R (R Z5708 u96 96) u100 100),Z1834,Z1834⟩,⟨Z2666,Z6656,Z2666,Z2666⟩⟩,⟨⟨Z288,Z3742,Z288,Z288⟩,⟨(R u88 Z1162 88),(R Z5172 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2104,Z5984,Z2104,Z2104⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z484,(R Z4122 u84 84),Z484,Z484⟩,⟨Z1377,(R (R Z5292 u84 84) u106 106),Z1377,Z1377⟩,⟨Z2321,(R Z6172 u82 82),Z2321,Z2321⟩,⟨Z3124,(R Z7183 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z690,(R (R Z4312 u22 22) u86 86),Z690,Z690⟩,⟨Z1536,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1536,Z1536⟩,⟨(R Z2476 u40 40),(R (R Z6468 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3273 63),Z7456,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R (R Z7777 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z939,(R (R Z4797 u22 22) u86 86),Z939,Z939⟩,⟨Z1901,(R (R Z5768 u100 100) u106 106),Z1901,Z1901⟩,⟨(R u49 Z2701 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1256,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1256,Z1256⟩,⟨Z2145,(R Z6022 u118 118),Z2145,Z2145⟩,⟨(R u122 Z3013 122),Z6997,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1407,Z1407⟩,⟨Z2351,(R Z6216 u82 82),Z2351,Z2351⟩,⟨Z3177,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z712,(R Z4476 u100 100),Z712,Z712⟩,⟨(R Z1628 u24 24),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2518 49),(R (R Z6508 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3335,(R Z7641 u118 118),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7688,(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4584 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1737,Z5422,Z1737,Z1737⟩,⟨(R u49 Z2545 49),(R Z6562 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3665,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u1 Z200 1)⟩,⟨Z986,(R (R Z5079 u22 22) u86 86),Z986,Z986⟩,⟨Z1955,Z5805,Z1955,Z1955⟩,⟨(R u63 Z2815 63),Z6824,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3859,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1294,(R Z5249 u84 84),Z1294,Z1294⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨Z3068,(R (R Z7061 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4258 u22 22) u86 86),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1479,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1479,Z1479⟩,⟨Z2372,Z6334,Z2372,Z2372⟩,⟨(R u63 Z3241 63),(R Z7287 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,(R (R Z7714 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),(R Z4654 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R Z5550 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨(R Z1072 u86 86),(R Z5148 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),Z5906,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6865 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1335 u82 82),(R (R Z5272 u84 84) u100 100),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2265 u12 12),Z6136,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3107,Z7140,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1506,Z1506⟩,⟨(R Z2400 u106 106),Z6438,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3261 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,(R (R Z7749 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4716,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1844 u40 40),(R (R Z5714 u96 96) u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2671,(R Z6668 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R Z296 u86 86),Z3749,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1181,(R Z5177 u106 106),Z1181,Z1181⟩,⟨Z2109,Z5991,Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6972,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,⟨Z1389,(R (R Z5296 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2329,(R Z6188 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3137 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z694,Z4348,Z694,Z694⟩,⟨(R Z1549 u96 96),(R (R (R Z5380 u22 22) u86 86) u100 100),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2492,Z6476,Z2492,Z2492⟩,⟨(R u127 Z3293 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,Z7787,(R u65 Z130 65)⟩,⟨Z961,(R (R (R Z5057 u22 22) u84 84) u86 86),Z961,Z961⟩,⟨Z1918,(R (R Z5772 u100 100) u106 106),Z1918,Z1918⟩,⟨(R u49 Z2719 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1262,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1262,Z1262⟩,⟨Z2154,Z6042,Z2154,Z2154⟩,⟨(R u122 (R Z3017 u106 106) 122),(R (R Z7009 u40 40) u104 104),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4206 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1416,(R (R Z5325 u22 22) u86 86),Z1416,Z1416⟩,⟨Z2355,Z6264,Z2355,Z2355⟩,⟨(R Z3200 u58 58),(R Z7245 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z716,(R Z4518 u96 96),Z716,Z716⟩,⟨Z1659,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2526 113),Z6522,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z7647,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z7665 u118 118),(R u1 Z4 1)⟩,⟨Z721,(R Z4538 u96 96),Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5408 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6540,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z160,Z3641,(R (R Z7799 u40 40) u104 104),Z160⟩,⟨(R Z966 u84 84),(R (R Z5066 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5781 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2745 113),Z6767,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨Z1280,(R Z5222 u84 84),Z1280,Z1280⟩,⟨Z2210,Z6060,Z2210,Z2210⟩,⟨(R u63 Z3031 63),(R (R Z7017 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4220 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5330 u22 22) u86 86) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2360,Z6302,Z2360,Z2360⟩,⟨Z3213,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3463,Z7694,(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z4600,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨(R u113 Z2570 113),Z6584,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z218,Z3684,(R Z7849 u118 118),Z218⟩,⟨Z1038,(R (R Z5084 u22 22) u86 86),Z1038,Z1038⟩,⟨(R Z1972 u104 104),(R Z5838 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2841 127),Z6830,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1305,(R (R Z5260 u84 84) u96 96),Z1305,Z1305⟩,⟨Z2243,(R Z6102 u82 82),Z2243,Z2243⟩,⟨(R Z3092 u58 58),Z7113,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4264 u22 22) u86 86),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1492,(R (R Z5350 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2383,Z6410,Z2383,Z2383⟩,⟨(R u127 Z3250 127),Z7332,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z7724,(R u1 Z43 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4668 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1821,(R Z5606 u96 96),Z1821,Z1821⟩,⟨Z2647,(R (R Z6639 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z272 u22 22),Z3726,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1142,(R Z5153 u100 100),Z1142,Z1142⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R Z6879 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z465,Z4000,Z465,Z465⟩,⟨Z1356,(R (R Z5278 u84 84) u106 106),Z1356,Z1356⟩,⟨(R u76 Z2278 76),Z6146,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u122 Z3112 122),Z7159,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z669,(R (R Z4298 u22 22) u86 86),Z669,Z669⟩,⟨Z1516,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6454,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7395 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,Z7755,(R u1 Z102 1)⟩,⟨Z888,(R (R (R Z4768 u22 22) u84 84) u86 86),Z888,Z888⟩,⟨Z1892,(R Z5747 u96 96),Z1892,Z1892⟩,⟨(R Z2694 u100 100),(R Z6694 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3761,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z5193 u22 22) u84 84) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2134 u106 106),(R (R Z6004 u40 40) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 Z2995 122),Z6984,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4162 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1395,(R Z5307 u84 84),Z1395,Z1395⟩,⟨Z2343,(R Z6200 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R Z7227 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4436,Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5385 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6488 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R (R Z7615 u40 40) u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3394,(R (R Z7670 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z727 15),(R Z4560 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,(R (R Z5413 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6546,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3647,(R Z7813 u118 118),(R Z165 u12 12)⟩,⟨Z973,(R Z5072 u84 84),Z973,Z973⟩,⟨Z1932,(R Z5789 u106 106),Z1932,Z1932⟩,⟨(R Z2775 u22 22),Z6775,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3829,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1286,(R (R Z5228 u84 84) u106 106),Z1286,Z1286⟩,⟨Z2218,Z6070,Z2218,Z2218⟩,⟨(R u127 Z3050 127),Z7027,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4232 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1452,(R (R Z5335 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2364,Z6318,Z2364,Z2364⟩,⟨(R u122 Z3222 122),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,Z7700,(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4612,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,(R (R Z5532 u96 96) u100 100),Z1787,Z1787⟩,⟨(R u49 Z2598 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),(R Z5091 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5849 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),Z6835,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1320,(R (R Z5265 u84 84) u96 96),Z1320,Z1320⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3096,Z7125,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R (R Z5354 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2390,(R (R Z6422 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z7345,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R (R Z7734 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4688,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1828,(R (R Z5653 u96 96) u100 100),Z1828,Z1828⟩,⟨Z2658,(R (R Z6644 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨Z282,Z3738,Z282,Z282⟩,⟨(R u88 Z1158 88),(R Z5158 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2089,Z5979,Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4024 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1371,(R Z5283 u84 84),Z1371,Z1371⟩,⟨Z2300,Z6154,Z2300,Z2300⟩,⟨Z3116,(R Z7165 u118 118),Z3116,Z3116⟩⟩,⟨⟨Z683,(R (R Z4306 u22 22) u86 86),Z683,Z683⟩,⟨(R Z1525 u22 22),(R (R (R Z5373 u22 22) u86 86) u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6464,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7437 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R Z7764 u118 118),(R u65 Z116 65)⟩,⟨Z923,(R (R (R Z4789 u22 22) u86 86) u100 100),Z923,Z923⟩,⟨Z1897,(R Z5756 u100 100),Z1897,Z1897⟩,⟨(R (R Z2698 u84 84) u100 100),Z6726,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3765,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1236,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1236,Z1236⟩,⟨Z2140,Z6012,Z2140,Z2140⟩,⟨(R u122 Z3006 122),Z6993,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4176,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,(R (R Z5314 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2348,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7235 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,Z4454,Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5389 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6504,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z7638,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R Z7680 u118 118),(R u1 Z16 1)⟩,⟨(R u15 Z735 15),(R Z4576 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1734,(R (R Z5417 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u113 Z2540 113),Z6552,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3654,(R (R (R Z7825 u40 40) u104 104) u118 118),(R u76 Z178 76)⟩,⟨Z980,(R (R Z5076 u22 22) u86 86),Z980,Z980⟩,⟨Z1942,(R Z5800 u106 106),Z1942,Z1942⟩,⟨(R Z2779 u22 22),(R (R Z6811 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u88 Z382 88),Z3837,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1290,(R Z5245 u84 84),Z1290,Z1290⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨(R u127 Z3061 127),(R Z7042 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4246 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1470,(R (R Z5339 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2368,Z6326,Z2368,Z2368⟩,⟨(R u63 Z3235 63),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7706,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z4632,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z5545 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6612,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3710,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1069,(R Z5128 u100 100),Z1069,Z1069⟩,⟨Z2015,Z5879,Z2015,Z2015⟩,⟨Z2860,(R (R Z6849 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 Z1327 122),(R (R Z5269 u84 84) u100 100),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨Z2256,Z6130,Z2256,Z2256⟩,⟨(R u122 Z3101 122),Z7133,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4280 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1501,(R (R Z5361 u22 22) u86 86),Z1501,Z1501⟩,⟨(R Z2397 u106 106),Z6432,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3258 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,Z7744,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4700,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1838,(R (R (R Z5710 u96 96) u100 100) u106 106),Z1838,Z1838⟩,⟨Z2667,Z6658,Z2667,Z2667⟩⟩,⟨⟨Z291,Z3743,Z291,Z291⟩,⟨(R u88 Z1165 88),(R Z5173 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2105,Z5986,Z2105,Z2105⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z6925 u40 40) u104 104),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4124 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1382,(R (R Z5293 u84 84) u106 106),Z1382,Z1382⟩,⟨Z2326,(R Z6176 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R Z7184 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,Z4320,Z691,Z691⟩,⟨Z1545,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1545,Z1545⟩,⟨Z2477,Z6471,Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R (R Z7461 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R (R Z7778 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z940,(R (R Z4798 u22 22) u86 86),Z940,Z940⟩,⟨Z1906,(R (R Z5769 u100 100) u106 106),Z1906,Z1906⟩,⟨(R u49 Z2705 49),(R Z6748 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3793,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1257,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1257,Z1257⟩,⟨Z2147,(R Z6024 u118 118),Z2147,Z2147⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6999 u118 118),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1409,(R (R Z5318 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2352,(R Z6220 u82 82),Z2352,Z2352⟩,⟨Z3186,(R Z7242 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z713,Z4480,Z713,Z713⟩,⟨Z1629,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2521 49),Z6512,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3341,Z7644,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z7689,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),Z4592,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5424 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2547 49),(R Z6564 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3668,Z7833,(R u1 Z201 1)⟩,⟨Z990,(R (R Z5080 u22 22) u86 86),Z990,Z990⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨(R u63 Z2826 63),Z6825,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3860,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1296,(R (R Z5251 u84 84) u106 106),Z1296,Z1296⟩,⟨Z2238,Z6086,Z2238,Z2238⟩,⟨Z3071,(R (R Z7100 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4259 u22 22) u86 86),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1480,(R (R Z5343 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2376,(R Z6342 u118 118),Z2376,Z2376⟩,⟨(R u63 Z3244 63),(R (R Z7288 u82 82) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R (R Z7715 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R Z4656 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z5551,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,⟨(R Z1074 u86 86),(R Z5149 u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),Z5915,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z6866 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R (R Z5273 u84 84) u100 100),Z1341,Z1341⟩,⟨(R Z2266 u12 12),Z6138,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u122 Z3108 122),(R (R Z7145 u40 40) u104 104),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1507,Z1507⟩,⟨Z2401,(R Z6442 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3262 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R (R Z7750 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R Z5715 u96 96) u100 100),Z1871,Z1871⟩,⟨Z2672,Z6674,Z2672,Z2672⟩⟩,⟨⟨(R Z297 u86 86),Z3756,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 Z1218 88),Z5183,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2122,Z5992,Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6974,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4146 u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1390,(R (R Z5297 u84 84) u106 106),Z1390,Z1390⟩,⟨Z2330,(R Z6190 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R Z7197 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z4352,Z695,Z695⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z5381 u22 22) u86 86) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2493,Z6478,Z2493,Z2493⟩,⟨(R u127 Z3295 127),(R (R Z7581 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3633,(R Z7789 u118 118),Z139⟩,⟨Z962,(R Z5061 u84 84),Z962,Z962⟩,⟨Z1919,(R Z5774 u100 100),Z1919,Z1919⟩,⟨(R u113 Z2738 113),(R Z6759 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1264,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1264,Z1264⟩,⟨(R Z2157 u58 58),Z6050,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4210 u84 84) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1418 u12 12),(R (R Z5326 u22 22) u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2356,(R (R Z6266 u40 40) u104 104),Z2356,Z2356⟩,⟨Z3201,(R (R Z7246 u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z717,(R Z4520 u96 96),Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5403 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6528 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z7649,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R (R Z7667 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z722,(R Z4542 u96 96),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5410 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3642,(R (R Z7800 u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R Z967 u84 84),(R Z5069 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1929,(R Z5783 u100 100),Z1929,Z1929⟩,⟨(R Z2750 u118 118),Z6768,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z364,Z3823,Z364,Z364⟩,⟨Z1282,(R Z5223 u84 84),Z1282,Z1282⟩,⟨Z2212,Z6062,Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4222 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1436 76),(R (R Z5331 u22 22) u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2361,Z6304,Z2361,Z2361⟩,⟨(R u122 Z3215 122),(R Z7260 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,(R Z7695 u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),Z4604,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,(R Z5514 u106 106),Z1770,Z1770⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6588,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1044 u22 22),(R (R Z5085 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5843 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z6832 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1315,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1315,Z1315⟩,⟨Z2244,(R Z6104 u82 82),Z2244,Z2244⟩,⟨(R Z3093 u58 58),Z7115,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4266 u22 22) u86 86),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1493,(R (R Z5351 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2384,Z6412,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,Z7727,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,(R Z5607 u96 96),Z1822,Z1822⟩,⟨Z2652,(R (R Z6640 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z273 u22 22),Z3729,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1153 u24 24),(R Z5154 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,(R Z5962 u82 82),Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R Z6881 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z469,(R Z4012 u100 100),Z469,Z469⟩,⟨Z1364,(R Z5279 u84 84),Z1364,Z1364⟩,⟨(R u76 Z2287 76),Z6148,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u122 Z3113 122),(R Z7161 u118 118),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z671,(R (R Z4300 u22 22) u86 86),Z671,Z671⟩,⟨Z1519,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6456,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z7423,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3598,(R Z7757 u118 118),(R u1 Z103 1)⟩,⟨(R Z889 u22 22),(R (R Z4777 u84 84) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1893,(R Z5750 u96 96),Z1893,Z1893⟩,⟨(R Z2695 u84 84),Z6713,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z5194 u22 22) u84 84) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2135,Z6006,Z2135,Z2135⟩,⟨(R u122 Z2998 122),(R (R Z6985 u40 40) u104 104),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨Z1396,(R Z5308 u84 84),Z1396,Z1396⟩,⟨Z2344,(R Z6204 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4440,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5386 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u104 104),Z6494,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3395,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u1 Z10 1)⟩,⟨(R u15 Z728 15),(R (R Z4564 u100 100) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1723,(R (R Z5414 u22 22) u86 86),Z1723,Z1723⟩,⟨(R u113 Z2536 113),Z6548,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3649,(R (R Z7820 u40 40) u104 104),(R Z166 u12 12)⟩,⟨Z974,(R (R Z5073 u22 22) u86 86),Z974,Z974⟩,⟨Z1933,(R Z5796 u106 106),Z1933,Z1933⟩,⟨(R Z2776 u22 22),Z6776,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3830,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1287,(R (R Z5236 u84 84) u96 96),Z1287,Z1287⟩,⟨Z2223,(R (R Z6074 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u127 Z3051 127),Z7028,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4234 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1456,(R (R Z5336 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2365,(R (R Z6322 u40 40) u104 104),Z2365,Z2365⟩,⟨(R Z3227 u118 118),(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,Z7701,(R u65 Z30 65)⟩,⟨(R u79 Z752 79),Z4616,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,(R Z5533 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,Z5102,Z1063,Z1063⟩,⟨Z1977,(R Z5850 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6836,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 Z1321 122),(R (R Z5266 u84 84) u96 96),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2250,Z6122,Z2250,Z2250⟩,⟨(R Z3097 u58 58),(R (R Z7130 u40 40) u104 104),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1497,Z1497⟩,⟨Z2394,(R (R Z6423 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u127 Z3255 127),(R (R Z7346 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R (R Z7741 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u79 Z793 79),Z4694,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1832,(R Z5663 u100 100),Z1832,Z1832⟩,⟨Z2664,(R (R (R Z6647 u40 40) u104 104) u118 118),Z2664,Z2664⟩⟩,⟨⟨Z284,Z3739,Z284,Z284⟩,⟨(R u88 Z1159 88),Z5160,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2095,Z5980,Z2095,Z2095⟩,⟨(R Z2935 u58 58),Z6896,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R Z482 u12 12),Z4028,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1375,(R Z5284 u84 84),Z1375,Z1375⟩,⟨Z2318,Z6158,Z2318,Z2318⟩,⟨Z3117,(R Z7177 u82 82),Z3117,Z3117⟩⟩,⟨⟨Z688,(R (R Z4308 u22 22) u86 86),Z688,Z688⟩,⟨Z1532,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1532,Z1532⟩,⟨Z2454,(R (R Z6466 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7766 u118 118),(R u65 Z117 65)⟩,⟨Z934,(R (R Z4790 u22 22) u86 86),Z934,Z934⟩,⟨Z1899,(R Z5757 u100 100),Z1899,Z1899⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6731 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3767,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1247,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1247,Z1247⟩,⟨Z2141,Z6018,Z2141,Z2141⟩,⟨(R u122 Z3009 122),(R (R Z6994 u40 40) u104 104),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4178,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,(R (R Z5315 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2349,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3166 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,Z4456,Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5393 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7639,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7682,(R u1 Z18 1)⟩,⟨(R u15 Z739 15),(R Z4580 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1735,Z5419,Z1735,Z1735⟩,⟨(R u49 Z2542 49),Z6554,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3656,(R (R Z7827 u40 40) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z984,(R (R (R Z5077 u22 22) u86 86) u96 96),Z984,Z984⟩,⟨Z1943,(R Z5801 u106 106),Z1943,Z1943⟩,⟨Z2806,Z6818,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z385 88),Z3854,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1291,(R (R Z5247 u84 84) u96 96),Z1291,Z1291⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨(R u127 Z3062 127),(R Z7043 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4250 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1471,(R (R Z5340 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2369,Z6330,Z2369,Z2369⟩,⟨(R u63 Z3237 63),(R Z7278 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7710 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4636,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,(R Z5546 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6616,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R (R Z5138 u96 96) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,Z5883,Z2016,Z2016⟩,⟨Z2870,(R (R Z6856 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u122 Z1330 122),(R (R (R Z5270 u84 84) u100 100) u106 106),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2259,Z6132,Z2259,Z2259⟩,⟨Z3105,(R Z7135 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4282 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R (R Z5362 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2398,Z6434,Z2398,Z2398⟩,⟨(R u127 Z3259 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3572,(R Z7746 u118 118),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1840 u40 40),(R (R Z5712 u96 96) u100 100),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2669,Z6660,Z2669,Z2669⟩⟩,⟨⟨(R Z294 u86 86),Z3745,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1171,(R Z5174 u106 106),Z1171,Z1171⟩,⟨Z2107,Z5988,Z2107,Z2107⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z6964 u40 40) u104 104),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4126 u22 22) u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1383,(R (R Z5294 u84 84) u106 106),Z1383,Z1383⟩,⟨Z2327,(R Z6184 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z692,Z4336,Z692,Z692⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5378 u22 22) u86 86) u100 100),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2478 u40 40),Z6472,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R (R Z7779 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z941,(R (R Z4849 u96 96) u100 100),Z941,Z941⟩,⟨Z1907,(R (R Z5770 u100 100) u106 106),Z1907,Z1907⟩,⟨(R u49 Z2706 49),(R Z6752 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1259,Z1259⟩,⟨Z2149,Z6030,Z2149,Z2149⟩,⟨(R u122 (R Z3015 u106 106) 122),(R (R Z7002 u40 40) u104 104),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4202 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1412,Z1412⟩,⟨Z2353,(R Z6222 u82 82),Z2353,Z2353⟩,⟨Z3192,(R Z7243 u82 82),Z3192,Z3192⟩⟩,⟨⟨Z714,Z4500,Z714,Z714⟩,⟨(R Z1630 u24 24),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2524 49),Z6516,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R Z7645 u40 40) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R (R Z7690 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R Z4593 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1761 u100 100),Z5452,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2548 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3670,(R Z7835 u118 118),(R u1 Z206 1)⟩,⟨(R Z995 u24 24),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1959,Z5810,Z1959,Z1959⟩,⟨(R u127 Z2834 127),Z6826,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3861,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1299,(R Z5257 u84 84),Z1299,Z1299⟩,⟨Z2240,Z6090,Z2240,Z2240⟩,⟨Z3079,Z7108,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4260 u22 22) u86 86),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1481,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1481,Z1481⟩,⟨Z2377,Z6402,Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R (R (R Z7716 u40 40) u104 104) u118 118),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R Z4658 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z5553,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3721,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1075,(R (R Z5150 u100 100) u106 106),Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z5956,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2903 88),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3950,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,(R (R Z5274 u84 84) u100 100),Z1343,Z1343⟩,⟨(R Z2267 u12 12),(R (R Z6142 u40 40) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u122 Z3109 122),(R (R Z7154 u40 40) u104 104),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4290 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R (R Z7751 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z885 u22 22),Z4726,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1873,(R (R Z5716 u96 96) u100 100),Z1873,Z1873⟩,⟨Z2673,(R Z6682 u118 118),Z2673,Z2673⟩⟩,⟨⟨(R Z298 u86 86),Z3758,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5186,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2130 u106 106),Z5998,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4152 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1392,(R Z5299 u84 84),Z1392,Z1392⟩,⟨Z2338,(R Z6192 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z7216 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,Z4356,Z702,Z702⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5382 u22 22) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2501 u104 104),Z6480,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3296 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R Z7792 u118 118),Z141⟩,⟨Z963,(R (R Z5062 u84 84) u96 96),Z963,Z963⟩,⟨Z1920,(R Z5775 u100 100),Z1920,Z1920⟩,⟨(R u113 Z2739 113),(R Z6760 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1265,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1265,Z1265⟩,⟨(R Z2159 u58 58),Z6052,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3023 63),Z7012,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4214 u84 84) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1420 u12 12),(R (R Z5327 u22 22) u86 86),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2357,(R (R Z6267 u40 40) u104 104),Z2357,Z2357⟩,⟨(R Z3203 u58 58),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z718,(R Z4522 u96 96),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5404 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6534,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7650 u118 118),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R (R Z7668 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z723,(R Z4550 u96 96),Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5411 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3644,(R (R (R Z7801 u40 40) u104 104) u118 118),(R Z163 u12 12)⟩,⟨Z969,(R Z5070 u84 84),Z969,Z969⟩,⟨Z1930,(R Z5784 u100 100),Z1930,Z1930⟩,⟨Z2767,(R (R Z6772 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R Z375 u40 40),Z3826,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1283,(R (R Z5225 u84 84) u100 100),Z1283,Z1283⟩,⟨Z2214,Z6064,Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4226 u84 84) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5333 u22 22) u86 86) u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2362,Z6310,Z2362,Z2362⟩,⟨(R u122 Z3216 122),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R (R Z7698 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z749 79),Z4606,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R Z5522 u100 100),Z1783,Z1783⟩,⟨Z2594,(R Z6596 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1045 u22 22),(R (R Z5086 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5845 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6833,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,(R (R Z5262 u84 84) u96 96),Z1317,Z1317⟩,⟨Z2245,Z6107,Z2245,Z2245⟩,⟨(R Z3094 u58 58),(R (R Z7121 u40 40) u104 104),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z618,(R (R Z4268 u22 22) u86 86),Z618,Z618⟩,⟨Z1494,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1494,Z1494⟩,⟨Z2388,Z6416,Z2388,Z2388⟩,⟨(R u127 Z3252 127),Z7338,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3539,(R Z7730 u118 118),(R u1 Z45 1)⟩,⟨(R u79 Z788 79),Z4680,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1826,(R (R Z5610 u100 100) u106 106),Z1826,Z1826⟩,⟨Z2653,(R (R Z6642 u40 40) u104 104),Z2653,Z2653⟩⟩,⟨⟨Z275,Z3733,Z275,Z275⟩,⟨(R Z1154 u24 24),(R Z5155 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,(R Z5964 u82 82),Z2086,Z2086⟩,⟨(R u49 Z2929 49),(R Z6884 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z478,Z4016,Z478,Z478⟩,⟨Z1366,(R Z5280 u84 84),Z1366,Z1366⟩,⟨(R (R Z2289 u100 100) u106 106),Z6150,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3114,Z7163,Z3114,Z3114⟩⟩,⟨⟨Z676,(R (R Z4302 u22 22) u86 86),Z676,Z676⟩,⟨(R Z1521 u22 22),(R (R (R Z5371 u22 22) u86 86) u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6460,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,Z7759,(R u1 Z104 1)⟩,⟨Z917,(R (R Z4786 u22 22) u86 86),Z917,Z917⟩,⟨Z1894,(R (R Z5754 u100 100) u106 106),Z1894,Z1894⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6714 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5195 u22 22) u84 84) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2137,Z6008,Z2137,Z2137⟩,⟨(R u122 Z3002 122),Z6987,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R Z5309 u84 84),Z1398,Z1398⟩,⟨Z2345,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7233 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,(R Z4444 u106 106),Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5387 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6496,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z7624,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3397,Z7673,(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R Z4568 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1729,(R (R Z5415 u22 22) u86 86),Z1729,Z1729⟩,⟨(R u113 Z2537 113),Z6550,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3651,(R (R (R Z7821 u40 40) u104 104) u118 118),(R Z167 u12 12)⟩,⟨Z978,(R (R Z5074 u22 22) u86 86),Z978,Z978⟩,⟨Z1934,(R Z5797 u106 106),Z1934,Z1934⟩,⟨(R Z2777 u22 22),(R Z6777 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3831,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1288,(R (R Z5237 u84 84) u100 100),Z1288,Z1288⟩,⟨Z2224,(R (R Z6075 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R Z7029 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4238 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1464,(R (R Z5337 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2366,(R (R Z6323 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u63 Z3233 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,Z7702,(R u65 Z31 65)⟩,⟨(R u79 Z753 79),(R Z4624 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,(R Z5542 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z6608,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1064,(R Z5105 u100 100),Z1064,Z1064⟩,⟨(R Z2001 u40 40),Z5865,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,Z6839,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 Z1324 122),(R (R Z5267 u84 84) u96 96),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2253,Z6124,Z2253,Z2253⟩,⟨(R u122 Z3099 122),Z7131,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5358 u22 22) u86 86),Z1499,Z1499⟩,⟨(R Z2395 u106 106),(R (R Z6424 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3256 127),Z7348,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z7742,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4696,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1833,(R Z5670 u100 100),Z1833,Z1833⟩,⟨Z2665,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2665,Z2665⟩⟩,⟨⟨Z286,Z3741,Z286,Z286⟩,⟨(R u88 Z1161 88),Z5161,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,Z5982,Z2096,Z2096⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6907 u82 82),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z483 u12 12),Z4032,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1376,(R (R Z5285 u84 84) u106 106),Z1376,Z1376⟩,⟨Z2319,(R Z6162 u118 118),Z2319,Z2319⟩,⟨Z3122,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3122,Z3122⟩⟩,⟨⟨Z689,(R (R Z4310 u22 22) u86 86),Z689,Z689⟩,⟨Z1533,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1533,Z1533⟩,⟨(R Z2475 u40 40),(R (R Z6467 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3272 63),Z7448,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R (R Z7776 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z935,(R (R Z4795 u22 22) u86 86),Z935,Z935⟩,⟨Z1900,(R Z5759 u100 100),Z1900,Z1900⟩,⟨Z2700,Z6737,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1248,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1248,Z1248⟩,⟨Z2143,Z6019,Z2143,Z2143⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6996,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4186,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1405,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1405,Z1405⟩,⟨Z2350,(R Z6212 u82 82),Z2350,Z2350⟩,⟨Z3175,(R Z7238 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z711,(R Z4470 u96 96),Z711,Z711⟩,⟨(R Z1627 u24 24),(R (R Z5396 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2515 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z7640,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R Z7685 u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4582 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1736,(R Z5420 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2544 49),Z6556,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z194,Z3661,(R (R (R Z7828 u40 40) u104 104) u118 118),Z194⟩,⟨Z985,(R (R (R Z5078 u22 22) u86 86) u100 100),Z985,Z985⟩,⟨Z1944,Z5803,Z1944,Z1944⟩,⟨(R u63 Z2814 63),(R (R Z6822 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z390,Z3858,Z390,Z390⟩,⟨Z1293,(R (R Z5248 u84 84) u100 100),Z1293,Z1293⟩,⟨Z2236,Z6082,Z2236,Z2236⟩,⟨(R u127 Z3063 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4254 u22 22) u86 86),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1478,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1478,Z1478⟩,⟨Z2370,Z6332,Z2370,Z2370⟩,⟨(R u63 Z3238 63),(R Z7284 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7713 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),(R Z4652 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z5547 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3716,Z244,Z244⟩,⟨(R Z1071 u86 86),(R Z5143 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2019,(R Z5886 u82 82),Z2019,Z2019⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6864 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u122 Z1333 122),(R (R Z5271 u84 84) u100 100),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨(R Z2264 u12 12),Z6134,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3106,(R (R Z7138 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4284 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),Z1504,Z1504⟩,⟨(R Z2399 u106 106),Z6436,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7748 u40 40) u104 104),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4712,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1843 u40 40),(R (R Z5713 u96 96) u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2670,(R Z6666 u118 118),Z2670,Z2670⟩⟩,⟨⟨Z295,Z3746,Z295,Z295⟩,⟨Z1174,(R Z5176 u106 106),Z1174,Z1174⟩,⟨Z2108,Z5990,Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6971,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4140,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1388,(R (R Z5295 u84 84) u106 106),Z1388,Z1388⟩,⟨Z2328,(R Z6186 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3136 63),(R Z7194 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z693,(R Z4344 u106 106),Z693,Z693⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5379 u22 22) u86 86) u100 100),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2479 u40 40),Z6474,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3292 127),Z7567,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u65 Z129 65)⟩,⟨Z960,(R Z4864 u100 100),Z960,Z960⟩,⟨Z1911,(R (R Z5771 u100 100) u106 106),Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R Z6753 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1260,Z1260⟩,⟨Z2151,(R Z6036 u82 82),Z2151,Z2151⟩,⟨(R u122 (R Z3016 u106 106) 122),Z7004,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4204 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1415 u12 12),(R (R Z5323 u22 22) u86 86),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2354,(R (R Z6228 u82 82) u118 118),Z2354,Z2354⟩,⟨Z3197,(R Z7244 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z715,Z4510,Z715,Z715⟩,⟨(R Z1631 u24 24),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),Z6520,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7646,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z7692,(R u65 Z23 65)⟩,⟨(R u79 Z745 79),(R Z4594 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5509,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2551 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3682,Z7843,(R u1 Z211 1)⟩,⟨Z1023,(R (R Z5082 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1968,Z5812,Z1968,Z1968⟩,⟨(R u127 Z2837 127),(R Z6827 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3863,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1300,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1300,Z1300⟩,⟨Z2241,(R Z6094 u118 118),Z2241,Z2241⟩,⟨Z3080,(R (R Z7111 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4262 u22 22) u86 86),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1482,(R (R Z5346 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2378,Z6404,Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z7296,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7720,(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R Z4660 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5572,Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3722,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1129,(R Z5151 u100 100),Z1129,Z1129⟩,⟨(R Z2028 u104 104),Z5958,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6875,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z455,(R (R Z3986 u22 22) u86 86),Z455,Z455⟩,⟨Z1345,(R (R Z5275 u84 84) u100 100),Z1345,Z1345⟩,⟨Z2274,(R (R Z6143 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u122 Z3110 122),(R (R Z7155 u40 40) u104 104),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4294 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1512,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6450,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z7389,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u1 Z92 1)⟩,⟨(R Z886 u22 22),(R (R Z4752 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1885,(R Z5723 u96 96),Z1885,Z1885⟩,⟨Z2678,(R Z6684 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R Z299 u86 86),Z3759,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5189,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2131 u106 106),Z6000,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6980 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4154,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1393,(R Z5301 u84 84),Z1393,Z1393⟩,⟨Z2339,(R Z6194 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,(R Z4378 u96 96),Z703,Z703⟩,⟨Z1553,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1553,Z1553⟩,⟨(R Z2502 u104 104),Z6482,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3298 127),Z7592,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z147,Z3637,(R (R Z7797 u40 40) u104 104),Z147⟩,⟨(R Z964 u84 84),(R (R Z5063 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1922,(R Z5777 u100 100),Z1922,Z1922⟩,⟨(R u113 Z2743 113),(R Z6761 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z349,Z3814,Z349,Z349⟩,⟨Z1273,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1273,Z1273⟩,⟨Z2191,Z6054,Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z7014 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4216 u84 84) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1423 76),(R (R Z5328 u22 22) u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2358,(R (R Z6268 u40 40) u104 104),Z2358,Z2358⟩,⟨(R u122 Z3209 122),(R Z7254 u82 82),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z719,(R (R Z4526 u96 96) u106 106),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6536,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3366,(R (R Z7653 u40 40) u104 104),Z3366,Z3366⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31869 ok31869)
