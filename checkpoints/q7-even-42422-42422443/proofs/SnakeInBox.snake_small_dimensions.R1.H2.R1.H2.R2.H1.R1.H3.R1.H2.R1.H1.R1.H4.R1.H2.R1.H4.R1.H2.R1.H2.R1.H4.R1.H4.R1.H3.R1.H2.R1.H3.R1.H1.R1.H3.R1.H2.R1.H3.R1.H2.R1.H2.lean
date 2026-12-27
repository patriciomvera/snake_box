import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s23594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9664151568) (lf 90117) (lf 90117)) (node (lf 16711622839) (lf 8855446081551400173658) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 891794097328144404) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 1206973497100812292) (lf 927837185984806952) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 5973286983) (lf 134148203995172) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930667) (lf 127550328799268) (lf 68727060930667) (lf 68727060930667)) (lf 3277139)) (node (node (lf 3959660571) (lf 123156980039726) (lf 3959660571) (lf 3959660571)) (node (lf 62127843434513) (lf 7248412735) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147495) (lf 108857020432426) (lf 8121147495) (lf 8121147495)) (lf 3441021)) (node (node (lf 88859811120682653817520134) (lf 131954818023496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003542139091) (lf 1098976173398310924) (lf 138003542139091) (lf 138003542139091)) (node (lf 974943) (lf 972886377069412422) (lf 974943) (lf 974943)) (lf 123156241842234))) (node (node (node (lf 7158066364012550996100) (lf 117657408552976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 581699) (lf 107764957872140) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 91264834125860) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 13892706443) (lf 123151745286184) (lf 13892706443) (lf 13892706443)) (node (lf 118760746303684) (lf 122610311200810) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194319) (lf 882796790993469478) (lf 16175194319) (lf 16175194319)) (lf 3293533)) (node (node (lf 221199) (lf 524346) (lf 221199) (lf 221199)) (node (lf 12470512453668770955282) (lf 1098999263142862940) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 101167015788594) (lf 2039929) (lf 2039929)) (lf 900809545336029200)) (node (node (lf 10994736874783047434250) (lf 1080977173957705806) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1567320846489067610) (lf 111056043720716) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067553) (lf 972888577434910794) (lf 8658067553) (lf 8658067553)) (lf 1080973872671359048))) (node (node (node (lf 188423) (lf 113254932480028) (lf 188423) (lf 188423)) (node (lf 125907840311429) (lf 860278798225293332) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 945853783786012708) (lf 66528037642343) (lf 66528037642343)) (lf 3440961)) (node (node (lf 5570207763) (lf 13825065000) (lf 5570207763) (lf 5570207763)) (node (lf 129207314800843) (lf 891820484734795844) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323209296) (lf 891803991053746214) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309929)) (node (node (lf 1318945) (lf 117661435084864) (lf 1318945) (lf 1318945)) (node (lf 119311441649815) (lf 1044916484389896204) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 1044943977549987910) (lf 136905641107641) (lf 136905641107641)) (lf 123156241842204)) (node (node (lf 16107552912) (lf 131955086557296) (lf 16107552912) (lf 16107552912)) (node (lf 1827031) (lf 134148204101644) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 1044950569519480914) (lf 3227907) (lf 3227907)) (lf 16107044899))) (node (node (node (lf 598033) (lf 1080973869248479260) (lf 598033) (lf 598033)) (node (lf 113812943986823) (lf 111057050353700) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 107757508788260) (lf 136904835899593) (lf 136904835899593)) (lf 3342663)) (node (node (lf 1237015) (lf 123153624596520) (lf 1237015) (lf 1237015)) (node (lf 100949364644900102929465414) (lf 1044943972181205062) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315731) (lf 1044932977064558634) (lf 16846315731) (lf 16846315731)) (lf 3277173)) (node (node (lf 352291) (lf 1080987063388209216) (lf 352291) (lf 352291)) (node (lf 12691900407449987498056) (lf 101166210138124) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8255266875) (lf 120958627971164) (lf 8255266875) (lf 8255266875)) (lf 131952334995496)) (node (node (lf 134152768077972) (lf 14362312790) (lf 134152768077972) (lf 134152768077972)) (node (lf 942183) (lf 747678909252026388) (lf 942183) (lf 942183)) (lf 3326221) (lf 900799095143366672)))) (node (node (node (node (lf 155659) (lf 109960827043856) (lf 155659) (lf 155659)) (node (lf 11585104751532957843482) (lf 1117024657305698416) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258149) (lf 990873288056635412) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 1171471) (lf 100059853537320) (lf 1171471) (lf 1171471)) (node (lf 5436416069) (lf 945860936248999974) (lf 5436416069) (lf 5436416069)) (node (lf 1639378441600868458) (lf 115455969345572) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424599)) (node (node (lf 14698111115) (lf 8855446057362144362542) (lf 14698111115) (lf 14698111115)) (node (lf 62128917192721) (lf 134148203995216) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 1098989367538040874) (lf 7986667575) (lf 7986667575)) (lf 3383707)) (node (node (lf 819750800901554310) (lf 8265105225299742343240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 138003407855819) (lf 115461069619212) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 8560235114981610897478) (lf 2105583) (lf 2105583)) (lf 109955995164736))) (node (node (node (lf 303109) (lf 136349106503696) (lf 303109) (lf 303109)) (node (lf 1630403) (lf 111063492804620) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1098969576328445988) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 1187857) (lf 13422362664) (lf 1187857) (lf 1187857)) (node (lf 1663051) (lf 1004423675128807474) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 1044926379994726438) (lf 16040911055) (lf 16040911055)) (lf 3440993)) (node (node (lf 1319067) (lf 16107044922) (lf 1319067) (lf 1319067)) (node (lf 133605092909203) (lf 134148204101727) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515496) (lf 97863783284786) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1080953530431176720)) (node (node (lf 61026049777679) (lf 16107798640) (lf 61026049777679) (lf 61026049777679)) (node (lf 123160135155916) (lf 120952453726220) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034753) (lf 115455969345616) (lf 8658034753) (lf 8658034753)) (lf 123158993854560))) (node (node (node (lf 4765048839) (lf 136347495235612) (lf 4765048839) (lf 4765048839)) (node (lf 1026930679425286276) (lf 1004423673115541524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642281) (lf 1098976173398310948) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 10403094675) (lf 113258019799080) (lf 10403094675) (lf 10403094675)) (node (lf 8634004080183119200394) (lf 945863680263340100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 1044926379995037734) (lf 1990771) (lf 1990771)) (lf 3260781)) (node (node (lf 6509830173) (lf 13825065024) (lf 6509830173) (lf 6509830173)) (node (lf 8191327264458147414166) (lf 2818867212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 1044946176573243466) (lf 136904835801273) (lf 136904835801273)) (lf 10939269160)) (node (node (lf 11289920815357025861650) (lf 131955220676686) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 106390194929471084095537184) (lf 101165002162196) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 1044953868054364248) (lf 3293443) (lf 3293443)) (lf 1335420))) (node (node (node (lf 1006739467) (lf 13825064988) (lf 1006739467) (lf 1006739467)) (node (lf 118211393151111) (lf 115461539381284) (lf 118211393151111) (lf 118211393151111)) (node (lf 1080992019110461640) (lf 1098986069003108388) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342667)) (node (node (lf 712727) (lf 900815587818029102) (lf 712727) (lf 712727)) (node (lf 131405532717255) (lf 111057050402890) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 12348686378) (lf 2007157) (lf 2007157)) (lf 3277175)) (node (node (lf 1315073083908046852) (lf 981896882375311432) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 136904298930377) (lf 1044926379994693644) (lf 136904298930377) (lf 136904298930377)) (node (lf 138004951548122) (lf 891820483728162884) (lf 138004951548122) (lf 138004951548122)) (lf 100066497347638)) (node (node (lf 11437260579116744491030) (lf 14630748250) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 106994141370981130044981282) (lf 81369229508628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461) (lf 79173158928400)))) (node (node (node (node (lf 1204357) (lf 927853683088670736) (lf 1204357) (lf 1204357)) (node (lf 516143) (lf 115461539487826) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 8560235087493820203028) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 5301723147) (lf 13690683432) (lf 5301723147) (lf 5301723147)) (node (lf 5973352521) (lf 1098969576328912934) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 1098997064119549988) (lf 7584211023) (lf 7584211023)) (lf 3227993)) (node (node (lf 51129237020685) (lf 918844287360761910) (lf 51129237020685) (lf 51129237020685)) (node (lf 12396716473473078722576) (lf 1098993765584724050) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16712130775) (lf 7248412714) (lf 16712130775) (lf 16712130775)) (lf 100066497421366)) (node (node (lf 8486322024707295297670) (lf 9150566955237920948296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224371956933029675162) (lf 12348915724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 1044943972449714246) (lf 2056383) (lf 2056383)) (lf 117658683621440))) (node (node (node (lf 4630618117) (lf 981863891926204432) (lf 4630618117) (lf 4630618117)) (node (lf 1459221259681833026) (lf 120959097602060) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257831) (lf 111055640805412) (lf 15638257831) (lf 15638257831)) (lf 3359035)) (node (node (lf 5435957261) (lf 109959484866600) (lf 5435957261) (lf 5435957261)) (node (lf 12175328519691862294538) (lf 12819300432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 882806693175001126) (lf 1974385) (lf 1974385)) (lf 3162467)) (node (node (lf 1269911) (lf 13422362688) (lf 1269911) (lf 1269911)) (node (lf 1089990970752647314) (lf 101165002031116) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775456473) (lf 891820490707484740) (lf 136905775456473) (lf 136905775456473)) (lf 4496621596)) (node (node (lf 11745419407) (lf 1008923977966157910) (lf 11745419407) (lf 11745419407)) (node (lf 15034196172) (lf 1044950569250865164) (lf 15034196172) (lf 15034196172)) (node (lf 17249018097) (lf 1098997064119550032) (lf 17249018097) (lf 17249018097)) (lf 963883580894396494))) (node (node (node (lf 13355901063) (lf 12214255644) (lf 13355901063) (lf 13355901063)) (node (lf 47834057990151) (lf 105014500835364) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820840) (lf 12348686372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260741)) (node (node (lf 14161240211) (lf 16107044904) (lf 14161240211) (lf 14161240211)) (node (lf 120960038027460) (lf 107764958199876) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255332435) (lf 972868786225610790) (lf 8255332435) (lf 8255332435)) (lf 3285391)) (node (node (lf 4362346513) (lf 14630469696) (lf 4362346513) (lf 4362346513)) (node (lf 1777753) (lf 5369004044) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 120958627840080) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 113260637044776)) (node (node (lf 1515699) (lf 8265105228598277226574) (lf 1515699) (lf 1515699)) (node (lf 123709890961569) (lf 972858889278357524) (lf 123709890961569) (lf 123709890961569)) (lf 3211529) (lf 117658683932758))) (node (node (node (lf 2885804043) (lf 16107044892) (lf 2885804043) (lf 2885804043)) (node (lf 8486466154191170060422) (lf 120952655151140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 108858899480612) (lf 1925227) (lf 1925227)) (lf 3211601)) (node (node (lf 12282159239) (lf 7600959373956556062766) (lf 12282159239) (lf 12282159239)) (node (lf 999912930287337614) (lf 111057922941002) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675405039932162148) (lf 127555697705002) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 112163608821832) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1117015867454570696) (lf 5369053196) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329366109) (lf 1044942872669454404) (lf 68727329366109) (lf 68727329366109)) (lf 963870386754863158)) (node (node (lf 135802102669479) (lf 136355548954736) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 801722102901522452) (lf 1876131) (lf 1876131)) (lf 3391773) (lf 9664004112)))) (node (node (node (node (lf 1335431) (lf 113259361976336) (lf 1335431) (lf 1335431)) (node (lf 175930450911294) (lf 12818087948) (lf 175930450911294) (lf 175930450911294)) (node (lf 15638241477) (lf 1098959680724369428) (lf 15638241477) (lf 15638241477)) (lf 3359023)) (node (node (lf 9731956875) (lf 113254932676648) (lf 9731956875) (lf 9731956875)) (node (lf 128106595147973) (lf 12818448426) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449731119) (lf 1099005860212703268) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 10478164982626875768844) (lf 117659958689846) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 63228026183699) (lf 1098997064119607384) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 1098993765584617514) (lf 16577781975) (lf 16577781975)) (lf 79169333723152)) (node (node (lf 7046766629) (lf 1008916276016054344) (lf 7046766629) (lf 7046766629)) (node (lf 68725987057755) (lf 1098986069003108364) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 111057922818122) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 10939760704))) (node (node (node (lf 13221666949) (lf 95660598951964) (lf 13221666949) (lf 13221666949)) (node (lf 1459221259480481796) (lf 7248535564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 134148203560996) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 1204243) (lf 123158993305640) (lf 1204243) (lf 1204243)) (node (lf 113813212455051) (lf 122610043519064) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722695761) (lf 1044936279760633894) (lf 62129722695761) (lf 62129722695761)) (lf 3342691)) (node (node (lf 1237135) (lf 1080973869248479296) (lf 1237135) (lf 1237135)) (node (lf 103367511432038939215151126) (lf 81369229328396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283609) (lf 1044942878038360132) (lf 141303956283609) (lf 141303956283609)) (lf 109955995164700)) (node (node (lf 1433745) (lf 1008926176989413466) (lf 1433745) (lf 1433745)) (node (lf 778327) (lf 118754504278028) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 127550597431376) (lf 3162371) (lf 3162371)) (lf 14362632278))) (node (node (node (lf 4899086343) (lf 123151745286172) (lf 4899086343) (lf 4899086343)) (node (lf 98531217821732469624815622) (lf 107764957872164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 127555697704996) (lf 132506789404873) (lf 132506789404873)) (lf 3211591)) (node (node (lf 1946329107) (lf 1008923970718318632) (lf 1946329107) (lf 1946329107)) (node (lf 14765629636) (lf 909835989198389318) (lf 14765629636) (lf 14765629636)) (node (lf 16443662547) (lf 1098969576329019430) (lf 16443662547) (lf 16443662547)) (lf 3506545)) (node (node (lf 15033704592) (lf 1015872) (lf 15033704592) (lf 15033704592)) (node (lf 66526963769417) (lf 127550328438796) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615731) (lf 115461069832274) (lf 8389615731) (lf 8389615731)) (lf 117658683621416)) (node (node (lf 16443138197) (lf 119861129461846) (lf 16443138197) (lf 16443138197)) (node (lf 1153045214564909216) (lf 1098959680723779604) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178765) (lf 131952335093872))) (node (node (node (lf 111061010333835) (lf 1080987063388209180) (lf 111061010333835) (lf 111061010333835)) (node (lf 4899528773) (lf 7248273444) (lf 4899528773) (lf 4899528773)) (node (lf 7181262891) (lf 111057922768932) (lf 7181262891) (lf 7181262891)) (lf 3342673)) (node (node (lf 270357) (lf 13691633710) (lf 270357) (lf 270357)) (node (lf 62127843434569) (lf 120952655151184) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114405) (lf 107757508788266) (lf 16712114405) (lf 16712114405)) (lf 3219847)) (node (node (lf 30239321546759) (lf 927851482723237960) (lf 30239321546759) (lf 30239321546759)) (node (lf 67626206978131) (lf 882803388063301644) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056863) (lf 1044942872938086468) (lf 1056863) (lf 1056863)) (lf 100066497888310)) (node (node (lf 9076653869361651925158) (lf 8855419057754612645974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 101165002752020) (lf 1990891) (lf 1990891)) (lf 3440927) (lf 79173159026704))))) (node (node (node (node (node (lf 155653) (lf 9664200720) (lf 155653) (lf 155653)) (node (lf 16644513974) (lf 9150593986731289870426) (lf 16644513974) (lf 16644513974)) (node (lf 7315726437) (lf 909808493958610964) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1206980094371930122) (lf 11677319208) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7047028807) (lf 105014500868134) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930661) (lf 7248412708) (lf 68727060930661) (lf 68727060930661)) (lf 3293523)) (node (node (lf 6107144219) (lf 131953073193006) (lf 6107144219) (lf 6107144219)) (node (lf 62128917192777) (lf 12818677840) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 111056043720746) (lf 8121147479) (lf 8121147479)) (lf 3506557)) (node (node (lf 100617059360903) (lf 136352864600136) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510733439131) (lf 107764488110092) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 1044943972181082182) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 131952334995514))) (node (node (node (lf 1089541) (lf 119856431841296) (lf 1089541) (lf 1089541)) (node (lf 614467) (lf 107758515421196) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 972868784883023908) (lf 7047274567) (lf 7047274567)) (lf 3277107)) (node (node (lf 13892706439) (lf 8322023464) (lf 13892706439) (lf 13892706439)) (node (lf 127556839325892) (lf 134148203995178) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194287) (lf 909818389160345638) (lf 16175194287) (lf 16175194287)) (lf 3318163)) (node (node (lf 188431) (lf 927851479636181050) (lf 188431) (lf 188431)) (node (lf 102158438020456222074355730) (lf 1099000919389798492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393833) (lf 882803388868755506) (lf 66528440393833) (lf 66528440393833)) (lf 900799095143686160)) (node (node (lf 10994736881380117200906) (lf 14362968150) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1567305453124927516) (lf 1044946171204288524) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067521) (lf 1044946171472969802) (lf 8658067521) (lf 8658067521)) (lf 113263389204558))) (node (node (node (lf 319495) (lf 327708) (lf 319495) (lf 319495)) (node (lf 1026932878649893058) (lf 882810540257738772) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454243913) (lf 972875381952888868) (lf 62129454243913) (lf 62129454243913)) (lf 3473729)) (node (node (lf 5570256915) (lf 981897974504865832) (lf 5570256915) (lf 5570256915)) (node (lf 120410416439435) (lf 107757508788287) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 7969885243834116915238) (lf 16175194345) (lf 16175194345)) (lf 3178861)) (node (node (lf 270365) (lf 123158993305664) (lf 270365) (lf 270365)) (node (lf 135804116164807) (lf 81371108376588) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185305) (lf 108864000065606) (lf 141303956185305) (lf 141303956185305)) (lf 131952334995484)) (node (node (lf 1466419) (lf 117661569302606) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 747678904554389524) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 1098993765584830546) (lf 3252619) (lf 3252619)) (lf 16107462768))) (node (node (node (lf 598057) (lf 1117002666804314140) (lf 598057) (lf 598057)) (node (lf 127008023060679) (lf 5369225252) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 972885277557686308) (lf 136905372803273) (lf 136905372803273)) (lf 3162443)) (node (node (lf 188435) (lf 131949717749800) (lf 188435) (lf 188435)) (node (lf 100949364644900102929465358) (lf 108858899685446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 1098976173398310954) (lf 16846315699) (lf 16846315699)) (lf 3309941)) (node (node (lf 417827) (lf 927853686846767176) (lf 417827) (lf 417827)) (node (lf 123709622509769) (lf 882796790993436684) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255135803) (lf 1098999267706437724) (lf 8255135803) (lf 8255135803)) (lf 10939760680)) (node (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 876611) (lf 9002758786880050085908) (lf 876611) (lf 876611)) (lf 3457297) (lf 9663905808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043681215233716191248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532543) (lf 105013293342740) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1044916484390387732) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 3154255887) (lf 12214255656) (lf 3154255887) (lf 3154255887)) (node (lf 5973286981) (lf 1004423674323501094) (lf 5973286981) (lf 5973286981)) (node (lf 1639378441399517284) (lf 990910671452045348) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473751)) (node (node (lf 119857170497674) (lf 100059853570102) (lf 119857170497674) (lf 119857170497674)) (node (lf 12396716473473078771784) (lf 1004423677276291154) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 113038991888536552793096246) (lf 118753162035242) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 3408255)) (node (node (lf 1035927981531652258) (lf 9150548940839411433544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410684874907) (lf 118759604551692) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 8560262136579375169606) (lf 2105535) (lf 2105535)) (lf 13691543616))) (node (node (node (lf 565253) (lf 9664692240) (lf 565253) (lf 565253)) (node (lf 1663171) (lf 12818448396) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 97859890659364) (lf 16040927463) (lf 16040927463)) (lf 3408183)) (node (node (lf 1140973581) (lf 963880277192015912) (lf 1140973581) (lf 1140973581)) (node (lf 12175328519692063694914) (lf 1044932977064927282) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 1098969576328478758) (lf 16040911023) (lf 16040911023)) (lf 3490145)) (node (node (lf 1319063) (lf 1008926169741606970) (lf 1319063) (lf 1319063)) (node (lf 1089990970954113218) (lf 81366276538380) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515480) (lf 1098976173398556722) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1116982327450206224)) (node (node (lf 11142328850567594852390) (lf 16644669560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15034196186) (lf 127550328799244) (lf 15034196186) (lf 15034196186)) (node (lf 8657969249) (lf 1098993765584617552) (lf 8657969249) (lf 8657969249)) (lf 123158994116704))) (node (node (node (lf 11208351879) (lf 900815587817930780) (lf 11208351879) (lf 11208351879)) (node (lf 1026932878448541828) (lf 1044916484390510612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129453998121) (lf 107764488110116) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 12013707411) (lf 14362001448) (lf 12013707411) (lf 12013707411)) (node (lf 8634058123378647646346) (lf 972885278027612228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986913395) (lf 91266713518118) (lf 7986913395) (lf 7986913395)) (lf 3309933)) (node (node (lf 270353) (lf 1008919572671742016) (lf 270353) (lf 270353)) (node (lf 9076798002144061571222) (lf 97859890610188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 111063023321162) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 4496818216)) (node (node (lf 12282388627) (lf 136353267253326) (lf 12282388627) (lf 12282388627)) (node (lf 106390194929471084095471648) (lf 882786895388770324) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 1044956067077619804) (lf 3318163) (lf 3318163)) (lf 1008923975214694486))) (node (node (node (lf 1812045835) (lf 14362001436) (lf 1812045835) (lf 1812045835)) (node (lf 8486466157489772093634) (lf 118760074313764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 108857020432420) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490127)) (node (node (lf 5838921751) (lf 900815587818078254) (lf 5838921751) (lf 5838921751)) (node (lf 113813078204559) (lf 972888576562495562) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 115461069619242) (lf 68727597867123) (lf 68727597867123)) (lf 3375481)) (node (node (lf 1315106069458231330) (lf 1008918480139583560) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 123159866687688) (lf 1098969576328445964) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727732084845) (lf 7969885260326791331908) (lf 68727732084845) (lf 68727732084845)) (lf 100066497396790)) (node (node (lf 11437512784544503480342) (lf 131956428636256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892581) (lf 1044916484390076436) (lf 1892581) (lf 1892581)) (lf 3326229) (lf 79169132494864)))) (node (node (node (node (lf 1335429) (lf 13691387920) (lf 1335429) (lf 1335429)) (node (lf 1564855) (lf 127556167467103) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 945837292856688660) (lf 7852564517) (lf 7852564517)) (lf 3260715)) (node (node (lf 3154239495) (lf 123151745237032) (lf 3154239495) (lf 3154239495)) (node (lf 7047094345) (lf 12819300394) (lf 7047094345) (lf 7047094345)) (node (lf 7584210991) (lf 1044956066809085988) (lf 7584210991) (lf 7584210991)) (lf 3277145)) (node (node (lf 10478164982626875818004) (lf 109963377180726) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1728595) (lf 1044953867785855064) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 134148203872298) (lf 16712130743) (lf 16712130743)) (lf 10939293760)) (node (node (lf 2751782949) (lf 981894678251782216) (lf 2751782949) (lf 2751782949)) (node (lf 9224371956933029609626) (lf 134152767569932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 9003056051943247773766) (lf 2023663) (lf 2023663)) (lf 123156241842240))) (node (node (node (lf 2483200005) (lf 8855446040869469945872) (lf 2483200005) (lf 2483200005)) (node (lf 1459205866317692932) (lf 122610311200780) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911047) (lf 5369053220) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 44532435656717) (lf 113263388508200) (lf 44532435656717) (lf 44532435656717)) (node (lf 99740291233317385788735498) (lf 12348809296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 101166210482214) (lf 62129856946281) (lf 62129856946281)) (lf 3195235)) (node (node (lf 1269903) (lf 963880277192015936) (lf 1269903) (lf 1269903)) (node (lf 8929206034056095482002) (lf 882786895388639244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 107764488208452) (lf 136905775456441) (lf 136905775456441)) (lf 100066497314844)) (node (node (lf 16040452263) (lf 1080981572004216918) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 115455969345548) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 1044956066809086032) (lf 17249018081) (lf 17249018081)) (lf 981897979403911246))) (node (node (node (lf 13356032135) (lf 109955995090972) (lf 13356032135) (lf 13356032135)) (node (lf 98531217821735768226848834) (lf 12818137124) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 115461069619236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)) (node (node (lf 14161436819) (lf 16643981352) (lf 14161436819) (lf 14161436819)) (node (lf 120960038027460) (lf 107759388057668) (lf 120960038027460) (lf 120960038027460)) (node (lf 7718199347) (lf 8560280133385698639910) (lf 7718199347) (lf 7718199347)) (lf 3375473)) (node (node (lf 6509830161) (lf 15033172032) (lf 6509830161) (lf 6509830161)) (node (lf 6510288983) (lf 115454224138252) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302006923448) (lf 127555697705040) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 327715)) (node (node (lf 12416606357) (lf 8855446074954330406990) (lf 12416606357) (lf 12416606357)) (node (lf 1153045214564942040) (lf 990873288056274964) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227913) (lf 1080987066810892384))) (node (node (node (lf 5033517067) (lf 16643981340) (lf 5033517067) (lf 5033517067)) (node (lf 8486466157489704943750) (lf 122610311200804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 111056043720740) (lf 7449976939) (lf 7449976939)) (lf 3244369)) (node (node (lf 14429642887) (lf 109962840309806) (lf 14429642887) (lf 14429642887)) (node (lf 1071978770998050958) (lf 1098989367538212938) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675407238955417700) (lf 12348915754) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3506553)) (node (node (lf 1368103) (lf 113263120072776) (lf 1368103) (lf 1368103)) (node (lf 136354476007624) (lf 118753161723916) (lf 136354476007624) (lf 136354476007624)) (node (lf 14020102025499227619436) (lf 107759387934788) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1008906383028650038)) (node (node (lf 100617327796375) (lf 16107143280) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 101165002522644) (lf 1925351) (lf 1925351)) (lf 3440925) (lf 963849490866176016)))) (node (node (node (node (lf 1204363) (lf 7896134284241535614992) (lf 1204363) (lf 1204363)) (node (lf 1441222253865320480) (lf 6375637004) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 91262283989028) (lf 16443547845) (lf 16443547845)) (lf 3440943)) (node (node (lf 9731956871) (lf 524328) (lf 9731956871) (lf 9731956871)) (node (lf 128107668906183) (lf 6375997482) (lf 128107668906183) (lf 128107668906183)) (node (lf 110620845065368920025317422) (lf 134148204101668) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490139)) (node (node (lf 270363) (lf 123157516910646) (lf 270363) (lf 270363)) (node (lf 12470512453668972421186) (lf 1044956066809110620) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 990910671452045354) (lf 16577781943) (lf 16577781943)) (lf 89619861667856)) (node (node (lf 1333122667058085924) (lf 1080973870054113352) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 53332555816989) (lf 108857020432396) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 1098989367538090058) (lf 2105473) (lf 2105473)) (lf 112163609141320))) (node (node (node (lf 13154549893) (lf 4295295004) (lf 13154549893) (lf 13154549893)) (node (lf 125907840344261) (lf 134153237331980) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 101167015542820) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 1543675923) (lf 131955086458920) (lf 1543675923) (lf 1543675923)) (node (lf 129207314784459) (lf 127555697705055) (lf 129207314784459) (lf 129207314784459)) (node (lf 70926084186193) (lf 101166210711590) (lf 70926084186193) (lf 70926084186193)) (lf 3178857)) (node (node (lf 1564823) (lf 1117002666804314176) (lf 1564823) (lf 1564823)) (node (lf 103367511432038939215052822) (lf 945837291111350284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283577) (lf 107764488437828) (lf 141303956283577) (lf 141303956283577)) (lf 113260637044764)) (node (node (lf 1974447) (lf 1117012568046501978) (lf 1974447) (lf 1974447)) (node (lf 778319) (lf 1044956066809085964) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1099005860212703312) (lf 3187075) (lf 3187075)) (lf 14631067738))) (node (node (node (lf 335879) (lf 112163608395804) (lf 335879) (lf 335879)) (node (lf 98531217821735768159698950) (lf 107758515421220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 12348915748) (lf 136904835915977) (lf 136904835915977)) (lf 3227975)) (node (node (lf 1946329093) (lf 1008926169741606952) (lf 1946329093) (lf 1946329093)) (node (lf 1695823) (lf 945864779774967878) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 882803388063301674) (lf 16443662515) (lf 16443662515)) (lf 3539313)) (node (node (lf 1335331) (lf 981902372551442496) (lf 1335331) (lf 1335331)) (node (lf 6510288969) (lf 7248052236) (lf 6510288969) (lf 6510288969)) (node (lf 8389615723) (lf 1044953873154637912) (lf 8389615723) (lf 8389615723)) (lf 119852807553059)) (node (node (lf 1515669) (lf 123159664394326) (lf 1515669) (lf 1515669)) (node (lf 876645) (lf 747678904822841364) (lf 876645) (lf 876645)) (lf 3244301) (lf 136350381604984))) (node (node (node (lf 15944059559947) (lf 1117024657037197340) (lf 15944059559947) (lf 15944059559947)) (node (lf 48933703852103) (lf 12818677796) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 115454224498724) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 729109) (lf 113261375242286) (lf 729109) (lf 729109)) (node (lf 44535523123217) (lf 122610311200848) (lf 44535523123217) (lf 44535523123217)) (node (lf 136355885498596) (lf 1044942872669356074) (lf 136355885498596) (lf 136355885498596)) (lf 3375485)) (node (node (lf 56628540153895) (lf 117661166649416) (lf 56628540153895) (lf 56628540153895)) (node (lf 104576584825608357357961242) (lf 97861903990796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 1098986069003436100) (lf 1007735) (lf 1007735)) (lf 10939269178)) (node (node (lf 9076653869361651925142) (lf 9150566962934502342742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 882786896194338836) (lf 1990851) (lf 1990851)) (lf 3490079) (lf 7379481334988652527632))))) (node (node (node (node (node (lf 90119) (lf 918844284810625040) (lf 90119) (lf 90119)) (node (lf 32439015923739) (lf 1080983765658763354) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 945837291111841812) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 1206980094170578948) (lf 981880382318559272) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 48933703852101) (lf 860285396503117862) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429788193594314408036) (lf 134148203872292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342675)) (node (node (lf 6107389979) (lf 136351119769646) (lf 6107389979) (lf 6107389979)) (node (lf 53331750363153) (lf 7248535632) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 972888576092618794) (lf 8121147447) (lf 8121147447)) (lf 3539325)) (node (node (lf 127005875364007) (lf 13422788680) (lf 127005875364007) (lf 127005875364007)) (node (lf 138003542139083) (lf 108863999754252) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 108858899562566) (lf 2105595) (lf 2105595)) (lf 136350381572154))) (node (node (node (lf 106501) (lf 123154966773776) (lf 106501) (lf 106501)) (node (lf 680003) (lf 108864469516300) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 990883183660941348) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 13892968591) (lf 112163608395816) (lf 13892968591) (lf 13892968591)) (node (lf 127557845983430) (lf 882810542271004722) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943823) (lf 91264834158630) (lf 16040943823) (lf 16040943823)) (lf 3375457)) (node (node (lf 516111) (lf 1008916274136809530) (lf 516111) (lf 516111)) (node (lf 133605361377491) (lf 127550597431391) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 891810588123512882) (lf 70926621122665) (lf 70926621122665)) (lf 927831143100301328)) (node (node (lf 1433647) (lf 14631403610) (lf 1433647) (lf 1433647)) (node (lf 1567320846287716380) (lf 115454224498700) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658034801) (lf 990907372917112912) (lf 8658034801) (lf 8658034801)) (lf 1671331))) (node (node (node (lf 581639) (lf 123151745089564) (lf 581639) (lf 581639)) (node (lf 918844288368394372) (lf 105013293219860) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500754985) (lf 1044932977064558628) (lf 66527500754985) (lf 66527500754985)) (lf 3506497)) (node (node (lf 5570453523) (lf 1008919572671741992) (lf 5570453523) (lf 5570453523)) (node (lf 129206509461643) (lf 107758515519556) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 972868784883367974) (lf 17248952553) (lf 17248952553)) (lf 3195245)) (node (node (lf 2214830097) (lf 131955086458944) (lf 2214830097) (lf 2214830097)) (node (lf 135804116066455) (lf 1098959680723648524) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 1098987173078532166) (lf 141303956185273) (lf 141303956185273)) (lf 136350381572124)) (node (node (lf 32439284424723) (lf 119860592590926) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843297) (lf 81366679322644) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 8560280160873489334360) (lf 3260675) (lf 3260675)) (lf 16107044931))) (node (node (node (lf 9740205152083120275460) (lf 1671196) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 118210990497927) (lf 12818448420) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 1044942872669356068) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195211)) (node (node (lf 188423) (lf 136347764326440) (lf 188423) (lf 188423)) (node (lf 100949364644900102929432590) (lf 1098987168514957382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 107764488110122) (lf 16309182643) (lf 16309182643)) (lf 3342709)) (node (node (lf 1368227) (lf 13691846728) (lf 1368227) (lf 1368227)) (node (lf 136904298930391) (lf 91264834125836) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 127555697737832) (lf 16846315739) (lf 16846315739)) (lf 8322048040)) (node (node (lf 65424633258023) (lf 131956025983066) (lf 65424633258023) (lf 65424633258023)) (node (lf 876579) (lf 101165002211348) (lf 876579) (lf 876579)) (lf 3178773) (lf 981863889643995152)))) (node (node (node (node (lf 1106053) (lf 8265042144118633463824) (lf 1106053) (lf 1106053)) (node (lf 516155) (lf 12818571300) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 81371108868116) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 5301739535) (lf 1008906378532012072) (lf 5301739535) (lf 5301739535)) (node (lf 7047028805) (lf 105014501408806) (lf 7047028805) (lf 7047028805)) (node (lf 1639378441600868452) (lf 1044953867785797668) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490135)) (node (node (lf 15944730714125) (lf 900819985864540214) (lf 15944730714125) (lf 15944730714125)) (node (lf 12396644407632502259728) (lf 1044950569250971730) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130803) (lf 120952453726250) (lf 16712130803) (lf 16712130803)) (lf 3506559)) (node (node (lf 1035923583015338118) (lf 8265123239698251857992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 138003407855771) (lf 120958627840012) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 972886378411655238) (lf 2056439) (lf 2056439)) (lf 113260637044800))) (node (node (node (lf 1409392645) (lf 8265105194513416765456) (lf 1409392645) (lf 1409392645)) (node (lf 1728707) (lf 6375997452) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 12348375076) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 44531361898509) (lf 1008916274136809512) (lf 44531361898509) (lf 44531361898509)) (node (lf 12175256455500754599946) (lf 107764958822468) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 801731998506172454) (lf 16040714415) (lf 16040714415)) (lf 3514795)) (node (node (lf 1319055) (lf 112163608395840) (lf 1319055) (lf 1319055)) (node (lf 981902380672499858) (lf 747678904554258444) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417176) (lf 9003056040948131495986) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 89619862355984)) (node (node (lf 11142328850567594852366) (lf 1671292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123160135155916) (lf 7248412684) (lf 123160135155916) (lf 123160135155916)) (node (lf 8657969217) (lf 1044953867785797712) (lf 8657969217) (lf 8657969217)) (lf 131955086876784))) (node (node (node (lf 13355835527) (lf 11677319196) (lf 13355835527) (lf 13355835527)) (node (lf 1630279) (lf 105013293449236) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 108863999754276) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 14161191059) (lf 14630469672) (lf 14161191059) (lf 14161191059)) (node (lf 8634058124478159274122) (lf 1044942878508122180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1098969576328790054) (lf 7852679251) (lf 7852679251)) (lf 3342701)) (node (node (lf 532513) (lf 1080977167783411776) (lf 532513) (lf 532513)) (node (lf 9076798002144061472918) (lf 12348325900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360888) (lf 115461069619280) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 109962102112296)) (node (node (lf 16308953267) (lf 13825441870) (lf 16308953267) (lf 16308953267)) (node (lf 106390194929471083827036192) (lf 891794094777729044) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 1099005860212736104) (lf 3326211) (lf 3326211)) (lf 1080981569252753494))) (node (node (node (lf 2885787659) (lf 14630469660) (lf 2885787659) (lf 2885787659)) (node (lf 7896134315035445444742) (lf 118753631862820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621465800) (lf 972886377069330468) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539279)) (node (node (lf 12282159251) (lf 11677466670) (lf 12282159251) (lf 12282159251)) (node (lf 131405532717199) (lf 1044946171204460618) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681444) (lf 118759604551722) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3408249)) (node (node (lf 10773348921001831055364) (lf 1080976074177642568) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 136354476007638) (lf 97859890659340) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727732084829) (lf 8560181070686570725444) (lf 68727732084829) (lf 68727732084829)) (lf 927841589735833654)) (node (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 81371108556820) (lf 1925349) (lf 1925349)) (lf 3424537) (lf 900799095143464976)))) (node (node (node (node (lf 1138823) (lf 1008918476381487120) (lf 1138823) (lf 1138823)) (node (lf 1564847) (lf 134153237332063) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1044916484659019796) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 5301723143) (lf 109955995140136) (lf 5301723143) (lf 5301723143)) (node (lf 7047159881) (lf 107764957872170) (lf 7047159881) (lf 7047159881)) (node (lf 7449960527) (lf 120953527566372) (lf 7449960527) (lf 7449960527)) (lf 3342681)) (node (node (lf 10478164982626875817996) (lf 13691699254) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 63228026216531) (lf 118760074477656) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 1044950569250865194) (lf 16577880279) (lf 16577880279)) (lf 1335363)) (node (node (lf 57727112241189) (lf 8855446071655795523656) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224371956382669815962) (lf 107757508788236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 945866977925791818) (lf 2023615) (lf 2023615)) (lf 131952334995520))) (node (node (node (lf 4630683653) (lf 9150593946049359642640) (lf 4630683653) (lf 4630683653)) (node (lf 11953940559313576148996) (lf 127550328922124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 118753161723940) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 10035389081661512728588) (lf 1671208) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 120410416455883) (lf 118760075100248) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946257) (lf 972878685722574886) (lf 62129856946257) (lf 62129856946257)) (lf 3260771)) (node (node (lf 1564827) (lf 981894675969933376) (lf 1564827) (lf 1564827)) (node (lf 1761367) (lf 891794094777597964) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 972885284000301124) (lf 136905775325369) (lf 136905775325369)) (lf 10939269148)) (node (node (lf 131403384938639) (lf 1117010369023246422) (lf 131403384938639) (lf 131403384938639)) (node (lf 794719) (lf 990910671452045324) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 120953527566416) (lf 17248952545) (lf 17248952545)) (lf 1080977171206242382))) (node (node (node (lf 891803995751956615) (lf 109955995140124) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 98530627489893313900199942) (lf 105015306240036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 118759604551716) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 1015848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13758972100) (lf 1098986074036666436) (lf 13758972100) (lf 13758972100)) (node (lf 16577896691) (lf 1044926380263669798) (lf 16577896691) (lf 16577896691)) (lf 3457393)) (node (node (lf 6510092321) (lf 16107044928) (lf 6510092321) (lf 6510092321)) (node (lf 5973401673) (lf 118753161674764) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 12348915792) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1335336)) (node (node (lf 1466517) (lf 1008919574550937678) (lf 1466517) (lf 1466517)) (node (lf 1013431976714764448) (lf 1044916484390027284) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293449) (lf 1117015863829921888))) (node (node (node (lf 13624270987) (lf 1015836) (lf 13624270987) (lf 13624270987)) (node (lf 1646665) (lf 127556167467044) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 972888576092618788) (lf 7315742795) (lf 7315742795)) (lf 3260753)) (node (node (lf 14429905047) (lf 8265042160611307880494) (lf 14429905047) (lf 14429905047)) (node (lf 1071978770998018190) (lf 115455096930384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675407239156768868) (lf 134152767569962) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3539321)) (node (node (lf 30239724216359) (lf 8265069196502723313736) (lf 30239724216359) (lf 30239724216359)) (node (lf 1794139) (lf 127550328487948) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 1098986069003206724) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1080963977066709046)) (node (node (lf 135801968418983) (lf 16644014200) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 972878684514615316) (lf 1990887) (lf 1990887)) (lf 3490077) (lf 1008885487810969616)))) (node (node (node (node (lf 1335435) (lf 8265069165716397735952) (lf 1335435) (lf 1335435)) (node (lf 1441222253865320480) (lf 105014500835340) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 134155989721284) (lf 801731996492808228) (lf 134155989721284) (lf 134155989721284)) (lf 3457327)) (node (node (lf 11745239183) (lf 117653516058664) (lf 11745239183) (lf 11745239183)) (node (lf 128107668906181) (lf 118760074313770) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194347) (lf 801731996492840998) (lf 16175194347) (lf 16175194347)) (lf 3539291)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 12470404365078690807826) (lf 120953527591004) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 127550597431338) (lf 16577650871) (lf 16577650871)) (lf 89619861864464)) (node (node (lf 32438747488267) (lf 13826097230) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725718605853) (lf 1044943972181000204) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 8117540281008563880010) (lf 8658067577) (lf 8658067577)) (lf 927851485340483656))) (node (node (node (lf 1105927) (lf 109955994943516) (lf 1105927) (lf 1105927)) (node (lf 112713432342661) (lf 134148203995148) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 882803388063301668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 1812111379) (lf 136353133035560) (lf 1812111379) (lf 1812111379)) (node (lf 120410282221707) (lf 12819300460) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242088) (lf 1098979475289178150) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625)) (node (node (lf 1564815) (lf 109959484866624) (lf 1564815) (lf 1564815)) (node (lf 119311441748167) (lf 972858889278226444) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 108863999836230) (lf 136905641238745) (lf 136905641238745)) (lf 1335324)) (node (node (lf 16174669969) (lf 1080987069562355808) (lf 16174669969) (lf 16174669969)) (node (lf 1843423) (lf 127550597431308) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 134148204101712) (lf 3195139) (lf 3195139)) (lf 15033720928))) (node (node (node (lf 335877) (lf 13422362652) (lf 335877) (lf 335877)) (node (lf 118211393167559) (lf 108864469516324) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803301) (lf 134152767569956) (lf 136905372803301) (lf 136905372803301)) (lf 3260743)) (node (node (lf 1243008891726479364) (lf 1080987063388209192) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 44535523139655) (lf 972886377539240006) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 909824986230177834) (lf 16577880275) (lf 16577880275)) (lf 3178869)) (node (node (lf 303139) (lf 1008923970718318656) (lf 303139) (lf 303139)) (node (lf 8120967257) (lf 134148203511820) (lf 8120967257) (lf 8120967257)) (node (lf 8389615707) (lf 118759604715608) (lf 8389615707) (lf 8389615707)) (lf 119852807774248)) (node (node (lf 2007225) (lf 131955757547606) (lf 2007225) (lf 2007225)) (node (lf 942181) (lf 6567788569145960087572) (lf 942181) (lf 942181)) (lf 3260685) (lf 79167521783824))) (node (node (node (lf 9887580933094851559428) (lf 131949717749788) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57729796874311) (lf 7248535588) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250187) (lf 118753162035236) (lf 16846250187) (lf 16846250187)) (lf 3195219)) (node (node (lf 729121) (lf 117659421818926) (lf 729121) (lf 729121)) (node (lf 62128917192783) (lf 127556167467088) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1098986069003108394) (lf 2023543) (lf 2023543)) (lf 3391869)) (node (node (lf 30239724199943) (lf 119860189937736) (lf 30239724199943) (lf 30239724199943)) (node (lf 104576584825608357357895706) (lf 1044932977064558604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 909835983628353606) (lf 1007711) (lf 1007711)) (lf 1335354)) (node (node (lf 9076653869361651826838) (lf 8855446079352376918102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 891794095449096212) (lf 1990819) (lf 1990819)) (lf 3522847) (lf 95667175669776))))) (node (node (node (node (node (lf 155655) (lf 7600959357463881646096) (lf 155655) (lf 155655)) (node (lf 11585104751532957909018) (lf 1080987064193646688) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258181) (lf 972858889278717972) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 1206980094371930116) (lf 1008901980485435432) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 57729796874309) (lf 105015709843494) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639371844329750628) (lf 1044950569250865188) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359063)) (node (node (lf 14698111123) (lf 11677958190) (lf 14698111123) (lf 14698111123)) (node (lf 62127843385361) (lf 134153237332048) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896983) (lf 1044946171204288554) (lf 7986896983) (lf 7986896983)) (lf 3359103)) (node (node (lf 127005875298439) (lf 8043744296414825070664) (lf 127005875298439) (lf 127005875298439)) (node (lf 121510733373595) (lf 12348686348) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 1098987168514834502) (lf 2105591) (lf 2105591)) (lf 10939760698))) (node (node (node (lf 172037) (lf 131951059927056) (lf 172037) (lf 172037)) (node (lf 1614019) (lf 108858027065356) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 91266713174052) (lf 7986798631) (lf 7986798631)) (lf 3326259)) (node (node (lf 7600842263877932630150) (lf 927851479636181032) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 127557845983428) (lf 105015306485810) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040943791) (lf 972868784883056678) (lf 16040943791) (lf 16040943791)) (lf 3408225)) (node (node (lf 86441664369572614215221262) (lf 109959484866618) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410953375891) (lf 1099005860212703327) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077785) (lf 972875381953134642) (lf 66528306077785) (lf 66528306077785)) (lf 10939924496)) (node (node (lf 61026049810471) (lf 15034056800) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709890977997) (lf 118753162035212) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034785) (lf 1044950569250865232) (lf 8658034785) (lf 8658034785)) (lf 1671363))) (node (node (node (lf 2617368583) (lf 131948911853596) (lf 2617368583) (lf 2617368583)) (node (lf 8412634141899923931268) (lf 972882532805312532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 97863783039012) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 10134659219) (lf 1080977167783411752) (lf 10134659219) (lf 10134659219)) (node (lf 8634058124478226456770) (lf 945863686705791044) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140753663541480) (lf 990883183661285414) (lf 140753663541480) (lf 140753663541480)) (lf 3244397)) (node (node (lf 4362346525) (lf 13691224128) (lf 4362346525) (lf 4362346525)) (node (lf 9076798002144061571270) (lf 91262015537164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956054201) (lf 111063023091786) (lf 141303956054201) (lf 141303956054201)) (lf 10939760668)) (node (node (lf 11289920813158002606098) (lf 123159127523406) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106390194929471084095537232) (lf 801722100888141844) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3285391) (lf 990910672525819992) (lf 3285391) (lf 3285391)) (lf 16644333688))) (node (node (node (lf 1138699) (lf 131955086458908) (lf 1138699) (lf 1138699)) (node (lf 127008023109831) (lf 6375997476) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 107759387836452) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244363)) (node (node (lf 450583) (lf 100067235512366) (lf 450583) (lf 450583)) (node (lf 100949364644899552838074382) (lf 111063492853834) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 111063023042602) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619)) (node (node (lf 1466531) (lf 963882483865796680) (lf 1466531) (lf 1466531)) (node (lf 136903762043081) (lf 972868784883023884) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250203) (lf 1099005864776204392) (lf 16846250203) (lf 16846250203)) (lf 11678277678)) (node (node (lf 65424633159703) (lf 136354072559706) (lf 65424633159703) (lf 65424633159703)) (node (lf 942147) (lf 882786895388819476) (lf 942147) (lf 942147)) (lf 3277077) (lf 1008885487810871312)))) (node (node (node (node (lf 1138821) (lf 8855337954478412857360) (lf 1138821) (lf 1138821)) (node (lf 516151) (lf 107764958093380) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1098959680724140052) (lf 7315693605) (lf 7315693605)) (lf 3424553)) (node (node (lf 3154239499) (lf 109955995090984) (lf 3154239499) (lf 3154239499)) (node (lf 57730333810761) (lf 1098983323579875366) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 118754504278052) (lf 1957999) (lf 1957999)) (lf 3211609)) (node (node (lf 18143888187405) (lf 900819985864589366) (lf 18143888187405) (lf 18143888187405)) (node (lf 12396716473473078771728) (lf 115455969452114) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 127550328799274) (lf 16712130791) (lf 16712130791)) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 8855419050058031251528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8191345281055680184474) (lf 127555697704972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 990900776921169990) (lf 2056431) (lf 2056431)) (lf 1335360))) (node (node (node (lf 2483134469) (lf 8265123208911926280208) (lf 2483134469) (lf 2483134469)) (node (lf 1613893) (lf 118760074313740) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 107756703268900) (lf 15638257863) (lf 15638257863)) (lf 3473719)) (node (node (lf 2214731789) (lf 1080973869248479272) (lf 2214731789) (lf 2214731789)) (node (lf 12175328513094792527882) (lf 107764488331332) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 801732000385220646) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297)) (node (node (lf 1564833) (lf 927851479636181056) (lf 1564833) (lf 1564833)) (node (lf 1089988771729391762) (lf 81366679191564) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 1098976173398786098) (lf 136905775554793) (lf 136905775554793)) (lf 10939072540)) (node (node (lf 11142328850567594819598) (lf 981902380201885782) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832845004) (lf 134148203872268) (lf 14832845004) (lf 14832845004)) (node (lf 8657838145) (lf 118754504278096) (lf 8657838145) (lf 8657838145)) (lf 13825761358))) (node (node (node (lf 11208417415) (lf 900819985864507420) (lf 11208417415) (lf 11208417415)) (node (lf 56630687948871) (lf 1098959680724262932) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487820872) (lf 111063023042596) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227973)) (node (node (lf 14161207443) (lf 15033172008) (lf 14161207443) (lf 14161207443)) (node (lf 121509793849541) (lf 1044942872669577284) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679219) (lf 8560262118987189125158) (lf 7852679219) (lf 7852679219)) (lf 3211631)) (node (node (lf 794657) (lf 14362001472) (lf 794657) (lf 794657)) (node (lf 9076798001593970114710) (lf 107756703219724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 118759604551760) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 13691543592)) (node (node (lf 1089971177395601554) (lf 8043744299713359953998) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 141302345474265) (lf 81369229459476) (lf 141302345474265) (lf 141302345474265)) (lf 3178761) (lf 1117010366271782998))) (node (node (node (lf 5033271307) (lf 15033171996) (lf 5033271307) (lf 5033271307)) (node (lf 8486430125394151096454) (lf 120959097602084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621449416) (lf 1044943972181000228) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178833)) (node (node (lf 14429642899) (lf 918844286823890990) (lf 14429642899) (lf 14429642899)) (node (lf 1071978770998051014) (lf 111063493083210) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675407239156768882) (lf 120958627840042) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3424633)) (node (node (lf 10773348921001831055364) (lf 1117004871196672072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 136354006221000) (lf 111055640805388) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926889558125) (lf 972885277557784644) (lf 70926889558125) (lf 70926889558125)) (lf 12215148598)) (node (node (lf 101717107859607) (lf 15033401440) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 1098959680723828756) (lf 1990885) (lf 1990885)) (lf 3490073) (lf 112159850037264)))) (node (node (node (node (lf 1204359) (lf 1080976070419546128) (lf 1204359) (lf 1204359)) (node (lf 175926223028256) (lf 105013292728332) (lf 175926223028256) (lf 175926223028256)) (node (lf 16443580645) (lf 9003056024455457079316) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 5301985295) (lf 13690732584) (lf 5301985295) (lf 5301985295)) (node (lf 119310502125765) (lf 107758515421226) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927727) (lf 127550597431332) (lf 7449927727) (lf 7449927727)) (lf 3359067)) (node (node (lf 10478164980977407000588) (lf 1008918478931623990) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 50033618214931) (lf 118754504335448) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 115455969345578) (lf 16577880247) (lf 16577880247)) (lf 89619861569552)) (node (node (lf 7046766631) (lf 9150593976835685220424) (lf 7046766631) (lf 7046766631)) (node (lf 1810525) (lf 1044942872669356044) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 1044946171204337738) (lf 1958079) (lf 1958079)) (lf 136350381572160))) (node (node (node (lf 4630814725) (lf 1008885489690476560) (lf 4630814725) (lf 4630814725)) (node (lf 11953940559313576148996) (lf 12818677772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 127550328487972) (lf 16577781959) (lf 16577781959)) (lf 3473723)) (node (node (lf 10738606222) (lf 117661435084840) (lf 10738606222) (lf 10738606222)) (node (lf 129206509478091) (lf 118759604609112) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913489) (lf 990893084232089638) (lf 62129856913489) (lf 62129856913489)) (lf 3309923)) (node (node (lf 1826971) (lf 1008916274136809536) (lf 1826971) (lf 1826971)) (node (lf 48934106587207) (lf 909808493555515404) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 990899682509815876) (lf 141303956283625) (lf 141303956283625)) (lf 109955994902556)) (node (node (lf 1071961176664227982) (lf 117661435396182) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778331) (lf 1044953867785797644) (lf 778331) (lf 778331)) (node (lf 141303889133792) (lf 1098999263142838352) (lf 141303889133792) (lf 141303889133792)) (lf 113260637421646))) (node (node (node (lf 139271) (lf 524316) (lf 139271) (lf 139271)) (node (lf 98531217785703672605851654) (lf 12819300388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 120958627840036) (lf 136905372803303) (lf 136905372803303)) (lf 3162439)) (node (node (lf 1220629) (lf 981902372551442472) (lf 1220629) (lf 1220629)) (node (lf 14765629642) (lf 1098986069003329604) (lf 14765629642) (lf 14765629642)) (node (lf 16846332147) (lf 9003056034351061729318) (lf 16846332147) (lf 16846332147)) (lf 3482023)) (node (node (lf 15100813457) (lf 16643981376) (lf 15100813457) (lf 15100813457)) (node (lf 8120901719) (lf 120952453365772) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 134152767570000) (lf 2056315) (lf 2056315)) (lf 548904)) (node (node (lf 2007219) (lf 1080977168588996686) (lf 2007219) (lf 2007219)) (node (lf 1153045214564941984) (lf 81371108507668) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326217) (lf 1117024659922944112))) (node (node (node (lf 13624369291) (lf 1080983764853276700) (lf 13624369291) (lf 13624369291)) (node (lf 44535120453701) (lf 127550328922148) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742763) (lf 1044946171204288548) (lf 7315742763) (lf 7315742763)) (lf 3293521)) (node (node (lf 188437) (lf 9150485876150976970798) (lf 188437) (lf 188437)) (node (lf 53331750412361) (lf 120959097602128) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114419) (lf 909834881834975274) (lf 16712114419) (lf 16712114419)) (lf 3187075)) (node (node (lf 56628003282983) (lf 8855365006862502707272) (lf 56628003282983) (lf 56628003282983)) (node (lf 51133398278219) (lf 134148203560972) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227553884) (lf 8560262135479863541828) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1116992774085738550)) (node (node (lf 7010591510958326464662) (lf 8265123247394833252438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 1044936278552674324) (lf 1892515) (lf 1892515)) (lf 3359007) (lf 1080943082922639376)))) (node (node (node (node (lf 1335443) (lf 8855364976076177129488) (lf 1335443) (lf 1335443)) (node (lf 565315) (lf 12819300364) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 101166210138148) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 13892722831) (lf 119852807749672) (lf 13892722831) (lf 13892722831)) (node (lf 1044953874296258756) (lf 120959097602090) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194343) (lf 101166210170918) (lf 16175194343) (lf 16175194343)) (lf 3277149)) (node (node (lf 221207) (lf 109955995140154) (lf 221207) (lf 221207)) (node (lf 12470512451469747699730) (lf 122610311331932) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 1099005860212703274) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 900799095143424016)) (node (node (lf 58827831894059) (lf 1008919579919646798) (lf 58827831894059) (lf 58827831894059)) (node (lf 68725987057693) (lf 108858899480588) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 8560262138778398425162) (lf 8658067569) (lf 8658067569)) (lf 1008916278633300040))) (node (node (node (lf 122887) (lf 13690535964) (lf 122887) (lf 122887)) (node (lf 125907571875973) (lf 105013292859412) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 97861903990820) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 3422724115) (lf 13691224104) (lf 3422724115) (lf 3422724115)) (node (lf 129206375243915) (lf 134152767570015) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161132323242064) (lf 882796793678037030) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3228009)) (node (node (lf 8191210140627507527822) (lf 1671232) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 135804250415303) (lf 990873288056143884) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 972886383511928902) (lf 136905641238713) (lf 136905641238713)) (lf 117658683621404)) (node (node (lf 1974417) (lf 1117015866581385312) (lf 1974417) (lf 1974417)) (node (lf 1827035) (lf 1099005860212703244) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 990907373990936658) (lf 3219847) (lf 3219847)) (lf 15033983072))) (node (node (node (lf 335889) (lf 981894675969933340) (lf 335889) (lf 335889)) (node (lf 127007486189767) (lf 108858027065380) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789388489) (lf 891820483057057828) (lf 132506789388489) (lf 132506789388489)) (lf 3293511)) (node (node (lf 10000416900) (lf 1117015860944044072) (lf 10000416900) (lf 10000416900)) (node (lf 44535523139599) (lf 1004423676470984774) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880243) (lf 97861903990826) (lf 16577880243) (lf 16577880243)) (lf 3228021)) (node (node (lf 319523) (lf 1008926169741606976) (lf 319523) (lf 319523)) (node (lf 8120901705) (lf 801731996492808204) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 1044956072177893468) (lf 8389615675) (lf 8389615675)) (lf 123156241842216)) (node (node (lf 2007189) (lf 136353804124246) (lf 2007189) (lf 2007189)) (node (lf 876647) (lf 747678907372978196) (lf 876647) (lf 876647)) (lf 3293453) (lf 79169132396560))) (node (node (node (lf 9887580933094851559428) (lf 95661806960680) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 5436416071) (lf 134153237332004) (lf 5436416071) (lf 5436416071)) (node (lf 137454927306954) (lf 120952453726244) (lf 137454927306954) (lf 137454927306954)) (lf 3227987)) (node (node (lf 1261056276323024916) (lf 119858445107246) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 53331750412305) (lf 127550328922192) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147507) (lf 909835981346619434) (lf 8121147507) (lf 8121147507)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510733439179) (lf 97863783038988) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 945864778902536262) (lf 974959) (lf 974959)) (lf 117658683621434)) (node (node (lf 9076653868811560468630) (lf 9150593984532266614870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 8560181044298291658772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789) (lf 7379517363785671557136))))))
set_option maxRecDepth 524288 in
private def p23594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c36a461d8dae1872344c6f10d111b4637f86fc8d331bfc34c46338dfe18ca35ac7090d69173638485cc8d2f1c2434b46878e121a1a318c7090c6118a638486288a171b4428546cf8da21b8234fc6d10d3d1a4e36886928ce71b9c33946678dce199a2edc6e70bb5126e37c849a8d1f1be434746718df219c2358c6f70d6116e637b85b88cf71bdc33d45838e1e160a35cc70b0b051ade38685828d6b1c1c2c1450b8dd2142a24dc6cf09350fa635a83e88d671acc1f446b18d620fa22fec6b907d117ee35b83e8824f17ec09345f98bfa049a2fbc5f9024d17362fb81268017173400545c98b92002a2e2c5c5001517062e0800a8b7b16f400545b98b72002a749c0390cad081e106820684130834104437b876e0dea19cc3b906710cee1dc833a85cf0eec17342e187760b82172c3bb05c90ab611182ac8563088c15842ab84460aaa190c22506410f261da83c8878f0ed41e343d9877a0f626e7c5af1b9d396e23c8e5a9c8b13947224e11843e3842748c40f02e138be1068e2e8d7b088435e4e8f883209220dbc215036d091e11382468487089c12142cd84560b32163c22b058d0bc61e182f085df0f0c17742f587860bd20fcc21303f107f610981fc83ff084c0ff432b845a0caa0c7c165031d062e0b2818a832305940c84333845a0cca196c22d065906260b2818884e308a4138434f87820d3a1a6c3c106990d2e1e0834a83ef084c0fb41fb842607ea0e7c167039d09ce114827284df08a4137426b845209aa136c22904d90b2611582c8859708ac1654331845a0cc21a3c3c1068d0d261e08348872b0efc1ca4391877e0e421c7c3bf071d0e4e1df839287ab0ef41ea43d3877a0f4a1ebc3bd07ad3a0e1148e829cdf08b47374e0b8782382a70bc2131c2d3a3601c8de28bdb1bc42f64e8b89723142744c035046d183e378860e8d1b1ab4346462d8de218b2700ce01038d3a1e27882370ca61b8a742c439086215320dac599036a04fa741c053087609ca11bc21f046d3a0673d84c6865f08b41974e7f828e04040894e7182aa39c21e6c3b5079939f6218846a9cf7127c24e83fe9cf31aa4377c6f10ddd39de2188466865f13941974e7587821464131834c865f034c1974e7391a6017c4144e71876a16bc1e48e33043920d646f805f1069185e31d861684970b3c1254e6f877e0f041954e6d887210d42cc41c782c6071a735c22d065d39a636085d58d461752369c1650862062a30cc4c10da61862733c08b035d397e72f8e64894f12ac25383fe9ccb058403681a287b316d41ec4e6386be26224cbc35706a60d544cb4e61971603ec5984e5f9be6176272ec58d0b0a154a11cc0310471396e0b08073034508e620682388ca71a8c32945e98d4617a272cc4c50986166272bc6550bd718ec2f54e5587e60fd42b44e5387da0fbc2b446fb88761bea179c3bd013e0bca10dc5a3043508d610f840d046939460368e249c9f103c23b816100da05c40d08e4d9be617fa725c5330a8a1662724c0730341188637b86209c8f027c05b4d7b9962064c6254c6998d2104c2078d7a98d3319c2058c689c8b034c19945bf8b7e19326e7c20b1b9d38d618482fd102138c610585ab1c6238d4721c63d1c831c2430c4e3f825e04f405b45f18dfe17c2703c35d1c0d38f628281229c7711ec257418d82ca063237dc1650df538e60c98c828a7f105c29f84669c6f040c1be4e35892605d40d74dff878602946ff4e338c8a1aae35686aa9c63083c6e74123841e05d424981af024607aa717c563020a081a363c0bf01b905be204816e8d7b10a402482588ba3064c2e5c16d0b87019430085bf8df217422aac5551ab6106469a85cb171515562e185be8aa315542c385508b8700a462a45bf880231546ae819902da353c25c82930802180430185bf0b861af436384531c5b0f7c2434e2b9c26180a714c19902d9389e2b8848a9c4b009405880809c4715c4279416b82ba05aa0b8c15d005e05c2710c4b91c3f11d42434e1d843e08e270dc477090d38663278e138dce1b1a308ce130c21171e2e386e109e5172e62a802f02ba10040b8821f0802181c2e586530471385e28e80f503f538560ae81708cc7198c709c6f70c95384620880350471383e06080dc9c1b104c0b84e0b8a3a03d41a54e098292049c1e485f70e121a922f3c0dd0c0a1b442f345378cc61bdc2ec452f8a5e14dc2cc46f38222021a2f7c5ef0d5a1bca703c20f01ce14140f5852d0c521c243754e05877a0f62246c5310a861662244c48d07b61222124c227053a0922701c0c9018e04fa700c6210dee1b726ffc4ad05e5091611382449bfb0f0c179465f8d46197a6fdc4871bf312c42344de79bce18426fbc58309821c1c369c7090da537d637b86628caf089c12545bb8b76195a6f1c2271bc537ce37b86109be3196433246818b8e1a026f7c42304ad37b62df86bc8c47171c3114deb804a00ac5ca46598b7e19626f4c2270491379e37b86c29bcb167c2604de38836092a6f0c029004a2d426efcbcb03b6312a6eecb4f08322d62305c6f70c15178e36b85e29bb703bc07980209bb303c407680208df7014c0c74125824a04842af82090aee18c438486fa843b082c10e4dd7937e0d4c4da416d82ba05b26eac96b061220126e9c30305f2267a119c21f04653746013802500522caa6e7c1550435) (q (ReplayFast.packedGroup 6 0x2a1c3034f8d842a0702370c4770dc12bde57b8f469f1705ac7c4ce2b090d3e1e0228f869cd3019473484529f0f0b7412b461980da17fc30386031be6177c70981a101023894243848b0926167c30c86d69f0b108c2294f838d96177c7b94df19be20aba0a2c1450b2e162c7c0c2151c7e131c0e04f7f801a37a27bec2151c7e07027bdc4d91cd52a0e29e846494d302fc0608a55150629a27bcc06d152916fe01582370b7e019232ec5c70cb92b365668409080e2962566cacd082a29d27bbc28d04613dd606285b88bdf03a478785ef01fd3dc67b8816c9ee701b40404f718506181c32982309edf3ce43734eef9dde1152786ced308a5375e6eb8f0d136105167af81449edb11e41574dd7866a0d5c6eb4af795ee04445224f65880a3d927b5c6810cb93b562048ed502dd3da6209816c9ecf0eec04b81269ecb133c5284f638d06181a7b0c5c90c0d206e19b82dd10353d7e10982150da53d76231854a9db7387476d86549eb717fc30386031bea177c70982af01020c042434f5988323a4a7abc06f0c0e177c0424f558846094a7a9c4b9090d3d46039847905613cde0378084951f398c0e34a8d853a11b2543c6531c392a1611080450b91294629384f0828b294479b8144943b136427d4145828a2a3c0ee8a86828b287452881450066385430286cf151928762678a1d15092a365468a869e9f0a74750c41904852a3610984f1151314841014a838426290606984e5039d287610984c9099a073c0698a88828b28745208a8d1e9e29440ef8a8f082607545428e911d42180c2b88e13090e2a0c74886070bbe17fc6f9802f1c9e39940368f47040a124c04081450dae044c2fa861e9d1f00e47474ea19e9e3a845284f4f88ee2a0a242ce1309093d360b48f4b8c0e177c0404f499db202127a3c06d01093d1623b8e649e87176c3014f418506108c79fc04504b13cf619e829b085e09c279dc4d3018a0c7a79cc6cf0c093cde2078a8c9e6b133c2784f3389e21b9476dc6091c2925de0548eda86730d5c19c4975841a157c35a480f901e25dc4ba8301101925de18482fd100d203e407897705fe265275ec0371d7a08c2271c329069d137e27184de9e6300cc0b44f2f8b6a3922796c493060e1302795c15707b13ca6098839485c7025c1714f278b66153a792c09901360082791c1011e43157c1034f1f8a3607fa78ec1571c0903ae28480eb03d53c6e1cf8114867303a428183389e3318242fe4f17873e235278acdd90042072c0fd4f13873a27ba4c9c99306062812731c0e70a0a07aa4ffc35713b5265e4cb8e6313fd262e1ad898a91cb111c4724e278892389a788c0f5069d262e1a9835d13153c3e281852a9e1b0d746eb40cf81a2033c09f4f0b86b6260a784c14d04353c1e4e582ff10513c1625680a505e93c0e104846f8c6618fa236c46d07d611ba780c04303013bfe07481269dfb04841034efb81ea0d3277cc2bd02120e4a77ac2b51de93bde083813e9deb16142c48393026637f2779c20d0c62173410380e1038607ea778c13307253bbe6f686b29ddb00c4775c23701023ba62f086549dcf172430a4ee59bda1932771c5ed0c820872770c6d30df60a9214fc25d053d3b7e34c86a69dbb087408a85f50c893b6e25881c081cb039407181c70c46171276cc5e10d993b5e28a859885c7126417144df89be16620d6c49903593b5622a8ed39bda1802768c6450d560f32767c10102293b362c981b69d9704042af82089d9316d41eb4ec7883637a2285c50b07d13b162d18ec3843a15dc760c6d10c7d38ce0aa8e329d7f0aa41714eb18b5a3ac275ec16d1d77182432a4eb99bb207f22f1c09705c902d62f180b49d6f1424075833a9d6b0c247194e9589223a52759c08d05ca0a0c2604eb19d36399c25f4eaf8946131a756c43103193aae21d82709d5304cc05b4ea782060e742ae837c8db71b6c3238ea5829a3a62751c49103321302750ce911c56122a74fc25d05e13a7612e82f50b260d3274dc1471d3316b410e4e978c7e0872719c5af043a38cc1e54e95811a0b8a743c6d50981399e32386da9c93055c1eb4e379c460f32713c4910981388e35586d89c1b12640d74e098d0219426f7c55d06f5185e30b85fc8e1f0b6416a82b507551c3635a86a48bf717242fd470b824e1ada384c4a105e91c1e2088e868dff128426346fd84ba0d3237cc5a10def0e7c1e446f38aea102c2bb41b5842a06d2378c3b51c11174601485d08dd300b437946e78816388a370c40b1c4d092e115824a8daf0844733421b8416086a363c4791c911ab61db8e368d4708846f7469b806638320b7c15d02dd192601a86c682d305740b441ad842206b20d1c161034506860b081a08567088c15943cb876a0f2a129c22104a50966110825883d7083c0f5418182be06020bfc15f02fd06be10881ae855f088c15741e9841e07a20d5c211035507260b181c88433082c10c42178416085a118c21f04610c7e112831e84ab088412a42578442095a12dc22104b50c6e112831a86470894191431d844a0c721bec3b706f90b8e1dd82e28bf319242fc46478c92191a093c6ad024d17d635685f48cd71ab4335463b8d5a1a6a005c63b0015182631d86088bc318ec2f045d78c76175a313c63b0c4d172635185c88d431a8c35046778d4619da2efc6a30bbd1a0e35186828dab) (ReplayFast.packedGroup 6 0xa0c6b64fe79fc235b47f082931ad13f96100818a8c3311dc30c4c6f990209fc6374d6d9ada35c27f0c2891fc13f8e05f85e69fc30a3413c8d829adb0a4c13f8d6c9fbf0f0c04f813e9fbb053407f4fdb87360f227ecc7cf06a61f52759c4910c8a190c33586d51d653f5e25283fe9deb0e9c15a8ef507ae04a409683931fab163c6fe4fd3811a0c0424882e49fa3136c27d4ef7877e3bda08ac10302293f3e0a48112822b052408a4fcd811a02442ec80809f97133c0e34fc992f60d4c4bf45e78066179c0b64f659182233c17e88d09a5b34b443746878d0e1baa726c9c913d60bfc4134e01817e133c7008f648d37057434d8e4d0d8d3f1e32f86069f8b00a47144fc385ee231a79cc20106d92a3e01a82370c96188405f8a8e9dc73ce40b646618bae1982502cee301fd21f6502887c9f831b2c7dfc5df1ca13ef626684f09f7702a47b945d1808617427dbc6551f6b17847b94fb38bbe181c7484a05940a0e6c5034fb1873a3eb61cf89e29f5318247484fa5818a07227c9c2dd04ad3ba677480849f1f3b647124e29881238a27b1c3bd077e0eaa56fc3570d792a2e5458e8315bd3d6e4d289a7073226b2760c40902e139e673c89de84af012421482569cf30d4c4f649ff9cf214b243ac35d13fd171e2e3865086670fe41994095877a0efc43a89e9073627ba048c091012a16e22b9cec10ae536761e083bf1b393b9601b8f8e835b025c0d64ec382923aae72283ca8d1f1a3c3264ea98bb6174a743c5ad092205441808e6f9c1e0872722ce230981383e74386429bf73b042ba4ddd89b239ba6cec22d1c8934b643a886d873221b2638c5a30aba3b0a623c40d1f252ffe0298eaa94f316c42a94a519dca114a381c1291d511c062d98e488dc71014528417f809205fa36ec4d109a6081a341c06f08ea3d6a317c42f04dd18ae6fa86c31bf518962c984c68bd7149c1b045e58a320ffa2bbc35d134d09060ae869a824b00e4117841b048208fc20c8124864301bc04040c3844a030c03585b8824b008c007800d17fe0494190896505263032190c3ed08020fac7b18bcf1ec6303c0cc816d0c06384c2ff815d044a1334190857708ea1ac4243844312c915de7b18c02864313340cc816d0bfe19ec2dd8f6305960b241ba82db06420c6c003833504e234b45fe444580de15da092c023001e00347d284cd01820fb420083eb044a11146ee812502ba06640b685ff0c0e181433d85e90bbe1b3c18f832101f6383c278833506ea0444290836f05960ebc7d48d9c824b133406083ed08020fac7b181250d063eb47db45c588460a0c02282568aef11d415741258dc6133452884f10a4204942f2867b1f65049637184cd09e2148c290812509e615ac5288f6301820894707810d01ee17143408c3f0c4a058c0e385770391171618f8fb7066a09347d845779ec615dc21283e908ee30ca2bbc61503d618ac31786330c3a082423b806d07d206842e28421012606ba092c4cd0182089453e8a79188e1b740e381c918e21b8c2798a5109e216742af85210a463ecc34285eb1c1e043c086811101ee15dc38087030c5a049c092804703d531c626680c10cbe1a0c18f8321066a0dd413882cb18e231e46418f8788460a0c7c346dd899a189431086830dba03ec27885211f6537766ee8fb5032e3d8c7de8fbb03da31427dec3eb031e3eee0e88c1e9f730c847b586a29f6f0c7c19a827118d53ed66ee88a9052607446284fb3899a030418f833504e23ec61b78c6d1f5b0a0c4b24445899a03042228fad033205b42ff86070c0a19ec2f486cf063e0c8407d8e0f09e613c419a8375073a14841d7836f17693ebe0f6818e9f5b07445a64445899a03041128fad032e06645a38b4b16b6063c0b181e3038e2d24310862708ee1b742fe844509e13eb626680c111520a0c1498fad063e0cd41388b9a9f5b1a14304816f16a13eae211828308a93ea603785b9010201644b24fa59ec637746424f63852625926eec199116934b614186a297ff0fac0068bff01f637746e68c99177e3a447b180c1001a359c7d28335063e134c0e88d2c9f4b09c46c98fa91b75377606084cd1bba3724646815d1f5e1a6c190860506ea1b3c37383af1b8937761f6840107d600346ee8c97177a05747d284cd0182008c007800d063e0c8419a837504e20b2c6c88da3008a01bc7d64ddd899a030420083eb1f5637747d7831f066a09c45ce896504fe2eaa7d7c15d1f493eb60ae84cd018208942dc800b0dba1a147d34fab9f5613340608fad063e19ec36e86e719260ec41e88c8101623ea44098c6f1c8e09ba7d6cfab066a09c46378fa919013eae26680c102ba1a6c2ff86050cf61b3c7d3c31f09e20cd460bc52106dd2ffe60a8c1717aa2d047d3833504e22ffc6058fa984fe25927d3c4cd1d2217fc303867b0bbe0c7c0048e2518153e967b1869a9e2314747884a87806e105470e4a3b882a00dc70a417b82f6288250bc1c70c4217fa0bdca191476285a0bcc15f02f205ec2fd4a3b943e07745438a3a9f47086c2e6863c9dbb051c76e4a87882a00dc0a2815f150e1a6a35bcf670d6d3b6e20a80371db5122e23b848a9f43191c37a4f9f8a561bd47cec64704393e6e2d4821c808f057c038804700153e661f683f909f53e5e2dc85e49f2b182c0bf4f939c3a38642434f91837e11a27c7c16d150f))) (q (ReplayFast.packedGroup 6 0x412e46d88e1073a2112822c41521451f7e0a587dea077145c81d50278a3a41122f1c4990bc5406e2078ff29fb316cc8254fcd8a3a406a4b0c43b12c1138e07784e28c57103c315406980d23f32072c0e701c9391672290269f6f169c1e44e199c3208c273ccfb7046d21d643a8e788f973f641ae83570f9541f6215841908d1374e85e8dd305ee268268dd07d1a3542fe12e8d88a047408c4f550bd9ba626f285dc0770716042a03fc11101ba002403f50b9852232a246fc8df1151334e6b58da7050635fa612c1571c8d1b1e61281990326334a21ac4350315185e23c86170d8d42de469835d119d3aee75d88baa16b11d423b8ce6a167225471988aca163316c0c98cba9c7338e46654cd199a2064c6474ebb91720bf44594cd59d7633540c98c969d77066475d50af914e22b417e88ae813b027405b4e679cce3a62856c2f90606231283cc44d089627c283bd07912d9399e73390769edb01cc7b64b6996b2064c5b44cbd832632f2855cb59032e2d1a612cc93032e3092854c9a9134e0bf44ce50a78306080a852c353116d1d663ac83530ebd3aee6138197192d28ee51d8ebb1fdd37362048dcc997332e460f819718b132e60cc81931971428e2068407192d4286204840f082a35e284fc4350319427621281951da9426e7fc8caa89e7133c2795099899a13ca84bc98112e60bf44bf509598aa064c65a509385f22312848c19918f9423e3d483030f593aae2d58eaa932b38cc4ca508d98fa064c662508b9966064c62850899aa6065c65950878406074481a4ca99a660a346a948df86b60d7c46f4c37986e065c0cc8c1a986f30dc0c98ca8999333240cb819918413326640819319914216201840d1aed1c1e01a8706a0d313948344f4d80da3d32660c40d18d1277e02280431981252e4ef894a90b3053442c4e458b563912841c94512860c0c4964e0f8b5a383c74d508182023b7242cc14f10b141fe0a68d6f8a06400a4a6c40f0ba1252e6b78982925f252c49b892f1271252e4a68303129541f6204900ca0f7105475e507985fa258a83bc5ad097d41d606580de925f0bf449744bd8b5a12f2839c2b505e141c60958139016d06062ae8103073a0dea024c04903011bde2ce835d0ded41be73a83fe9e1f3e8478747df829a050c3ef506d9aa6149c6ab506b82aa0f32834c0d30661419e4088804a02b405470250578a0a400a043c5a705ee021a785cf0b20ae0d7c4bf506584fe31b2831c1cd09cd3e962678fa4a06f163c2c99036967b2f440178b3ca0c3033406f41e981ce07a282fc43304e5417604f82f0a00716a480045cb8052172a6c5c5a92005170e01485c302d1330e0228043198536066c0829304fe362a6c0cd81050636b26b7c35712f5277e1aa835f13bd207640e8d6f04f2360282dcd6f051a36b24cbcd891317262c4cb48598286216282cc40d0b7d0b2623d82c89c47003400780a6878f388c1e350579e1627b282ac01b01bd24ae2ae892a8d1b1a343225053803209ba828c3f507f212ba07fc143043a190432285ed0bea03fa827c12b069541364ba863c81e307ec0fc80f10319412e1b48f1c823f05940b381f881ff047c07f50498856119a823c42b08c93f5e2548fd6a08b03d478884e503fd410e1a5834701e609ba820c22d04520d1a81fc4410d6140f60b3822d09ca0ffa81dc1cd03f504162b1810506f540a61a69029068d40e64b5835f137d40de1ca8131069d40d607a81fe8cc301147a0866100c940ce0e781e0a0632eac1468b94a05f04a41c8502d873e39c2815c3631b1140a607783308677140c19d50278b560f321e3c5ab078d40962118ed4a0470d4c4ee494b85f2252a810c56b0d69407e05f8f60a03b00a47e28283008a170a80dc0f503f940661b285529f2b3e542ff50179b720a0c6c24485890a180a0bfc42902fd4056095834ca02704ac70250119a66403e13c8d3c8d331a6431f500d805e046c7b94001805e000408dcf4302d904662a4846c822f045c08d8118823f047c089500b809e063a804cc4b05123142803d00705220a2c630500798fa0a246314fff9ffe27c24b0c053031925364a682f712c13ff60278ffca00b010c2df5003829a400610e8fa10a593ffe1ae89ea8e171414073870a8cbf1bec150460d8c1a197c35e4ffd83de063a768c15513fd021e0a4808693ff16bc1acced11b9d021e1ac89ff0799020e282852c8003021c00080829ff73e5c06e41c9899e02fc0e44a5194a208da042c0dd001202127fcc0bf1f953fde375852a9feb005c0e74eb3860e3aca7c5c40f1f1517be1ab85ee87f714541fd4fe182a23f827a9c4031ea53c6e0a48f1a9fb705247ed4115873604527f9c02f02d938862018e209ecf08447b34f1387363c4a785c35d1e153ad60a98eb49c0f169c7034fef882a3fba271c51509c5086e0a3821a8473087c11c46c782c21b1a7f8c09f0e113fbe01b82369eef101c7bb4fed80da11dc0d04efb86fe0b2a1fdc3fd07f6376c01082650699362628e8efa901f10ac216859885f70bec4074d6b852609fc6c4481f80a209b240ec28904fe35aa17dc81f103a0bec18389d2903b207c40e82f91065207e182830305ee207a7f5c04d027d2046408881505f6267a408c30505ee20427f4cfe9060a0c0c40b4fe9902a0c1c4de4fe786b620227f0c2171c861b5a6b6cfe71fc2) (q (ReplayFast.packedGroup 6 0x17ae1dc83b50bd505c620c83bb076a05c453e8a1b09720c2c33786750b7637d4349869f0cfa0ab452f8a611592258c167880b14e12b261dc83b5052e17ac536496387760ed44b1417182e228e41d1c4b907760ed418586790c123f120b8c3bb076a0e8c2008170957f0eec1da84b906163ea433c4a158742106451a841914ee2c9474883bb076a0e8e303867701620c321d0ca150466288c52d83a1016200bc1dd83b5061a19e42f083a295473f1c33e4a97947a25941b189a695230eec1da84b9061619d434f880a9503192c32685bb0ce219f45278b0f15c62c5c19e832b05a30eec1dc8a3d05a20ad44e14a4f87760ed425c830a947b0ee44d1468f87720ed429382310d1e0d82156c3bb076e0ab250ac23307422854326867107760ed418680b11436100402f8ebc942b100411849cf816228e24c3c967164925a611b8e0906370edc1dc84cd063522de55c823087430a241d088b384fe2b02405c3b7076a094a1d0c28907422b245698a5b144600a426683b7077202c474885ff0c0e19ec2ef8323001202021d0c28904ea0e841488aca87473dcc54b43a187de0fac19e8271061f005c73542538ae20e82119cabf04662b5c187880b149e0eec1db8253164e0e8c33786790b7637d42f0867d15ca28f405888b3116e0ab457948b7859e1ba459048b39166066454048b387760ee445288b304ba22da4b3c3bb076e11d415543a384a60e8c5934253861e0eec1da82530cb619cc878425384662b5c18783bb077243dc1198ad708320c3c4058a4f0772094c73e846b152210bc35e8ae484a71524129467d87760ee47aa43a3861e0ed41dd867c8467202c527823304a703ec58c4233861e094c119830f07760ee41da864b0c9a16ec338830b07462c9c14d90f484a73fbc54042339016293c01a830f07760ed41298b190466100411b864d0ce20c2c2588967164e046455f4967861e0ed41dd880b149e00d41298b190466100411b864d0ce219f618583a389722ca2129c80b01f6293a119c80b149e0c3c01a83b7076a094c59082330ca21a7c1d1811114790c7619e897a84a7202c527830f063a2c4450a83bb076e0ee41da867d0c9619342dd8671061612c459484b9164e259c1298ae5067a26241d3898684a70eec1dc8253083e11a24b3c3b707660ee41da896912d6259c1c083cf06ca4332156c06f055919f64058a4f061e00d411a8b28863b00d41198e0906390c3e187828915ad0c3e13a880b149e0a4c13f8291164e2b9458c8419085e37a40068271147a0cf40588b11063a10641dd83b50cfa19c46fc830e863b0edc1dc80c10639202e59490f315ae273c593841910162bcc01c83bb076e0ee423a82ab0cca196487790f71bd1273e4058af307760edc5948475055637d43618e20901743cc56b803910160b3c594824b1e123d6420090f9164e1b1425c8e1b1545202e8798ad700720eec1db83b51652202c784865704ea106459384b9061619bc2dd902f139e2692817c3b9052e3d0457249cf876a273c4d3480b87760ed440582b5205e271a837c227047641ba865c5bb1e8140be59490f315ae00e44e78e8f164e12e41dd906101be03241c885850b1e131c4e449cf87a60f542c29061205d202e8798ad700720edc1dc90fd10160f4c1ea858720c204ac1a589d8901743f48798ad700720eec1db83b91016273c1b190552195202e59490f315ae3a3c59384b921fa0edc1dc880b21f627e2405cb2921e62b5c7478b27097228f41b1880aa1fb0edc1da89e2931f16d41e9480b876e0ed487780b1131a263c797880a92c725b44b1896b21f716d437f50f984ea43cc56b83bb07720ed432c8671061612e459390f7853243d6572804504a943ce54090ef07760ed47f7864d0ce243c618680b1147943be149828905222c9c56b8e8f163143b626981c6a1d711d415850e9804a0192171c09705c5185e0b08616a0cf419c4b582ff12c5439e10985130b3110ee029843aa1cb117422b83fe9fe314442a64305a1ca269c182830310263fc44d450e5a1ca26a418388131c92027c2c482f4a1cb16d425083d7025a0bd221dc43b04dd438e28c834c9fbb0fcc1f6846a9e67104c79944e180be20f226ec4e109ba16627dcc5150b3213841a74f0f8862063a706c80500be229255cc6730c9d2ad626b84d50b3117b62d48f0f0439134623184c6896f025c70643cd95722ad409f43798b5e055410e86410dde140c29686450d560f3407484470a0616bc0aa83b504160bf425b8e71043a190431e85ed0d121ad47ee833b067213441bc80c1008a3ee21acc5ad02aa0c0c1ac450f8a1e14341ff44bf89220c0425f50e18a060d5c29650df8a22437612e86fd21b704e417a4537864214dc222433b81d20d5c19d50d98afe130286bc511069943562d9836907a5434e20c8de8a1a30fcc1fc8331002e09ba861d0c31151433e21b8598a19b203c23250cb85ae0b341f68de905b123c6248849311e143260b281b69ccf05447334ecd9d9a07fa863c3eb1bd142f60a8821c9e873d0c7a34eb382a216b4759821c85c7126417190bd035d43160a89002a0a70fdc82950c391a6111c4684f09807209126fdc5a31bf63c22860c58f0b0a131a0d6c1ad05c642f6335861ea14716cc7024f6182ba064c0218ec39ec205a2541c5ab1d8510ae2158a8290f32804503839d10f1) (ReplayFast.packedGroup 6 0x9541568a2685e743f412a83b705e6284c50d83af07a5288e1db897c9427055c1d783d485e743f45098255055a05c41db83b314463c7479581570b12162c2d983d5019e25f4244833105e60fd41678465144f2c4c1428ace944743f412a8a231c0a04bc5098171076e0ecc4be848910460c1c51384a113c9289e11684dd05ea37f4195833104ce0adc00f83fe944743f41db8a1b8b6a26be4d7897c942709541db812d1c0a16d44be8489013e26ba508c2b707fd27f617782f10b2620b609c834e8f7f0bbc82e84a1105a0c1c4fe430585de0bc42c78ef084ab0c141db83b513c60c141dd83b5138e05c412a830514220ed43df82ef04521ef44e847bf8942163c0b88255060a284450983b50f7a25fc3df89eb1fae0c1c1928825072a04a47234a1387760edc1da89c70f7a278c3df825d13a240dc1928fd694230c14505c3b9076a276a182c3bb07720c1450589c31dea268a505c3050cc528062f88e9693a30bbc6fe833d04ce04cc2b38394939f40dc177430586c60edc18289cf12fa0e9c4b249cf860a0edc45b83a71373018c46649af90460c1c4f248b780c622d22b3c5650ace0ffa459c581023a400c49f430586ca0ab41dd85eb060a272c77a89aa860b0ab41a883650bd616041dd811d060a3bd4801894886c312846fe425584aa0d8445988b7060b0d8c1b289af02e20eec4ce8965060a099c23280611e5e204a4d7c171048625a61568acf0512259245bc3b506c2269a459c36114791a4e1448ace86c30d8415a869306151b061dd83b5138d1a4e1b08693076a0ad41dd89c68d270d8415a83bb06c625cc03188c086c30ab41b085eb86a216041db811d0af2279c80089508bcb2b8413b8ace8747027c17a43618cc60edc1da836513c50b1e01c8de884ab0edc1dc8255058e27641dd83b9076a0e9c15a89d086170eec1dc89c285db0ee41da89b0858f28f412ac2ad02e20edc1d983b506160bb42f2869304aa0b1c165800f00ea0d841238acf141e0e8c17a85eb07a226e21d1c3b707660ed42c4858f094243341b289b886c30edc1da83a284ab179415683bb07720ed41678acf14461b0413a829b158202c4022830d06c20952360c2cf0bca0bb436083ab055a2b3c1b2846c8d83179415682cf159e0bb40b883b70d8225f445b842f11651b061568acf02e21b0422b83728d8311ac2a48aae8d271794176830b055a05c4094813300ee0b2c16682cf159e1a4c36084a105ea099c1d588b786ca11aa360c6c106ca411c232842f05e91b061db83b5140226341838e47105d1a4e51183b7076a0d8c38186928d2b164c174834e8bcb0bb42f24693816220ba2f5c34105d604fa2f2c3b7076a278c1b1828912f912261dd83b713890bb618582ad04660dfc1c283870bd61a4c24482c30d820d8c1e883cf06ca1a54586831b0d02194445b82ad161a284c115817107661a444b48ddb027e0bac176834f1f7217924b4c2330822008c4b44695845605c411983b3135e1a4433986950046273c86684a10b31273e2088a1112d30a244b446958d2219cc6ed80df069e032c2178694935f08ac0b88233076626bc70889650f4a192c13b86730cf60c6c5088adb05d216624d7c3b3141643343d284a10ce6166245bce1114951b06349866489131224349c3bb076a1a4a34ac4e707fd17ae1dd83b50bd61a4e1d382b5138d1a46009801f01bd1a3e00790548cfb423c3cf45eb8bd61992339c42d0a2a0ffa332c3b5134d17ae1c282ad02e20ecc1b183cf06ca090c5678a0f101e11aa185c30b05760b04244c3bb13390c2e18582d087470d8c4dc430b87760edc15b89c485a30edc4d242ad861608cc15682d114460c2c11982ad05a20a4c55f8a5a874306e44b0430b89120e8418582ad02e20a5c12182cf07460a4c25c8665157e29821d1ca1b05260e8a244c489055a0a4c2f54489852608cc54882ac87430a4c156848907422afc52f4489855a12e41dd83b50d25113e1528242861708cc15684b9080a0eec1da8489051e149c18586710cee1b143608e2d089d17ae1d18a7089130ab414983a314d90c762b8848885a3101414388b7149d0ab611982ad063a101456982870d1e2c5c1dc83b50462192c2dd867b0bd60c6c5718b0f067a198c16883a713b5198e1db83b913b117ae13e867c863b28e42f58b1704660eec1dc83b5052602c4186866f0b7619ec7a0831b15c62c3c14b831c8bd70a3c11983bb076a17ac3488673139e0c32330c5b307a50e865138a1b15463f121b0c6730cb50ab615683a102e208cc1dc83b50cc22c5c29383610d2a182432b80231c5229f2330c24314fa273c33042ad874208cc20283b707722b4c51c80310d1e0ab44b48237162e2bc4587864b0cc616ec58e867d06fe2b8c19e89ae942b0ed454b4663880a1a3c1db8397046228f4540832513490ab601882ad0cc608da4b3cab9046d0e860b88275050e090c569417184660e8420c817112ce0a4c592496788320a4c4b382911625259e149827508320fbc4b38a15161a04941224a1584ea09140088e6b04fe0cf4570496788320a4c53b8967059e28d458d8e910c0e1a84405496795da259c33486091d2228d20b8c3a1046605c450a466587760ed44b3830b0ce2199256bc5b1098d2b262d889638a22152a349c67d0cb619cc1854675802e037a330c3b9052e2b8c01481990cc1)))) (q (q (ReplayFast.packedGroup 6 0x13a4119827b0b6609541a885eb0b020edc08e85790772256c7cf89fa84ab08cc331822d04f616d42d98233004613641f783f50b12161c133825d06961194095813907aa37f45118255059e0bb213dd0fd046709ec11685850b12008c26c8269056a08cc1c8813102660bd42c383b9076a26c41a5825d0a720dca13dc22d0b0a162401184d904d20ad41198391025204cc17a85b30b6a0f5413b8a3d04ba0fd41f784650d26285213bc29705d908ce11680230b0a162426c8269056a08ca134c2ef05d637f2119ca3d045a008c26c83ef07ea16242c2858704ce09741758dfd056a0bb411983b10b6616d4232825512c908ce29c83cf0465099e41682f4846709741b9422d80460ed4134827b045a0fbc26b84d909aa099c4fe825d21fa08cc175834b1bfa12844bf89eb08560aac22588ce84cf09a41db83b50c56278a116c27b04d20ed4376822d04ee1ef414f8fd713a20b0415a83ff0a32099c143429f876a09a4376829f056a269a14fc02308360ed416a89a684ef09ec1348023076a09dc20d84170cca0a7c4bf427784f61bb4116826907660ed43de8276845b08b41158229139d09de7eb82ad04ee159c1ff82c11bfa04f432885988ddb09a487e46658046106c20b82548c570ad4134866484f7282c134c7bf0dda01841348363076e25f477a8a1484d33814095812d1d3a09a41db897d1dea2592134ce05025a0a1c09786ed00460ecc13a830704d23bd417687a70f4a26a412a84a1082e18aa134c6ed1c0a09d409580a900460edc1d989af094209ec3cf826909f51bb61db86ed1e3a250a45bc25d0f751bb61db83630dda26e44be45eb876e0d941b1897d052617aa376c36506c60d4448b8397004613a42c0857d0af222dc4c189850a561bb43688574916f3bd445b48b3852622ca48bc3b71c92245c4a1c8231dea204a48bc7bf07a60d8c1db89171dea018450a491780c225f23dfc3b70772091c4ec47059f3a1c12134c6fd0a22008c1a5833100223b1c13446fd8a220d9c37e479f882e131a349c2930d251a0610e8fa10a5119462c6834305d5099e04f813d02720ecc2cc86510452099c12e8023076a1ea42b38417098e19fe7f4896a8ca30d3c1c482ee8bcb1b0c70d44db92d61ea416983fe864b0fc41fe84fa86470a4c6c542ed8836090a169c41b082e0a8a168c41709f50a1e254826705e909f62f2828704fa2b02155c02309b2136c26483b707722bb45558b0d018a0c8c33f8667130d095612a8acb051e2b3a13dcab509b2135409d834a84ab0a1c1428b1282e30e0c169402385da008c12a82ab1c0a04bc096812b05a20f4c1d3827b02e20ecc3d387a5055a18ac2c98fd7064a0d2a315c5670b3237f428a82c107fd0bb601182d104aa0aac1a283d2855709ec01182d104aa05c41dd85870b0a410415582ed0c560f54094812b07260e4473a83250f5e0ffc15d899c8c570b4401182ab068b0eec1a242ed85a2008c15583bb05da0d161d3899c85db095401182ab0b6a0eec1ea815712e627241838818855709ec01182d104aa05c477a82c30486095413d82ab058716242c390dc855705c412a82d104f6161c82082ad004616d42d9846505550ab61fa83f704ce09da155c02305a23bd44b4427b87760ee44e182d10046091e77a8a3c80471b0401183b9076a091c15586c104aa0ee41da827a85571b04168825502e20ee41da822d05561b0401183b9076a091a155c9db064a1ef413b427b8f76276a123c25d13b5041e083802080471b04168825502e20ed4011822d05860c94123879f1fae09dc133856707fe0b0423f42779fae0bbc17a82c10272438c1ff424780460b441618325045a09540b8824704ee090c6f482b500263f5c177427784f62b2c13b8adc84f709ec1428ac0848f008c16882c3064a08b40b883b504ce091c15a82c10f520ffa123c2c304ce008c1688325045a0954156817107760edc1238de900260ffc238829116262bac5368b170c560aaa123c29104aa091a161c25507720ed44c4826907720ed44c482d105da0ad43288255055a05c41a28b13085e0b0a328c3b9076a1efa1a2c3b9076a0a444c442c39efe09c2134c291048f0a24565402387720ed401189da846704c409c8fd50729008e16882550f76008c2c9858f05d23ca41a5402384aa1eec133822905a205c41da8247027237f415a80230f52159a011c2d1048e04e46fe82c301de09543dd826904520ab40b88233068a2c3418d86810ca2250c1568233076a284c567879f082208dc0118020868b09543dd8247068a0b4409c8dfd056a099c705891692870ad41214917876604ec2cc8171122e16c42344917855a04741da89432072245c82b89be848f09543dd826704520b440b883b50696163428a82eb1bfa0b0415a83ff0026091c3cf8a1304aa1eec13381710696144423542eb82660bac1ca47bb86920d1c09c859305e90b4687e82d10cc50bce8518511209d0b463dd82d104aa0bcc1a5812b1c0a16d42c490a307aa04e41a38171076e122412e82671bfa11944be82cf14251eee12a83bb076e161c2c98e05025a1eec6fe89c48f77095417985871c0a04ac1a4822907a6146428a8171076e12241d787bb14210bce331825521fa0bcc1dd83b7143609744e24a1b87760edc50d812b025a0d342c982f51389286e70285870b120d3486d84889427) (q (ReplayFast.packedGroup 6 0x17947f64a0b8abe3b12501c39d0ae927f619e8bfe82ab055417e849113a127ee11385b108c63a02343d0e10d0e0cea4fcc5930b12152a40ec81d05020a441458d6893ef0b0c37f49e3919e210c44d902d11a927462d68e6e846f104411b49cf8b623d724e2c14d042d26fe83887a69377082c0818fa28f4f144c0fe46b38b420f222adc55b0ab21aca35bc58507ad17ee1dd86b6862f11248014227844e1e9a127c24f062e17ea4dcc49315051976202865d0d4526de22490e08d6f126435b49b58b5a13022bac55d0b4615d2237c46f1e4526ce1a48587202504de09b85988dcb189c37284f09363144c0fc45e59be61792159c00b0cd20aca4d7c15d081e11d478c8e1493231054772498d999e064c64649898332065c6114987881a3864243422b8b1a16142a7404988520122113c22704560b524b4c1f1031d259e855819916d1257e25082ee92b7118c1b38ac8907f20fc45c494389f2154241fc83f205a22fa4a0c2fd114d245e0ab90a291af40b43ee48b390e225544f5902d13e520b61bf83aa8f7f01d423f47ab8b2616242a942c581420b123cfd0a1208a319c2018c64886f10dc2888272875b00c411b43298a220d2a131c37f075908a6114826301de0d2c19483fe8ecb00c4203842514a10b161628dfc8e972d640888bd48e6300c403680810bb217846f9865503420f6c11b46ed8c423f2a375c4a120bd0496122812504851b062d983651e391a4e28e90348d030dfc834467f84ba0e8a33ec47d070a0b2a332c45d0a1d198e26e83308ca30dfc198462b833240721e6c12f026a04ec09e862b03b60f32315ca2f14d6291c0198215162a3a4420786070c06177c7098a9d00da386c4bb80808c330fe419845eb8c8a19ac1808491011a3afc16b43c187823b5a0e7c4df039d16060d8818c8afb027c8388e9c8af3169432086430dde1b5486c852c8ae7083c07385f88a77168c081839d1db90f2e28b81cd03fd0df61e58edf06f914e674d81011e0514ae0cb852c8a53097482e44db8086101c14685be89b341a478844d78a0625d437590e089ab385c1b740c5818a43b2255c415081234e2244c03112ce0c42215c35713c10f0e4d1835713550ece1f983ed08cd0d161fb83f108cd0c8e6c489611f99079628981fa83471064217829908d505f60a28a0f02be296454a8a2115a23de401784771d22393c2ff8607034e37cc31081a3068a2b541918aad03b6290c05f8fcb03ca05f40ba85c90e621d2c3b2810f042e15bc826432394b228840178f79028a084c5528a4106462b1c1128f60868b07745564323842629040ea8ac70182290a185c40f1f12406a183c42508a50bae43289ad073e269a0ecc1d914e50b4e76c8f46855b058403685b885570b74453427d8c9e384c70d41d994660764591841304fa2a84155900c84fb2a84209802f0326066458f86191d2107660ec83c10786010c0228a8a83b328cc550806d1bba2c2c11282ad04fa031452481d915510ab6017815d0b82176c04082ab81622bea14fc29d1cf90a3e2098ee3213109f606080bf155236745854269882a0a2c75e42679be6068212ac40903323f147698faa845b3e540b6411d8a220d1a084c21509561662011c023045a04741dd83b9021204741dd8949045a008c12a8365023a0eec4b989cb00460d442c0832284ab04741854233885e09aa084c3631385008e116802304aa099c119841b07aa0f4c09485b3143a0422133c11d0911095608e83bb076e271408e83bb04aa0b644ce4255845a08ce08e834482130e442c283d2820f0424083422d8d82047613382330cca08b413e82c3023a09541da8269056a25aa134c2670466199408e822d04fa0b0c1da802308360b544b5423384ce08b42c3827d20820b0c08e8255046616241da82ad051e09a433e83ff058237f404f867e84d308b4119826900450a3e133822d04fa0b0c08e82550466162401183b5056a37f4134809f12fe27ac183882484fb047450542698b6213ea133c11d04aa08b42c48585004614e413382b505de09a419e836c84cf008c1168539046613ec116858907720ed408e89b104ce0cf412a82ef0582008c3d5823307d6106c20b827d09b5099e08e8023045a161c2c48539048f0dcc1b6825d04cd047612a822d023a0d4477a85b3048e0d8c4b288b31355047612a8ef5045a16d41dc828f053e26cc4a089b7004613a42be811d0af20bac2b98f9a853f0a3c12a8ef5045a16cc1dc89b4851f008c119822d0b66095427d86651dea0b0c4b2425584aa14841198023076e0ee41da829f13ee0a3c4c6825d05a613ea147c255051e1bd4323829f076e04741da8f9b12bd0a3e01184e90b0215e4295828f0a510a7e12a83b9045a16d41db829f13f2256c17580230556105c592844911ad0a7e12a85210466008c2748581076e15e414f835106c614ac27d86f50836105c32383b30d2624d21d9c11d0af2087214fc22d076e0b0c14f897c85d7008c2748581023a15e425c868085570954290823309f6008a14fc2550a4208cc14f802284ab08b412a83b707720ed44fb85b313f5095612a822d0b1616242c28023076e0ecc1da8a030a72437c297853b131a2aec1478ab684ab08cc1168023076e16cc12a82c313220a7e33284fa84f7055c1ea4255845a16cc1db823300460f3c27d841b05b226ea119c22d0046) (ReplayFast.packedGroup 6 0x8e3b783b502ee007c0d28023038212c40ed81dd0a72054c295850a82a7059c0b28b4716be2cb40a98b6a8a73059c0b28c27195e2f8466c8153817e054c120452b82ca14ac60d8c2908ee102c7288ed9090d14ae0b38165081e3a442ff86030c42384c70d8c9d21362f6a285c17702ce05946108ccb16ca32b45ef8ccd1d22135e05f8153899e285a011c1bf02ca059c3498177003e054c01185a90432190431e86ef1c8212dc61287b5136e1ec21fbc40f005e3a4430386030ef21ccc3b587690bbe384c10d863d0c623b2c7dd801f034a07042588e1a876b05dc0b283b5183e327c5b08cbb07e300bc7d98f72876b05dc0b28b61016232ca1bcc2b50ec105de0bb81bf003e05d41bc801f0422059c0b287790f0e1d1c39687df0f321a4c080808b042e1f44390864486f3007c0ba8a2302ee06fc1bc805f0e390de60bb81bf142a05dc0df87170c821bbc0b38165145a1a4c2d187b906ae140c29541778b36007c0d281c107e2007c0bb8175076a059c0b282030d26054c1bc87d90fa21f6c224814d06ae35ba1bcc34509ae05940b3869302a6168c10c86410c7a1bbc1bc84fd20e207fa1bcc5a306f20fda26bc7a9032a1eca1fbc7cd0fae0d5c2954379803e124c4ba8785136e1dfa0a9c01f0f2a1e643bd87970f22124c2d284490772135a011c16502ce1a4c00f821102a6008c3ca87990e6a1e5c3c887930926169439483b90a061c3437b40238e4a05940b386930af2085c011863d20e207fc27e850b07ee1d043a1874506f21cfa285c7d90fb611246c543f7803e168c81687810fa6124c4ba43b5803e056c2908fd913621dcc388876b0ef21ccc3b48775076a373c2d7839f205a157c24983530c7a17946fd853912ea11dc24184cb0a150fc600f81a5038205d41f883f71422119c38d89b10ee61dac3bc8733073e38cc3b68a270ee1288e4d8876e9423059465c459b87e2004c6f483f107ee28e4234801f034a05942cd8a35197233545088a230972076c0ee81c100da374405480810bc2177c32a86071d22319464c8e1117a928e61f883f7096228d42358a2d1363059c0b28201136128d63cf816519aa28445118cc9146701b47c78e1a945f177c71247d5894213422bcced10fa61f5475284490af128b600f81750edd289e1f883f71f220d9c2be4a1580be1caa508c165186d1db63b9876d05fa1dd23b8c7730ee20d4c7384a0f82ea381a4ffc693040526d6231851106ce29e209bcb61032a2e3a09ac135026d204624989b48f97204483347c786ce437a3e1c5af20d50bce1b282f2858b129416247b780462b123d9c02315fd1ebe0118af88f5b008c55947a98046299a3d2c02314591e8e0118b048f43008c574479b80462bd23c6c02316111c2e107870a80ff00b403f40e582c603923c5c02f1e991bde0a186f68f0716a40414767832632923b0c09f1bf91d460118a9a8e77373c72181ae8e53157c3bd47178b4642f410d87168ccf199c7b64725829a053c3c9471b837e0fc41fb871a8e430ee477f471b88ce3f6423445e5828e3b120dec66b0bc50556349836c82a7059c0b2869302a608043e5415382ce059434989b10f95007e3b38155003e054c0de872105fe1c6a0deca0f037a1d4417e876082a705543b3815303721c6a0a9c15302aa1d220a9c01f02a602a40aa8767141e16bc39487251b9e27fc1a885e50ea11ca60dd87608e43283c3a845e58c861b54322866b072e124475985eb1fa61304126843f054a1e6a00fc155003e1d7a0aac76703760552268c5b109a105562f28155003e1d9c50787a90f460bf43d641558ece06e42f28165199210fc0aa805f0e51055600f8767141e1ea43d181550f1517963e187210e4e1e3c3b38a0f0b5a42f43c1873b0bca0e5c2f547838ece283c3d785ad217a190c36a8165060212447518e0f032e3082392ceb51c660bf4392472183721d9a36dccbb1aca065462d44bd8db612f22f2c01f0ece283c39d87410e860bf4719401f8ece06e400f459b87e205941fb8469199112ee0a689d081671a4c1b7401f803e1d9c50a85b30b3606ec50787270f861ebc3be87550f921dbc3e383bb09220c04224820f0a0a157c6fb401f8ece1e9439087830f420da40b38165003e0f5c095812d1d9a080c65c8754803f007c09c87830ece1e943908a0f0f420e5c1b483510376059c0b28755199232e45088023040607fc27e85e5096a12ec25c80b30e3a0c043c640b3829a0874801863d0fb625d43c2401f8ece1e9439087830f420f4450783a7072e0ef40b2801f01c217943aa8cc914461c9c01180b3060202b43c6873b0f6e26ec3d9401f842a007c00e810b027d1e8650783fd003e00641fb83d31c0a0a941d3812b025a09cc19890c90b260d2a3c1c7a50ece1c84507843f0f420a741e98e05072e050409690c9091e17943d787270602274402f87488bcb1d9c0dd87950e861f642f287828f431c840dd8a0f068a0ff400f801907ee0da41e982a1074e09cc19882f28e4306ec1f883f708d21c823cec3a705991c86507905303760fc40b280131bd235b43ce874d0e421e841808cc8944705944b34a2196c2064c5a64a1b8b660f5a50ac16702ca161c2c481ff142704e40db4a1187e205941fb8cd5216215242334a0f814a12b486445e58abe04042d1814704364204762863d0c7e18c436882090de6))) (q (ReplayFast.packedGroup 6 0x4de09b8b4c907f20fc44b4941935a24fc432902d134d09be028894104dd29ae6548293051234e2312c5870c4915de2bb89aa8f9b065c3e64a6796ea2cbc5b68e0116ed29861f583f509f5297e80b827f05263642524ca4918d60a0463e4a5b851210540c9900494b332ec6a18d4b14a311e403982dd1be23e4a527cf7f0c5d292e13f82911b1929261489064948f262c51c846a941f133c64248ab915a0d4c455496f91723b4444b49119b92323c3158d8c8a3f2444452896b12de283c477442d885a147a522c9a71c6624fa521c51b03f5138e23f802287f70034317422987f608a42714a3d86a6227243ec8930abe238243bc411082a330464d439990fa0e7c1cc88768a9f164c2c4854e947310bc8714a3588fe0ffa516c28b052234ca511c58d14450c7e5f98d4d1aae34cc7088e09063d289e742854d0a260642511c47f0a35285e16a82d905760eaa50ac05104e5284626e8e6a85730ae46fe4a0780a209c2500c77f031127f628d8598936f1b944d3499780a209b24a0c941054525a60fe81d103fd258e33289f892830a9c1b3905e92670d444cb48c78ee2063a457c1f10b3114660ac820303de04fa1e0c3c10a32008a412c7e310062094816882a90db21cc4f6902d13e9217e40c82fd104921265c58527171d203e1d8882d05a91fde6a982831a79146e28d851700451fa623e85988fcf2ffc6c0472b8e5624da3f2c5350a8e16623edcd3b051235523eccce9051233921a0c2a306820a9a3ebc43912d11f4e2c685850a991f461e582028f9f101c52847cd8086109473447c9819600823e1c7c316b6100c5ac47c38812103c5de47bd9cbe3dca2c8c59108fd1ee6253838c8f6b021430347b3820e0e42042c02d0bd2177c04247b1882600cc0b647998222103c00047979c560c7208dc02f02361e4a3cac15106911e4e01783208f231444821478f88ea0c2a3c3cf73055a17623c2c15d02be3082075cb07154e29940758a4485ef0be417b8a06871b11f41664135871a04d2378c2bb08fd1b7625383928d5b01bc39e46a785ba14da34bc107057a01e22f8cc7f02222d422d3cb4d18ae04445e44207873e0e6442f40ed81da03520f5c3030f8504560f580b681cb0a246bd40c5818a03943f688ad07462502072c30305f21fd41d188c4818b22bc46e87f705ee0e8c46340478ac605241ae8fb70d4a1a5c356822302060dec35385f10c621aa4316820d0b4e04547e78209040e1b7403780db01b2039479d86f10d0a011c3138e6301891e0614b89fc8eff013c025813e863f133418f471780561c5a3becfcd065d19262088e88812b192472b823680a3025402844ed812a13b2331c0950cc5123604a848c839f02540e74109812a04223bdc0951f71137604a84dc8ef3025455a4777812a439a3bac095101d1dce04a8e5889bf025426f40cf812a033a0dac09503691dc604a8e6c8edf0254725452f812a14ba3b6c0951c05166604a8598827f025409f476b828e280473f4769919e0d4c465474787ee153a137c09500a209ba001c009000602023a2c5b306ca258a3a1c02f005a2f2206ec0bd021a03723a0c4b91c351cfe0df87ca8e7b3a440178f4a8e6b0fd41f7846883b310a43584095812a3d8c0ec47338c0237b47c2472d87de119a395c35312651ca617f88988e4f39dc0ff47259d5a06ec73b472188c621d219bc281066d1c6e2178272866f0cdc38d8f6b1e751c76218846886670ccc166471b866e1af238bc0b11dd513ce20984f28e2b1fa43f283990fcd1c4e223844b10911c460dd818a8ce70a8473e43bf90de0bf443443bd8ce6271a04ac095077a0efc388886d10dd1c461de83bf1f611c3617f89488dcb0d4c4d144a9848a090c00683eb04dd12962c9858909521294359c6650a9d19ce17f830113d5199627c84f7004518364b08d88863f030418f45af8bb23d1a2cdc5ab098114e61ce85388aff007c3aa404981ce03a4024457989262742028c0511fd5159e05180208a73040c6f7869904350df6081814906f914ae2ae83990d6a1a94359450f8b2616242a6450b82ba3b0a024c60d009113b621990ce844f089c33244a7844e159a1ffc2270ce5041e113810687ef089c28743b9844e3ae21dac22721c908161138fd683d7089c79241e9844e3c520cec227094d05de1138e7a82b7089c6ec4151844e376a010c2270041008e11383fe803f0ed40ee802303c60ed400f820281d700cc0a9401f804605dc0a8878f0e7a007c0a382170c7a3904320862d01d618c432285f502b6039c06c80db03d207ac3dc87c90efa1c542bf8ecb040a3f840d7819d0e4e024c36085b90f7a17647b98f1a82a3148401183b502ee059c0ad816503b62f845f18bc317ba2cb45ed8e910816133c0178fb300da17fc30286031be61b3c7098f4509da1b840e2856f02a21c4c02d85b882a3086432285f51cfe017c03e402380460ed40bb815082a7133c79941518a42059c0b289b103b6077429c815307ee142c60e4023876a05dc0a8802303ba076c0a9415182ee0ed40ee81db0a71008e011879702a218f4318864502ca059c3bb86930f9e0ee400f82110a5600bc074814d1d221f6c3a287850c0e040476585df024e022c7b9452b876a008c0bb852a82a33a9410b87d702a206fc395452b82ca059c60e81db03ba142e5e18c29017e133c20586e51f95) (q (ReplayFast.packedGroup 6 0xa44134479189621b768458d7b050a2ca22c8cf0b0aaa11ac217881d1a6a35742068ca9046111f6207879702d90d0e86b813b07f2115c262857f0a22435c814834308f604c436e42338afe327c113847114da11f40dd84191bd20034756880d002212c4454823314923e2c5258d548467115c26187910b2208ca406c1bf212a422c510829101623f9c40643438a22047481483810ee508ce22b84c30f22013431783431bfa04e4194404d84e208cc02682b71bf9327e53684b11e16327223ec4b114da32b416a84570afe11f4454881d044e1e4615b82bb04d643443c8447d896206ec26284c314da32b416a84570afe089c238847d0eee062c64f4cad9e162fd669a8d5d1a9e2fd420682891d1232a63278e131c3633b264fd0951af6422c1428b2684d334cc1348c509037206c6aa4a7188b2117c2bf84a70755206e5c88d591a96350c058881a94db06fc5368a71193e353c3f780b1171529c65368a7108be06ec64f8657001a3ab484a4c9f94da118c2bb4a6d88c612c464e8a6d216d32766ae8d4f17163154676840f146529b65388a6d08c621d411e829908b2117c26184c5037606fc2bf8aa7158a0b5c15b82bb057e1e540a88619002e03440538159027d31962078e1a94db0b3c23188750532116422f84c3098a15fc5538ac507f211fc51a84a714d92b1601183ff09ba0d1a242c48502d929c6538846304ea42dc69a907b18a9261e5548987158929c60dd82a112c229c46324c67814e1db2632c275096242c45108d7b19820eb43278e131c3630ee6168193193d29c6231845f098613145384c2782fa2a4c5648abc94e32a9c5384b1f802e2c7a60dc0fb17e52ffe3b88aae813b055c04e4be386ae21aa5eec5b51d5d2f56132805496d72e3c0cc8b4c96d316643ba84ae866f307c19b8c3a826b04d409f4b5f85ea028c7564b4799d2393c5c34b29a16235ec5938a3b08ee30b2593d0b1130e35ea256c4191ced029625680a4964b416c14982891aed2c8e6ad8d35051a32d46ad8b8b1a6a065c3b240a5814a06da54eccb9216d0d0e26184c50afe198c1a18a9c915722ac1ad835511b12c861a58874963f0054085877e8ceb003433a41f98a3607e258ec0f10da52c464b082a48efb1df45204b05960a2c4258dccf1032e327a58cc961054113d601c90d28193418406f80c9072913be11e803a87bb13d41ee84ee909321245c94b179aa606646284b15997a3172589c77f1d592c4637d900b21ad20be1ce882e866f313419b8c52961f064c65b4b0d864606244b0818b01e6438a585c20505dd0e3616c82d5070a0e32584c97f1ce224c24f3c9f510e63a9c4f34b0790420d5c41442c9898e1bfc1644817879e205c1d7470d90061c344a9491981ce24624a4c94912a52c161b38d8895ff253c1ab89569293252417e895495f70d9c86b4af98afe041a507ca0f187d2bd637584c693df27bc1a989e095e716ac2cf89ee95e332642b88c92956b21ec70a425f84be0adc0114a23820e0e524d0c593144522ee26c836c902f129c2cc47e9893e10f2389c1110e25194677d83f90ca104d609a8ab48e030e9c380447b88f61fa230cc6190599205640b88149173234418188ce914b229445d83031171211e10283a28fcb11ec23e87e48f7b11dc3de48179c6a205c17f89a0836b374c423410982123ff40da48c78eee231a576d0a5117121ee01b887a93fb084c4fe4a6da05221d233ec67d0b3126f628981e8933f0db470b86811e210fb61f983ed08d11996332854e92d700c4536487b805e00cc5994815902a267c18089bc908f41dc4b5479d8f3a0b62396c3f50e591b7e2ed86de8e271024000444d8e2621ec226884695d7081417a4ae991761fbc18488b895cb00c473c4ae3839607fa433c867128a26f481689c095c30e9c1e78add9caa1dc256dc9ab116a11244d44ad59c162b4e834860c93772cf40168b5487330f141cc471785121c5a3a0c4030e810df61cd837c828f051c4dd4095806a025206ec02d01b92b46207848a8df3026405b414982921be2567c3011d290b2e1bf82cf07da0b2c00d83ef06611dc60b98770959710e42cc42b384460aca2fdc2110bf526ee1db89ba959311dc4c34a05829a2812563c5a51c4d185e111861683d3047c0f4499d934e267417f88128f3b1e7416a44e38afe138a562cf8b18952b060fd811f02b5290e521816503ed2afe628907b1a650ee608f83b8957713741a54ab98abe37ea359c3211db2387a113c4570b62089c359495d86aa257255bc1510695138e0bb84e2956b033c33140478736011a1e0c3c10b312ace2518434955f1dfc0c6498d88be008a4c4c98913192ab67c18e1a946b163451a4963893a127c4b14aab8c4e1b32554cd3b1db6316a553c1450326295a552cc550332356a551cc551db634d2550c17303161dc60a28770903f207c5504a0789da281a550c9611e3e09aa4d7c223135d18363068692953b129c3b947b9831a00543dc4a9b916222b41cf883c952f055c05b438f820e0e3a54acf1710852a46098807902b5216e4b5892d12e240b442d4a8b873e2172541cd5f0332315a540c8cf1ce2226a50ac7031c7e391c50a4a3d947a228253ec76d01bd29e649f8ed1134d29de0ba84b692670d44152893294e700541394a718ef213ea536c035165521b64368956832b32c462581951a71) (ReplayFast.packedGroup 6 0x2eaa539c0c7069d29c628f81fa94df41a419583310d2606c406740f187ea145c07846818b0e1a02536c0311dd129ae8368d4e814737fc4b080a294a308146fe49b393660d1a525c02d00662d42523cc7b1afe09546d34a2d819a1e523a6c01f0e99285e5378111147d028605082f494232ea463f878b1a19266e0838554932f1a3c8308ab68573008405082b8930726042248982930f04b470249799fbe265a404c051101125ce58f818c903f1a4c40f495d8162403233ec0b110250bc61e7867c81470bc417780a3213d1b66592829505220a2c6b841bd837a1b624a0c19319ad159e4cd899905fa25e2257c4af0b310286050856692273fa46ea896c91cb262c4c448e39bae262206ac0d50229220624984911101235e6228197183912be3b884ae903701e40a840b38166080a0adc15b03fd203656e818c90130da41b2826c8ff3230475987f08d1b1a3419d47d991ca238a3e7c05f0ffd1c9e28d87268f972a5446747979152017c40443c18b0e0f023c8ce0b10e905560aa82028ecb233c768889a878316342c983c08e570a3483d46ff81a242ea375cc99032e30a236ec32b20a20c7a36dcbe310e5142e036850a8d0316342c985950781029678286fb014904d607a851d026a3c422c8c4750ef1155625383948913086c44c43379d6e2272162c51120310a160088a10832b0b14539404d832a013413eccb91169065602684b114d60a140ca827c850b013414285b5098e127437f82a705460d8c37580150f390136026828508c60cda1a1c8b500c6259219bc3c509622aa41a18489115101360df84b10aaa013436d8e0c809b0a1416c83a70aaa01341b784c3087e16d42bf84b10d021644729877309fa0cdc36dd0090fb61f640148672866f01341a881bf066d16467ee846b1caa0f022aac28504ea0f142588489009a0d8c1a8843f11a6226c83f88ca868740243ec847706863e2a19bc931101243144c14285866e0a145358554866f0cdc0df84630db638341a185908db70cdc142846305b20e5c540834316111a060be8ab10512309a339c4770ef1193e3f587f511ae1fe219bc33706e6013222bc477188d0d0e072908a84fb06fc2588a6b0fda115c1a141958db604dc0ca8b1b081a09f41d64337866e09d414285559972155465c81bf09620d0c22b87ee8aab0b641cb81bf09620d0c22b87eb1ce21fd228fc1391521115e28f80b1170600ac22b8b608a3f02c45c74457884a2e3c3e78b82868742246a98d3319661d945c34337866e0a144a04337809a0db426284c304ea12c416c8c2708be15fc53883b1142e0f02179cc4d185a314460f8a51189d0a161a8804c844f1cac1ad895c809b089c0dd8961009a0a146ad8d5d1a6a34fc0159085154a3dc462a42879a7206646254285809a089c0dd8285161a02b44a542858b621eac72e8777154108d60dd8960844f013425882a7164642e465c88a8815b0a9c026c0ad08ae117423182271bd20034026823383760632026c227046602b42da8e05025e04b409583d30986118c22e81bf0f4e13d46f48ea11ba2004416783a7009a198c6fe82870a3e206c25890b5039e1de419b4227815a08cc2da81bb1c0a04ac11386d30a2607940eb8f26844f02b423181bf044e0a147064227815a08cc2da8e0502561e9c09684c30376118c0df8235145a013417a89731152244c47988091262126436e404d8b6a0f4c1d382870986115c231857f009a089a143c5b51c0a04bc096812b09861174231857f0a220bcc1a183ff08f637f486840ad846616d425881bb1c0a04ac0568555034600e406f9061002e0d247568286891335ec858908b1442103405884888aab193c339845f12961552339c1bb0d02258433946818c9e12c45518a2d1652137a327c1bf037612c458683230c9e117c2aa8a2d126222a45548681122623cc40484730dbb05d47f0464f846616d4702812b147206ec58684c3025e15fc258846b04ea1b741ffca3900460ffc55d40ad837612c40568b0d0c9e32723bcc40f1f123852327c1bf09be017c58340ad815a12c4143cc9d037e2c1c14384df91960d5c4694287944202c484540ad846616d41e980ad0832068c702812b098615fc1a4834d050e0ebc1bf8a34850f16d426184191c0a04ac1a683d30afe0b3c51a40ad837602b42188b0d12c20a844a58286815b02b4258864f11690c7e26e832a815b08cc2da84c31c0a04bc168857f0962078426f80ad063e09d422f845900461b762388681964e261a18fc94b17e902b611985b50986381409782d107a60b540f08681074e06fc25883351f9a0c7c327888b11361fc442188cd11aa398407380ad028d193e36e8aa285a31de4168428584ea28b414242878aaa11aa134c00d04e108ce53681bb037e08cc134845d04860a140dd8a6d037e08cc134845d04860a1a2c8c0610fdd0a1e51681bf1c1909a61348419034639f4143851f9aba353c69f8cb51716315413f80b112990a1e73e846b11be262c523908b02720a1c3e5426984d20a1669a8d4f05123832134c43f13162c3419188df211635ec142851e846729b4258823309ea164413482358afe12c469a8d5d1a9e10340158289046a193c709848708e2089a134c4b114da08cc27a859104d220747e490d702760d0e22b845d098613142bf8343158909a653681bb046613d44b087911152))))) (q (q (q (ReplayFast.packedGroup 6 0x3640ed8a3e806f00dc0a2440d82fa0a346514239828a065c39540eb828a05cc10a8cac806f29d452d8afc806b05f40758415006e00d40ed8aa702da181c329840d0472287a206c17d01d6051451b8a5b160503ae0be8a1914a603ac03684110e2e2992075ca7f03ba295a01ac17d086600d40ee8e3f1f1a12c455e8457152500d60be843302f600d4075840d09623df2206c1450326294c2068a7a81d700d455380eb02f511ce0588a64806b05ec239803501d72a8c29081d1016203aa239c14502e601347be403590ee05f4109820303a215245928c27006a28ec53d4035a0f628fc506803514a910867af8b12846f10c458e420982ca05dc25180f1156506a61b382a4812b16c47574091980204445cf4071816201f201fc21f099e009c05f8163012a1924383823701f203ec325859d0c4200fc7fc81c9020215ca01ac40b099e009c11b86490e0e15bc2b5864b0c9a02540a18621039204047fc84cf017e058c01a821f01f6024410484770d6200fc2b984210e1500fe01f80710b710246282820f01ce02fc0b18035043e18d431c86330c5a1bbc09386b9151e020c0488421096611cc0d4849a8fb301ec02b800a8deb1f644584179817e05e22e3c0e9123115ce2b986f5010508de2e3823689c313843f041d9844207620f7c1ef1401265e4b08ead0545206e0148027179d18a672086291c79194624981ae85970b2c32b800f002219421fec40f1c29096e2ff86050b761b3c12d83e10dcd007600e83fc84530fe41144817844a32c234bc5951919145e28b90628033006440d4581883226f2237c04b0b0110ce117846e84a3205c1d8424f84a2093a137c43304dd06760b3819c8d23084c537411f823e29c22d0c691132d0ff600a869684530ff411443b78b420eda40dc00d103527561b38b0493832d3483d8b8289c7008c15d84e292fb080419148dd98d2319a141cc6f05260a0c6354567852609fc6a040dd81ba159a17bc2f7212606fc46e42f7837e0c0c7e140dd85ee275c18189d4817b02f47cb80dc928f25f44c28931028e2172203c9471902101c6304947881210546b84945928a16b42d189c0928b25142cf894695eb16d457a45bf851a101c2df4aad881219a46fa86090d8605bc2258e1e881b103455645ef98322f645a28bef181e02c41f8425583320114014816d0b960954399814b0bfe16942f790ca86cb0d9486b4bf78162401251ac425146921e65fb802d171d1d2e3a58c9282a305445934399873221e2417c39f105d32c60b18f7494b3355452c8cf28f9339dc1d981f889ab1f2426a492b925637ea26dce1f00de3d22255c4ab18b2312c26d8c1e895712ac83d85d11961328e0a28a57159a1742650c1931941041e0838330986300bc7b946279d1631620bcc4cf02c605e42fe86271f952dbe0178f4b2035170e0e680f08a7f3a442ff8df508ea01bc158837507550a16142865687830f041a3451f8a3e26840fe44659862119465185c319ce119465180a90c5614fa2e1c3a119fd14fe29f8d0688cb340c5b78d0708ca010c05481930b8511960df827505120a4413f8cf71a0a33fc20c842f08ca15246734b6f8152102414985d08a7f06fc218853f1a1206e436981e303da33746188b6f099e02a466c85ff0c0e18842ef8003038d33662098cd780523852147c02703320a3a52dc0b114b5333e20c8299058d33063c985df0c0e3cc2624c54915190eb614483ac8e6710240cc8fc505061cca5c0cb81189234ba65ec20103c931266248e911a56181c2ef8e5119c532d626180a0995f02c47288ea921d116fe2df80051dd91f3605887cc995b01340e04485881e1212134c243048a0fac1344a07867e281a38ec4190e3932a64098c9f80be22d264ec02f1eae3fca4c3cc9d130d07ae1ad81ea8bdb05341ab85ec930f0d8c12e82c3130e0bd2563c5ab05fa38dc5634c9d84ba326e2c4859306c64052554caa9054d32661c682d51c76166264ac4a505e92da623d8b6892d734dc51d8c5690f7153c824446f90f625aa15cc46f0435081610282b880d303640344337866e2222646c77f0fad207e4b0881e98d30a4c13f8d9298cf36ec1418d868f9b12e43e64c4785062e6a356cdc90d5a2eda622cb670ba22d52614cc8d0972323a613c1450ba229fa356c6ad191930763498f1f04e51ab63568d9e90c7103c591486184da09ac00690c6889b113441e8863089221824c1d0c320f2260a26cc4d91c2d21de43b8c6897eb3d943b24be383322f5a5ddcc951b1e18ac6e54b5788360b1a594c1bf08d922be0d988ae964f1a041a74b2582fa0a2c1e645c78822171a199c0d100ee0e2c1994b239636325c2058c9896371024202840319351dbe3b7846c961312cc8104add84ba2c2a394ce710e512b2e5dd819916ad2b16560858d14452aee0c381e89257157c4954ab794c228742aa4ab1831610d472a8aca887b166421e84a695531c6c1504aa38426080a536ca6d07590e4e2c783928aa716cc1b48552952b0a8c4b0804c946b05bc2048f0c9397272c414830113e1284e3478c6701bd26f614b8a4e8f9308044de42c58b660b12295c1670f91093e112824e84df165c137422987de08a21dbc3b70a55217e2c98a348f7305943dc43099c9a0c2442f419d839a146c0fe819d1425206e13080a0877b04c409c881a86130c241de4a918332) (q (ReplayFast.packedGroup 6 0x19a44b28609155a090460843bb980a31ec1dd8daa8edf0a4c058880488030a5c1218245024a3d3c1f58401001a09c419e876f0eea1dcc3b8477596a6321c05884b912da06fc40247718ee212e47e286011bda114c1ef8f8a8ee3149c5d8476f852e0914006824307d609c419e8f4f024a1dbc3b8877383322ec4058873d00da34523b8c297024a3d3c122800d04860fac138833d0ede10041498bb112ba34523b7c293190d1db618089cc8ea332dc6b0894d18ad1cfe576883e841f083c105820d12151cae5338b7285a70b4c70d46678cce2fca371cdf10b89199e5988bf9179202c41f88be48cb73e1c16e86670cb5149e058840f1fe6172c3038005145d147e125851e87c3149c01987b11daa18141f086cf0dc5014e74180530e2d166e0228786878f0f1c2cd472181520d4c040471583a227fa385cb0d19710e6e38a882f10620e6c41b441188223872383ce410c623bf432844ab997212aa37bc77103191b261a88790839f07d421c818f02ef005c0e7403f8afe05da018c031007d1ae60188b088d6b00c4385469f806225d2342c0311de517de01885f6824f00c409345cd806217322fcc0310bf1160e01885828b2f00c435c453980621ad2295c52b158114b66a88d610972357a239c597040511963e984b2882f25fc545898481071bbc041431b88e6008a018c03103ba1eb2018c7a50f1a1e8c018831b0f5d0eee08887b504810c6e405869f0d921b843a840318f1a1e8c3d4831b0f6e00c42058e1d1f52195218dc31b0f3600dc3d087a9077611147d4866886370c6c34286091d221ea21abc70300f10d4e036806f08c90d2e20b853d08cd0b8614d829d02f601320f5c0b70ffa017c44140b78e0e06fc0dc872112063a9432086ef0b5a02dc48081eb05c2241422490e10a5a1e0c47e84fd11ce0d2c479836320560c8c4b090868697018c39042e1837202dc48087211fb2018c47941eb83720d440f58917120907ae0f583510e0e06e41ab88fd1e3a241c2c388f9074e41c442688ff06960c4c29c41eb86a209ea05bc707037e06e44818ea50c8a19ac35581eb11e623e483880b70dee0d441a988fd21ae15f412688fb09220bf41708e3305520e5c16b46f783721c1c483902d109902de0dc8707037e240c75286450d56241c48286f7016d1c860dc88828e331244460471780420c9c3d94707837223b236ec6511c863a6a341cf0713d90bfe3f1886905fe21ba048c0911b1d198e207840b18b907be468889b0ff222a209ac13506d900d601a81ee8c9b00d453e4285806a0a12324c035140d18d601a88088c5f00d464c43c1806a0f022d7c03516d1166601a86dc8b2f00d44574595806a2aba2c5c0350edd15ce01a8a12887b00d421e4567806a2ac2297c03512f1146601a8972895f00d425742f1806a0bc209ac03502690ffe01a83fe863f00d418f42d1806a0b42282c03517fd13b601a8b1e84a300d412844dd806a1f9223dc03508f512ce01a88c6894700d428c449b806a2802246c0350efd014601a805088e700d42764433806a198a20ac0350919073e01a81ce881b00d43bd43fb806a13721e6c0351ded0d7e01a877486bb00d43b940cf806a033a1acc0350a5d0d5601a876c859700d42cc413f806a04fa155cfc906aa276a12fc5670fed08e66968f131f5a27a210fc03520a2137210cc0350a862da210ac439157506d639f81b484270ab42d7417d84be29420bdc4a11e0a2d7a0a7c5710915051620c842f053211a209ec4190cad04ee01c82d8825f13340608fa6816f06fc4388873108611242d288570432190437790e110d604bc43780b70106214409d836300c6217209dc15707aa382c43281b9074e2b4a05bc157108606fc43884490b4a086432086ef21c221ac31e835106be3c741ea885d0b0e21941d381b920e202dc4268e75069618a423790690d262142097c873108606fc43884490b4a215c10c86410dde4384435835d029e0f140df8871158e0d64738886910ba027c74f8865056a34b201ac58b0b2e00d47c040eb8c0a1b3c7de40359c7e04bc075803502f605f401a841901d6165c09e8dfd0276293c512413b827a165c1098dfd02fa28a409d8145032603ac13f82aa82fb04ec10f840f028a064c021812f02fa37441098035083203ac2cb813d0162406c10a85cb0d060b3c13f8de91bfa0fec56c421f946e051409d8193025e05f41098035016208541678a4d19822bba10ac21301d600d47a7880505220f32097c13b042604bc0be858b07ae37440a2819302d21f2c3038a311f7e2a7a109c13b042a2c0c0e084b102fa05140c98a2b2036180c7098029081e03ac01a82131d4200d41678e1f15cd084e515901b0c0e177c57b8a9882fb03ac27a803482f70b3c750413b94ca04f42cb813b1bfa00d420c80eb028a0b1c7508a1908e6294c51f8dd1059e010c5348a170e321e1a09dc035083203ac0a28213042a37a450c8473001a010c3178a5d04fe1fec3ff8175195e294a075c0350b2e162c07582991f0103ae2cb80350b1603ac14e8f8081d703ac09d8595079a0d3415287211ef903ae2c58035025e381414e85971f0100de16782ca806b00d40bd81db143d00d607580a902fa00d45668037043e1032075c17d006a2b3401b80eb043f05140cb828d008600ac10f815f047229ec529905900da3ddc53686550fb2) (ReplayFast.packedGroup 6 0x1a365db8b55146a2d9a135c33d04d5058e0ae8163187d151e2a385b68cfb09d41b7894b1b0119963a287148c9342446d646299b8a322c68d8bb48b3f2a6c181904a8ae70b041d7434386861556654854d127e15541758a448aab06fc4d390a905d639c41a8857d0dc9153645a893f193e204c0df8fd9037202dc4d489ab15b616b475286410c7a1bbc31490e1122a268c81580f50a3a25844b4454b8b6a0da42318963098d12d625a856b0b05146e3cb851580c601843f8450d9cfa1b4c2d885c3007e1dda282c18900960bd2216c85f134210b2276cdbd175e32143c78d9a81b7036c37986b289d305343468f9a87a7406c7e28db884fb1434273424592c205ea083c3a707a5033e09f80cf020d090e2078dcc831b06e47a78243048a0fac006818d04f90d2e11e822920dd0c3e29e8a61069509b643a864c84d709ac13683f5061d05f60be8aea89c7320c5a88c3318fe32147f68de70dc112966048c0d0dc22fa2244c9410dd50ee627686f6866f086c34c8ea6840b06fc468830305fa0e5c1d5820511522304130c2b50a5108162d588590ed20f2435486af0d12191c13082b504090986464848910810816051905d06f209342c9858f0e0641c41ca832f03fe3a6419b41cb852e08ec3f48022832b080c3264115a0e206e40ca81cb0c1a07fc2c38f1d10ea26243aa82a50372072c30690711e3e2854096819507960a9c11d817d0229072e838819507960a9c11e823b054a059c0e5811504c208120cac2010329045683882a7047a0ee478e81570b0e2b8c08a43b9837206fc1dc860d10ea26245fa43b983a20652139c3a10549065615382a5037e0e8465c819504e641c43d381f703fa234c0b385870a363c7420d823b1d7629aa139c2a5074232e48388c250f4e116a0cac1b906460a941d083f307f206541dc800d002209cc8388e6b184a1e9c364864c832b0fcc0ca43b9854a0e8465c87750772161c78e845ba16e1932227c3b30e4d10de4d0815a8037006c51643bb8a1e2b5a1b2ca6b11a50d66267815e82131a5c08441cf8b0e073a0ecc0f317a900d6098803482bf057c0ec42cb8b1a0b2a00ec00f003908a628a8228867f16b419f4019802e006205ec57f09c501ae03580bc864b19d42b94315868a1f22176c325156d042608485048597161c32440a3856a028a162c8650f3626b209ec4e90b3e04f2127c315049d04f621f813d0d710a7e08c8916827b13f42a54013916a04f40098b17211610643b74285962e0a7c84541b59c9e33a209ec13d1e9e06fc45a867d16d504f61428013058a10640da85b51c0a3d64095864d1d4204f41e180111b12326c20684fb20650b163128285002606d42da8e05025619341a683c2850b01c432683ef0026068c11a8cb9037e004c0d18285058a3a3403887ef01622122162c013034608d465c88bc850b004c0d1823500e2193484488bd14d63a341f741b5802615dc3264013836a0a1420c8299053a0b1409e8e93001a004c176845b08c60b2c0dc8ead10ca0ec417583bb11690b2e40a8ae9192a129423787c7136e4252162c1b5050a116c14e829921aa16cc851857f025204ac1b28f59083204f41d78011094e0b142c9854f1ef6153433242c586b21ddc165850d20650a160da855506d243542a985b3058a428c2a88e5d0f56250c22783af0afe0fdc14281291bc60e5400682c1086d15562aa81b504ea1d3c3d58943089e2b5c3d280a907420ec417587508f4b1eac5748815154a1f1c4db474f836a01c42aa874f1972007c3d2841b1bc613dc00689fb0f5241c40dc818903ae07923d2c0710aaa143c56b87a50f53205478281c08f4b143c56b855500e20e8c854474f8aaa06d43a787a50a1e2b5c57483a31d751e9620d84f713f62ba44238eba8aab2c5c45a454d87e611ec2aa44658c9a0fbe07d866685db0a742ce41b59d421e94176850f0a9a01c41a88243024a09141f7800d0022259423285b114f21ea40da44658a1e0d447f88e6b1ad6119465c896e8a9b0914008824307de3a8417685b30a9a144c78490328f4b3a843d247a98746244a3d2c2ed0aa11e8e209840f1b791e8610e8e99067d1e6e1ce89a48f2311644c6478d8cea1eca371c4750dc51e0e0158029004a2d3a3a1c6670e8600cc5a6477f967a00cc4dd477b9d5a427c26347758a260ee2198c98b06e2193210fc21f06611c1627f86b08aeb168c382857485eb258421a82f4823f268408f4773856e2c2a075c0eb0f611dc62a4829e8b3b306c6a74293804a100c14987cc89ff13fc2ac84eb0b3a14e47fb464d9a9e2e2c0588c550c9a35723b7c725001a04f2326c3f119d90c7e253831e853f106414f45e7807219322d4d011157d169e468805f104d12a623484019caa0d7a1ddcb0f0b4d0cfe2d485a314110ba60df814484ef3dbc3d8427193a612dc48442699e223ce2038cf4f052e09a41388125095237040388bb3184a1dbc6d4407187623d3c14b8f0904d209c413b82e9067e370c6e08c89033232242098bb3005e304c08887b10bce181c00485df00e236a219fc29702490ba61348271052e04946df4269852e0cf41344271852e1004092824307d609140068271067a31ec13b8297080204947a784a905b6090c1f58245001a09c419e8dab067e003c7848dd1174a1dc46ca82e907760bc41d843bb974a0eec6d24771888a))) (q (ReplayFast.packedGroup 6 0x31e01c80df018e1a3c33a9061052e05940c081a70476047c0d483ab07a22b840c8835483530e9c4cd8a2307e61f4c0a8836c834f059432b83b1075e0fac1e883cd158a06460d8819083030b5c6a8838f058905fe06c800b0092013c32641778cea076c0278e8f18fa00a420c80391e1e3ab43928513034a36bc295840f00ce05b468585ff08ee099a027c1df03b6013c290835114d6106473b81bb161a137a0b1c4191cf9054e20c846a809f076c46981df06a200e42a8854f045610c4869829913aa19d425985b30ed1012600580d90092077c1a8804f03b6052e2a883648187100c641404981b2002c02481db01862d5c6ab40c38186077c64240c383b6013c6a980c303b60a5c13a840901ae095469e40c383b61932024c1db03aa03640058c51009200bc5c340499a42013c061805b0091030e267841302da180c709804f1e1232cc6a98d55084a26bc6a382cf1aa21b846744049882605b430385d502c609d4326829713be01940a584cf082605b42ff86210c1616ec6598d3d170e35346a9909d02be095c0bf80491f4a030c29185250ac217ea02dc03920c1013e74781db03be07543268d57199e013c6f08c51082605b430286cf08263cd4690404f99660a0469e8c511bc23da42ff85bb15bd002e06c800b03b62c5c02781a502a5013e8458d5508323ab4369804f03aa0794521831508e212c42758c508017002c0d2805b02a731445a38d5480b7002c06c815300b62f3c40d817703a230fc05f816316a2320c0d281a318d608840228585186505de2a4826080b730cc0b08c83179e206c0d28b511fda01b430a817718f6060402d80bf07cd0606664822118d61e0407d864882ef0894060805b80b617220a9c00b02a606942c48177033236e20bbce4f1521054e00581a501b2054c71c87670326393c5b241538ee210c40d98419034a06ec73b81450a8a05dc23284191cee14840c0815301f6349a0a9c1811036054c11b418197d230347278b3882ef07b40bb8fae8017036440d81a712c2002c5e78be917fa066402286671816074423284191d5a1b4c3b88c0d16722fc430685ef001a005c748806d0bfe180c40b8e13180a129432b824b065a0e9c29f8c028017206c0d48c3300162c5c20c8ead001a0924130400b92c231ac022822102c205cc0e88c8316a230fc03680bf0b7a002c2e085850cb2176c0c08c810ee2098607d8c7c83031b343348477044205842e28403084612dc17185fd0c3e3d4479b84d30c76060424541a983520a140e88260850b2c5c2328d5684c306a44b0881b046e11942c48a9112c2162c30386030bbe384c14280bf04c1162e7488ec11b710986036846504c116260cc8d0e84c305740cc8a851b0508de0ae881b1b7a344c6c38baf170201b41108045203e3a420d4c9611036104c1308237048217fc30386050c0618842ef86cf1c260a147fc81e30da606240c5800d002e0fac1fa82030a423ef45238de9035239aa142cd2919be2dec63289771ee508de58b82370da6144c142859c84c3074458b84191d5a0034124859c834f03640d3908b1c72332440d82610326329407d908d189212c43394261834e422c71c8cc908ca206c6198c8516a2308423b806d081609840d18c6b044210a40bc83e783a230fa130d08b1992069c2a480fb2119069e5e7819317bd036667c8d73172a318406c8f451be617fc74840d9972a34cc06c81dd1ae9036606c8bfb03b634ca06ccc611c9e01b42c4810f021a090430286cf0c0e00bc0ae8ac301b203dc0d38f3302a60f741f38f210b92098431c41a798c2090430286cf034e13cc69181d11a65069e6308e4f01ee162406c810f021a090430385df0bfe1884561856f0ad6069c0458c30834f17dc093862d0c723c8c7e586b5034e398a2c4cc61048200bc7a1458580da3b9c7f64583860620f229ecd6718ba1ccc6a2426b852e09aa28ac29711510fde1d883ab05aa1c3c15d83f70c5d0a0614082911a7911960ef81dd05a21192280c4c3209113ae014877887f30fe415b8adc892b2c9c1b6439d826604b435b8390861f12441ce42d1861e14f426184c505a10fa60c98be0873b1694260437f8ba232ea1b5c2d9068509167568245002a0e3219dc1bf0a29067e7158e1482773fe45558e1a82270dac326410389d2011419d40e38b4e036e1a1809793e625542d1809713ca0534054821d0c8a18fc2fa863b0da221c42ae85a3029a040c1ce83370a760ddc06d8112812f21c44aa89f30b460dfc0a680b7042206943e087c51166086c38083a71dea3924322863d13e227242c385850b1218c424c8097092a13fc7b380e701d2038c48e89dd027624a44c08f231d96157c34f81c3038e067c34285010d26188c2c5896107d2297c0ee886286ff0d441bf83a704f50dfe4f5902306b604ec4c042618126049a09dc26120e20dfc2ad813b09d627aa1bfc3a706fe22cc1a883291ffd098605b82611392025c24c81a512aa234416b83a7116627ac1a88fff12fa1cec0ba891c827704ec2adc36304f504ee18289c9116602dc04b849906a209ec4f58fff0a2203ec2ad813b0b41156e4aa88d117a6064c39d44eb90e20e7c4f9430584ba0ad41824495820224a219dc5a30416438419d85ed0a0610147c2842309d61aec6f685bb0d62156c35184950b050d5e04c835686ef0cdc0c0837718e1) (q (ReplayFast.packedGroup 6 0x1ec42ff867b08261814367812f174a03e419e8c4681f31ec430286cf08260cbc5bd8c171e6902d61ba8f5116e101fe5d7800b149605bc3008ded0bfe16ec2048125173640947c28bad00fe18ac7a085c501f20ce404680b50d1504965d7800b07c22e9c28a8b94823707745c3410180721a3c830815106da09b207ed07d13f103ae70a80d78826090a06ac101024d01fe20284cd044a05740cc8fc5051e03ac2ff8481207d00d60b281c103a200d438180d480cb13141ae845f063d001e7a783a7031d000600080d700fe0e5c032800701fa036408d81250c9a0a2c8594125800e06e4032807f01ae000407e811b01b206fc468839708da10fc1a881251c8e05040bb8761082a0aa42ab8385034e21fc41d89b91141069e2d689d1092620e4443837d110905de0df80d711a2019421f81b9091e39140d3412591020f1c4568887118a228413c81bd1021046e0df846d0e06055c61290a30c6a16a207ec001000e06fc032873508da1194838822f0e3a01243d390d3002240ca000c1bf01ae234403f8397000e01942368465087e06e483880a90232245c85980fd045e051438e841920fa01244ef90d714923e441d188ab083e22046d88cc5174e000460340fd837e001c032807f072e035c2368119122e42cc06c8991200d035e03f8397000e019421f81b90e0603f484583a10842055c06b900f001503f6005822f00fe0e5c0df800700ca11b421f81b90232245c06b828b103a0e8484640d781fa035c24988eb1c6623d206bc4bb01ae0f1c49b40fd837e26540bb40d7897624dc07e8eaa80ff019421f81b9000e01fc005822f05b2018c06b407f8152001c032843f08ca06fc468811b028a1c7420c907d074606e44408f91083e08bc02489df024a07b403f8b51035a2f3a0f6cbaf0bde06b608884bb107501fe0548065087e11940df88d1000e046c38e822f009205144ef907d074610647c8841f037222040928de1082605b430385e90bbe07b40d6807f16c907b6054811b045e012459c900d17d106b6468843f01f600045d38119170d04965d48c7f1b6e331c0008c08823737ac06c806508ca02a408d8b51190a104432a85e11ee630ca08dc99101b1019603280d90152046c146812520f603642df8b50824b019406c811b051a101c05481990491046e032840701b202a408d8cc9074235b40d6411b80ca32045d58407015240346874065800e02a40f68065045e01246408bab1036002c13386070bbe0c846cb8037059e04946d3406583da02a40328c831f8a181c2ef811b059e2eb43c98d98823701946418409015218ac6c280711b5e03ec117804901522f3c3158bfd074201c45ef8c07052a1742032c40303da08bc024881b001602a41168bcf16723f14315811b16de181c5fe8c03000a1754167806500e20a54603422d880607b41cb81bf045e002c46880a9045a2d447e2862b0c0a2e6c36783a116ca174407d844701fe2e1c5d38541175e3ef45d2826b184a2a02116c1ed000e08bc024881b001608b4454840303da06fc117800b11a2012440d80a908860a541418c7d074201c43c28c21059e010c63982230a6e11d4037832105b617641358df50d6216e463d831921d508b67e286070bbe08dc1a141ed845e002c0548a11045e012400581ed015208b45d68c830e263032116c007045e002c116804903da09543b28295115109560058007037e02a40ab83d70b661bd42b881dd175e32143c58d1283db07b46dc422d9aa608bc003822d06a2002c44d800b1da2233c0df815707ae16cc4c1422d809216720d6cbab15ca343a000c02d082608b408d900d000206b47078898846f0b3c39041ed81522eac6408db30f32302a003c275015206e411b8255045e002c12b8007181a103c2e885cb17be01144b08bfc800f095c12a822f001608dc40d81b904ea06fc0548007028a0a5c4b082670c0e1754032804301f63312003c25704aa08bc0058237103606e413a80a905021e8c0b685cb0bfe001c01e804513be188469e8d87031207b40f18fcb1a490a0613a80a908ca099c30385d500ca01140ee8d3c801f0b3c01b824b001a003c3eb8189213e0bc4134426782da0f4c3e1425784aa08dc40d80a916a22f3c12b85cf0ba6176c19086e918e631fc167803718f60894060826718d601141568c3284cf2f3c038826084af08bc00582750152019402280fb18d60a5c63e4237846e095606f80d904ea02a451d824996a22b946194237845e01220efcfcd03a21a4a0dacc250876055c38190710a5e077433241a986fe316a08fc3b1023d069e44385791141064646883991505063e20c8a8d0a8612a20c0c91b138e29dc467417f96b606645de4177837e018c49c416b97c630520a7c76915f642da0a5c8750e1642da08fc2eb0d8d03fe223844b11a5037e43b84650f3d035e0df88ef125a25b424984ba818f0a6c1b18af4817306d4628404f81be4184539836c809303640058049009e2d5c05c81db09ea052a05cc2c707d6076c01c90750cea1a3c26a818e809f076c06c8049001605fc0bb81df03aa0a5c13a804f02e600e406f80b9018e0aa406b8d5101fe047c5078c6b1902138c641804505c615c432e411f8f4605ac3018e130f4633a40a78d5481ff361c6428baf1a26088402280290a15035e34780d7072e0b3c1d883cf059221944a280ff127d) (ReplayFast.packedGroup 6 0x18c42af8f230e0e212a082c46f042a126a025c0a91aca316c3158d42800f04140df81b9000e055c38184210742097c071804b152e11bc1f983eb20e2126c52181d50cce14b44548b6b02222172082c04b000e2a5c23783f307d641c40ab81b90e06126c5218099184a0e84815832f073a0b3416b83428097001c54b846f02ae06e438184210742012c1528ae10685012e0038a9708de0fcc1f5907102ae06e4381849b148610e404c804b020a07a40ea803b02362c344a5864c82372b840c64105800e055c2d981b9152e41c4381804b08de126c2108a2707d60fcc0eb8a42810700044e085270105036605487db0351001e0038001037e02a407180d90afe226c54b805901120be425588a9068608ec11e88d502360414421411b9fb2234c0df80e31d4a18f42d680b70422124c296855b1196140c2f6856d0a71041646a851f074e222c46680e7028d036600380d9037e038c0008c25152e016404c82f9115222d47ec829d07661e7206cc00702ae06fc851864d06861d5423683b309be309483886f906961e7202ccc251181001e65c81bf020a3f6406c81571436001c0df8cb9020a3f641f68058820b06fc65c80d907662a3402ccc25152e026402c40d9997206fc0ab90a308da42c413a827b212a02a406c8c25152e026c554871b144230ec03683c3059e040e39e82f281f310ac4fa40d99e3a161c0ab90a3018632e40df846d2162102c13a80a920e2288461d834d15ca068c6bd40d5841a0352061ccb908ca2c5205dc41b143a3e6424a40b59fea0622057c14d1f36190437786890c8e017c08140ab856a0e4c1bc4095969a2d844a68b90810f103c62240858f9606fc46880011d76233c102852c8107307c5fb8c4a80ff1204382407d874226fa038c531037e0b541c6821880df0aac1ad8fc880b31e741a1404191be1932017c1bb16321432015c059096200ac00884650082320c63f8c851bc20c7436585df0ca6104401781111e8e30ca020c05908ca004476d87a300163fcc3038041005e0444042404180223b6c005805908ca1e8c7f986031c2600ac2588db51c363432017c0491036002c01584b118122f3c606847d0bdd00ae015815d00820e5c02c81bf096200442328edb005e1e8c06c800b009205b460685ef0bfe181c3018df30bbe384c70f8c03006e301411284cd17d211dc0368fed1e8a1ac4242856f00de226c24b90bd1fc218f4213869e80df1fac3b5807c805701045e780490056320c258808280830e5c02c801108ca009c038807f1602320c6de815d1db61e8c12080d9001617fc30382cf1be637d433d85df1b321e4c1118c9d00de02bc055810d008217e40938d110d3a19b431c869b1cb63d447b68479010e041203fc071004e01642328011072e12c403f80d900160b3c2768095061611d423b8d02812b102c01380110962298c639822308ea1acc70f84db00de02bc05586c3021a37cc6fa867b088a43ac6198161034239942b180410bf2049c34e866d0c720dec043c5e31c5e093c79d4041808202ec2dc407f8962021a038c027072e12c4038807f0016021e76d808388ae30ca03fc05908ca12c403f8c33190a11dc20584870d96194c70880d91e9e098203fc059002212c476d830b01b211dc7a780fb1a1501c60088c831a223b6c005878b112e02bc45f8a0b1121016602c84b11b72320468784771db6002c7c5405980b23b6c024805900223b6c005807f1fe618046f686031c26181c2ef80d9012a12c418580871c36020c1ef84530e660a546808d0b00e20b3c68680610dd1020e70f8c651a05016604a80b518e611d4008806f0446020c0618049179e00940dd807f096230cc70f86b309b61b0c02c80af021a37cc6fa82ad03d6396c15882af017602fc7b386391c5d02d621f80830506030c06c829518fa01c40248bcf0022009404a807f09620b3c2f882d31865020e061800b0376025403f84b1016a020c35f40c3812a12c41468ac9186502d67c2830718d6258461040959906355476d800b081210fc2588029012a297c0dd896102de332c2ff8601084a182c6f68f0108a2078c544409580523b6c0058409096205bc3008ded060e332c64184b1046a1ccc6c240878962303470d8be88107384c70d8c3280ff1024061404588c60252008cb87002208bc0228275051640c45d3833b023101165a88a3b002300445d3804901f62ce2008c11b16a22ebc0058b95082600445d280451d1e0a7459c87b10bfe181433d86cf025d01165d58045175d00465d780111756011607c807f00922ce2008cb95175e002c747829d21a62ce400687b11e7a17fc3028b9b0b761b3c022832f066a020c0b18b6500221af2041c549170d011614e90d3001a3cf45cd86211d1e2ce42098b7b099e3fe45d686e703c62ea401b8ba108ea057c7878b64802309d40248b39175e2e5407c8bab21a6004400587b10bfe19ec20986050d9e04bc5d28045065e39ac5bd83f51e6a14840a9404580922ce45d780f900161ec42ff84130c0a1b3c3108351066a2eb40228b7b1fc6133c0e48ff909e63cd40a186e71d9e15bc04185f2808b002c13a804916721ec42ff867b172a181c20986050d9e04bc5d280f917563d3c5d690d3001a3cf45cd80450d4237d48348375016a2e841678ba90ae209dc12d8253074a0f74265808681f3002c13a80491672)))) (q (q (ReplayFast.packedGroup 6 0x55c04e8041143639242c39071000e080c4b48a97011201f40df80590ab6036c0038173037e0d0c05b84ef0ca200d430d8e4106261a2431e8ea5129e0ce44ab4059837e0164027c04f01c501661a18001037e025c17c806300b10106047807f1fb2001c0e8820301060f3c54b809901361c0c838809d184a076c0ab81bf074e13bc042880d01da01041a28c1d05460b3c11d857f086d023e2a6807e81072a5c04d9071013a30947ec81bf1e3a18342c38aa9011e07fa03fc083009e309404e8091000e01fc0ab90a30406074440f860d0cf9024654b809b013a0f3c1a183a7101a020c027800700fe309438181dd0686024404983a703b60f3c04e81bf0cca0dbc2cc88dd19a6133429082831ba23cca049c157000e218421d86350596421a048c07f000e06d46b6408f895a2c42042c3cf06c61662041c1bf01c501fe00381bf053e2ca2027c04f130901f60ed8006809f0d0c0278a97011201f4360870112f603a44a3407d809e0d0c61281b911e22a5c00381bf040611b40ed81d1103e01f40ef860d08de2b8403f8083010a12f45de8dcb182a044442a4085837e02a4226862b0121020e0df846d1306325a03fc04f000e0d0c10181d1037201f430681df152e11bc57081dd037e11b400084b915e2120c1a18007009e080c0e881b900fa18340ef8a9708de2b8416b82a9083e0d440b981db1ba2022461288f1078a0004054815d07fa17fc3038677061a020c3c4893b11d6084403f40838906082c75286450c7a19ac72082e7035e088403f88f680fb001c1a18203009e06e461281d1103e06fc236800101520dbc4a5827b1852244451d84b91aee0b3c356404f809e00040df9096809f013c4bf4071837e0ad41bc80fd05a9013e0dc809f000e076c6e8804f0a42080417a8931130a373c31e8e4100e21cdc39c884b107a213c429849302ea38c42af87070356023c04981c504263fec59640719b9e18fc368863d0c623904320862d0b5602a41cf807111d2223c486849302ea38c409181ab024215ec76e87bd0bc901c605490810572157c55c8ecb0de63cd436f8f72809f001c0e881b910b21c0c101804f10b60374025807101462154475893d126a24ec48f821109260edc281804680e3261473883970156081a027c3510c1a262a025c1bf000e11b438a837111c9010637c84ef0041009e00081bf009642ba00ec5831089001e013801d000e00040df80410742051465c88b880970bdc0004041804e007413a8007000206fc054825f20fa018c062402786860b5400e8001000e009c072828904fe0e846984027855200040df88d1215a0c0c15a88a1108a236c19b88e0803b0d0c020801d004e0a8c1d08082804f010400e82d505b206e403e800701061b4c75683a116320054038899e803b001c83880410476007414e81bf08ca21ec3268299029e007c025823d0372009a025c1bf0b6e0ecc1ff8874804f001c8388299053a19340a78afb13de009c756867507dd009e0548c3b1442030c858806d0ae21cf43a8824b05e50076020801d004e0a941d0864d047a41c40038001037e32e446887690f960994194852d006e0eac1028357064e1d7c010402781520a5c0258027171e33c41f88c58804f00040df84b911a22dac01381991859009e0008fc10e810076020823d03721c0c03e8007004e00740968099020a32e404240278372001c0a5864c803b001c0df85b7008208ec11e836d052e013c7e890750cce00741258095004e42d402540958002025406c8d6519e6196c6a140d9800202a425c8b8f1a8221e435340959a9212e46a54027837e02a4468802716d6012c3bc86630d66313a00ec167008208ec11e81b920e201f40df82d7012a0aec00e8681164e163c257877c812b001c0df82390a5a025a00ec40d02ce0aec00e868100462c9c21e82151481013e0208297000e08ec11e907100fa06fc042801f0176078402781010b1a164c23f82cf0576064411c852c80fb010400381bf013e01f406c9071012a15f412e867f0a521a54839882d0e1e08e4546852d03210256003836d0205020e05480830129040e003826c81b3010403e800701b209b4020807d01b2001c1b640d9a0e2027c00381bf0cfe14a474e869506a2098c17588670a5a0a744b5407d868601f400390710dfa036400f87630ebe1d243978759205901f603e809f000e06e428281030e1e08ec09284f70afe05f2081c007037e0bac1d88cb70a5a357c0cb88d080fb26c4081811300fa046a092c5510a1e0a5c1d1411b908e0e8c27c850e81b3001c04f80d90e1d044e4d8810308c201f442341038372170a06cc29d05323252020c1b9000e03641988373037e11b4003870b0081037644a88ad153639c206cc0d9074206fc4548cb91442051404140d9800e037408140838152037c06c808318762b946bd410380de044a06ec0dd037241c400380a90a220d3c4548417023602548588c3b0ea201b441681028237001c0c486d30316003454183eb1bd2203a06ec74d037241c403e81e503861e9c0b9800710b206fc071800101ba420c49b8855127a247c49780a30b56046c26c89350d4a089c7ed40dd82e606fc00380e30b5a0874322863d0d5618c409281bf0002266449380dd1c5e25c40518992824b06fc00380e30002046c492885311d20bf40a486dd12460d440448c948237) (q (ReplayFast.packedGroup 6 0x193a06cc57f04a103160008b06817f000438640b78afe1e52055c57f13f902a62bf885e814f000418440a38002128a04fc001104902762bf89fa813715fc25340998afe0ed204bc0010fbd02560008e228127000417d4091800239ca047c0011069022600080a6810f00040e0408580020562041c0010e4501fe000871e804315fc010407380021fca038c0010fb9018e00087ea804715fc011405980021fb2027c001100d012e0008818808f00043f1404180021fc201ec001105500d60008828804f0004411401f8002200a00ec0011001003e0008820801b0004419400980021fd2003c19f15a10006007800d037e002400e8001000e0d14023841900b20b62000c035001e06fc83880011d76027c74e873e800f001c100800d0a66151400e81b9006a06fc00f802705aa0b642d783850755009e007800d20e200d4174814f00e5007e00e8009001e1c0c838809f1d3a007c02c80aa803f003c10781b9006a21640df88d1003e228c44e889f114228f443f88890a12124c1db401f806a003c3e5820f10b206fc46882170b5a19143558027003e2382013c035001e21643b483c8803f085c32381bf11a216b4000888d10fa23644958ec50a1212d200ec009000e076c6e88035001e216400681bf11a2077400080a908da0104452801d004e0c0c17c80711142238443e889311b61f2c2d690811d8a14dc19b400f801e002600381bf001a31242a48119053609d40ee843f0406078c00381db03a2037c004801f14762d745a48b4b00622caa00fcb4f17322ccc5bc84d71569002600381db03a2037c3c180a90012007c55a85ff0c0e18842ef8f7319b62f9c7fc8cfc803f02a46ef8c2f187a317c05f82210b35002600080a9075a3bb45728a3b0c96002461586ed1871003e006801f007a1064023800703b6374410081d103ba0ba40078275015206e4369804b009e03ec031808716a9018e054806303261cf40368ca680c732446368c351846310c205822108ee01b42148178809f001c0ed81d1000202a42f7840b009e11dc031806d1ca21cf42ec8bc717860d645e64063965a064c595404f97b6064c5e2404b800e003400f803d0832011c10081b90da6076c66880fb07d22f5a023c00720e206fc10181d1089d00f601e800f0542093401a8859000e003421f9071037e011c10189690e2a13f443a80e310da2bcc18b8687129d011e0dc800d001e0a84217801f08c2001c0068545006a06fc1a182d505b20eac15e83f6807b003c1d082a0801b001c0ee8035001a00f44f1800d010a001c0e88047006a06fc2a3808f083a013c00f811f05aa0b6426e83ab101e0e1413e831a807b00041a88291054e0102006d071000e07440238cbd0a42076c6e880a90372003401e8ee1009633544b38c3710c601b47b9873d0bba1bac46b86cf1e69012e0df804b007a011c838803500021da437e8f64809741c400381d1008e32f40dc800d007a3b8401a80a9131220fc02c87cb0c5100f600681b9008200f46c089611312020a01ec2910001003601a8001037e003402088b9001a003e0318040801b00d40df80070a8e0d440dc907103a2011c65e81db1ba200041b38297009601fc66a817f02d6062455085050316159c006803d002e15941f583750cae39ac044800f012604441df8096811302441a9872107b60f8c1f285d90bbe16e430380c1017e3854620407f806a1f2c0498059107d012e0238367000e06e401a808900960fac11d8fe500fd0226023800720e2074465e8035037e151c1a881b90ace08e41d586c713c5012e003907103a2011c65e81b9009610d41ba829706a2076c6e880a9068613bc0398967186e3dcc03684770bc21cf404886cd0dd6092c37086c680e700d44f1404b806a001c023857f052e14d40df8547074610f4023800720e2074465e8035037e0d440dc8859000205cc0c4818b001a0fac32b8097016e252457982170c8a18f43558e41030212dc1e489cd073e21a2023c035009602241398035000e012c0478089040607c40b98165037e16dc0ed8dd110b207440008351052e09a41b681b9008e0e5c01b83b107560d5c82e84ef06ea0e041938021095e00f4238809100b205fc04a8099042e18f4720827109722d645a08b9d17462dd45be815d05ba01cc05f82b28133417400081bf1291025600081bf1ce22522048c0a906a61c842ec85e11bea1b3415880911afa31e43158da281230004054873d1ea631da023c035037e001c2db804b040607c40478089052e09a41b681b9008e02441a1409381522eea048c1bf060a0b5c15d8389095d011e00382030096023c01a808904ea06e41b68335052e09a41a88173037e16dc11c880d002e10cc10f848f05b602dc4f1800703b6374401a8859000202a45658047042e39c431e830d1c8219e47da81aa808f00d4436895312a2215c02389208113001c10183730111023e1d0804e811302241d08d88811301044c587e68097001c10181d120e200d400081bf0e2a07fc2c980890082012c4c58371004e234445286d90ec20de407f82cf0b3e3712044c00703a200d40448155054902260038715040600d40448297022a238c39f4089800e074401a8155054d021615386d90081020e0208035000206fc45c407f823e1cfa03ec0fb16a9016601a8001040a233a027cd6d054601060df804e806b) (ReplayFast.packedGroup 6 0x8e465b8d5f171a0a4c6b0402f8686046c11e801321820e440728131026601540ec829704d9008608d8343047a004c8608021005e41840a48239002600ac2588d5f171a35846b18cef080a28ca017c021005e021408d8343047a004c312801904061a3c08090750bce06c4089402f82360d0c11e8019008a02140804021802600841dd81d10686046c0098021077618942d889cf06a2021411d809d05ae256c860802b003209f4199810900723354031840301b50086010836d0236374401080130056006413a84b1054a09347418875006d008601780f50236004c3128065054a0284017811b00ca004c152811b04ca03d473a8e0b06860b5c11d823d0026430400c808500421a4c306807500a608a43484065805e0d0c08d823b047a004c3128297010a01dc03281550fd2409c03588ba80cb046c1a1823d005e0a5c04280771e220b5c00990c1003201d403282cd0c320fcc068809880ef3c4407a834305ae004c860862503fa136477c806587161234091402f8236004c01580190406005c1a8803916d602c404f40178026046c152864d0df62a72009c11b068600bc0098065002e263c1d38463040606ec56a839703b6374404a80970236118c21f802b012201dc05580b1001e35bc00f40ab89622ee42c88b5480ef046c231802b00ee031204ac11b08c600ac079802700ef2bfc36d80b101b100be08d83430026019400b898f074e118c10181bb15aa09d425880ae802f046c22c801308c60d0c0328203003202140dd802f002e025423781010fa237440a3847101560aec0ef83ab047221d403b40ab8236116422f834305ae01ac1d54017802600bc042813f03b6004c08d845908be118c01781bb0986131410183431ba213bc0658015002e042c04d86f10155032e08d846300ca080c2588ead15f21f441d58ad50472051c43a8471019500be08d8463040610fc015801901ea21d4069401380260d0c08d82d508be006401740138236118c14e80130c9a137c02f80c481ef0c8c13640f389621dfc6d08d050ce631d2031ccd510c63744258896719aa30dc339874b05a500260318ed100c20022031c06100c503be3758199091103b666a886301b712c44b38a33186d03664e286450bea03ec08b40778962032a03ac07500ee028a04cc1bb010a1652026c4b1170a2e3c3998b4c805f11940dd804d08621b4c3dc835d005e07d404c81e081a7048408f80bf013e431428189e1205a276a067c5b51d920e9c1dc403f8b620804550402181a6139481e8021007e1efc067402d81ee00b42e640cd81f62caa05ec02b010d02de2c981ce80d7026c05e402d805a01aa056c19d01d902260dd8088815306140434073814a024a02dc02b0032004c65c80398f96036c39488ce80271164009829d009a1c4414d845f08b2136428e80d8802700e44da845f002628740dd832314820782009c9b503762c3402681a308be006401589b3020a0d241a380f301de016c01080a9057e004a02dc23d020500e622f89b503762c3402680390346016c08280b7068e02a415f8f5880b706ec586805b0099006e4c4868d0162036a00cc0ad00320a943ea90fb13ee006c01582751ba209342588875046a00de4c488d30d1a02c403184e900e5006601b87d508be02b42508019019a263c1ec812b025a0d8408887250fa104460a381430ae50336066870f0aa9033605687d5006e080c85f801b0962068c384817b12be3744096813907960f640a3814308e20b0443a83a91eb6032e64587791b8d00de0568037131e117c3ea84a1019621d445b82c307f6051c0ab8576819702b43264037815a1f5406581a30e12257c096803707b21eec13640cb894200643ea845f0e4a0132056c0ad00ca0b82056d0fb06a2278c02f809e814308d40fe401b8196076c00d85b50b0e1f5425080ad098a0284152823519720442050c2970142033412341118faa116a056c4a1003202b2065c1db0942006401c80ad809a06ec4cb401b8942131c04c801b0072076c056401b83b61f5425084c70032117c3928099015a068c3848111025a04e4065801b07b207dc43a81948287117c3ea814702860adc0d182d481b3026c1ae40658aaa06ec0e884c301b20a7422f84590a9205642da836307f6019419581470576054a0acc155010a165428c86ff02e103662a48203053a0a6c1348f1104ea1524258854d05aa0b641d380af855202cc46988d50082226c3a988cb0eae02ba059c05f004f011c01e801f066e009a04cc1db01323a3c02684590cea08ca04cc09903a6152405984c50cea06ec3bd409982b211742a185311d1e013406c82d508f602640ad8415037609120adcab3041207cc81d40d982b605640ea845d0a623a3c0268431041203620adce8f06d50566747804d06de075470b86751e1d00ce0198006817715fc05d4001800207ba032c57f00c9055e2bf83f882a715fc21641518afe152a00dc57f0035053e2bf834a819f15fc067414b8afe072a0a4c57f0f19051e2bf8790828715fc3b941418afe1d1a092c0010735014e2bf8052824715fc38b412180021a0a08fc00105fd046e000851a822b000427041138afe056a088c57f196904162bf83c0820700044ce410180020c9207fc57f077903b62bf81f881d315fc51140e58afe1eca06fc001139502862bf80a081bb00043e740db8002))) (q (q (ReplayFast.packedGroup 6 0x4e40434033800a1982016c0050702047475083a700dd009627a83ef000f018c21f8051003e001c02c8e87114e3c140094007808a001400c864d00c6007c752863d029a16b410580511986017c02e8cd10026080406e898501ce120c5028c45010601fc7828115009e01a40164005804a0b440028b9305a200940028c5d008a0b4427a802503c21df400285ef018637440b486070bbe001c68c8e511b55001e0b486070bbe17fc0038cab1ca23332003c0c1044a010c1568cf4800b13d46e88045004a0b440f0877d006a104c70a86050d9e17fc33d81c3087e00f40028667025e33ac2098e150c0e177c2ff8df3006619cc7278f451e8e30c42b5856f0422124c15c8f23021a043c04586390c6e18cc093861d0daa165c07086d71e5a13f40fe81e7121d001601e8ea109ea3744022802505a207843be8035082638542ff8df5007e2cb45978b3b000e11dc266857102be2cfc59a82cf0b02001459b403f8826385430286cf0bfe19ec0978b88807b13d46e88045004a0b440f0877d006a104c70a86050d9e17fc33d803d168604bc5d9403d804a0b4427a8045216207843be8035082600f45f6895d181900f601282d109ea01148588dd103c21df401a84131c2a181436785ff0cf604bc68b895d1b5100d60128b4d09ea374401280450cce314c11280c1185a307c021878701623142008c03d00220a8c126801f06c600d401f84e9001d00fe1b182a3049a007c02f84e9119500d61b4803506d2017c469401186d20d8c0d28351045e0a5c782801103ba076c6e88055007e028404b801f00c60c5c0388503001d01c60508097003e0c5c18085031385015604b801f00aa190c36a86450cd6082c00588d300b62354460830f09222c6c220807109fe01045678617135e30ca008c35106c60da401e82971e0a08bc0d28011012e007c04a80a180b623041808040812b2dac058800f007e140c18b80628023007c008800b00b6230424880b900e100f614d8f05053a10fc1b48363003e014c031814d1d3200f432086450dde18ec1a182d505b20e9c154809513ce0cdc87089d8813f393c67d409d8922379200fc89b00be007a04cc1dd16450256421805f008d024e03c8ce080e7082c638857500e6086a046c5230a71015e04684910b5a082c322863d0c8619ac36a82e5097e015c211848309023bbc22a85590d7614e42dd850704b1022672e84650455021e0db801280f301dc7f6403d807a018c4ac8e87139901de0d28012802b0054031407585221932038c05b1cce3ac403840739c1e04f431e4003800602a2035c00300e50006001800080cf000c07e40658006151a031c00301c5016e00188d080ab000c3d0405380060cfa028c00302890136001887a808b000c38e403f8006037a01cc0030b6d00de001872c805f000c053402b80060eca012c0030231008e00180928043000c73b401b8006119a00cc00308d9005e0018468801b000c00640158eda00f2009c003010d001616d8f6c80070d0c08d8013218200ac13a84b1002e0f145ee8003152a005400c8005004a02c409583111d92033c33c8671059e17843628a59216a3dcc7a98cf08033004c02640058686046c00980170b6a131c24f849d00062f7454a823b00460f14860802b04ea12c401280b1062240ec33c8aa10bae17840408005197243a200ac0030026046c00b8bdd152a18942a9802b052e2584326801509be03140588136802b005c08d83d9025a04ac09483430006004c5ee8a95131e0b3c2da84c7093a01e40a740038686046c00980170b6a131c24e801900060a9c3ce82a3002a031a001c11b002e006c10181e30b6a0d0c00984c7093a127c1e290c1005609d4258823d0476008c26481cd03ba145c8308dd1005e02c4188866f0cf218842f0860900063dcc01081c7185500be00984b10f8600bc5ae8b2b16922d6c09d8b4a805f12c401085ff0c061884709802f006e386c5e08ff916fd00de5b68ff916ed00be2588b430ce62cba010c01301d5006e0a8811a802f006c04283430236005c16c82d507560e1c00982a300a20a9c15e801906da0d04044813e80370d0c08d801705b20b54009801909a20eac042838704de0a8a00bc343023608ec017802107560b3c00b82ed02622874009862500360d44590401b8686046c11d802f00420eac167801705da04c47e880130c4a07740fd8195052e02ea00bc3430236004c0108017006e076c01783ab059e08ec11e82031ba200e41c1801b02e6028c0d88235126600841cb811b0056006405f809f03d639c47f08499138d006e01782030236004c0158275096205543498875003500e61a18013218218941ca80e909ce04c40ff818700d500de1a1811b0026008400b83ab059e08f486080c903c1005e1a1811b047a07540e8802f00420eac167823b0cce1d0c0dd801706a20db401b805b01fe01ac81d818a802f03dc00b4037883e0fd41f9811b068608f40098625005609d4258829706da052c026853d066a02d410a80b100ce02042ec85df0b76181c79f8241189900be009811b005e0eec31289cf06a20114860802b003200fc0768038805f0d0c08d823b006d00861a1811b04760084017803789ee0272017c1bb00420d0c08d823b14c23f4450e84fb03ba03c40c5802f0042046c1a18a61037608ec7e884fb03ba03c40c580130056) (ReplayFast.packedGroup 5 0x37440ee80d71c2a17fc6f980190df63c1413a8a3b001700bc0054015823609d451d81db03ba004c6e884ef034a005443b8e150bfe37cc0008203000e064c00d8183006e00ac01082d505b20aa41d380b2804306c401c80a308e62be42b4401d8cbe006e6508cbf1fda2d8a00ac11b03b6374400981dd04ea28ec00280d71c2a181c2ef801b036206cc000820303c60074005801502fe06640588f731a3900566e88e150bfe18846f98005002a008403c819919c2347c7fc8bea8043374400a872b0ce612e40108bbf1ff22d02010c0150972024c5be401d852e004403280850269006e0ed8dd103ba001406b8e150bfe37cc00981a50002006661b8cd51fda259a00ac01503a2001400bc013034a00045b581991aca393c67840078332001a00ac1d503ae074400a40098bfe37cc004401590ee2ad42ff86071be6194c5438009970634ec03c8ce4800f35e404f8b968003210c00f8009002a010445a88d500b6053474c80130b66000413a836921aa041c1cb8019002e14840a6805b000e1c6403940078c861b5402d875d0eb6001c461401980b60c0400b88c08003002445a88d50026007c0008ef5002f37fc15483371199005602083431086234c00f805b1d4a191431d86410dde0184004814d0b5a2354454801511823bd44c388cd119614ec19b837709d2438403d86e2802b190c36a805b0b5a0c04248809d0bd600541d388cc802b18fc368863d041615740468a028013233c020801f00b61f2c75a400780ae0272002c41900120084015801b0a02001c002829d0532004c78281b7015a04b409c81951cea21d41ea83ef045e012400b80f88013001c002829d053210642328089009a004c00490a30cc216cc793812d028206dc23f80b7059e3d640f0400980263c14004802f0b390026782822f005e0122003c005003e08bc003800b00b616b414c80bd1e0a10fc75286430daa1c642604007800e004c20c8009004214040db40098012001414c829d0402004c782802f0cc2005400bc097003e168c10e86450b8e0d0c1d380170032009c025801d05be035200cc0630602017c460401780c621a418080468013001414c829d00263c146c4820315f604ac851802e800f001414e8299002606c409c812d1e0a10640e8802f2146006c78f8202800b119400284f5000e002403a859c801300642a28005083208bc00b805100ce0d7c2008009070a0e04177811d1d420e9c011806f0016278a004c019083200141008067002e001c022822f0066004c03581b70272002c51c88ab0011001e00c80050832001c0128545002e0144033835f080200b420c8017000a0114019806f1472)) (q (ReplayFast.packedGroup 4 0x2600d801900120044018800c800f000c0028275002e03ec00e8731000d003e00182030002007c21f89c500a6190430786ef002605cc0ef809100be43840074007800e2f1200ec0071795006e0038bd08033001c6314015800e316a009c007033500460038c42801b001c61a4009800e3242001c0030011002e0038013034a316c6168b4d18963fb430882308013001c62c8c5b185a2d343138c51080628ca001c0010236001c00a809903ba074400981a500061484100800919aa259c61b88d701de3fb426786130d9e13c2004c0130df600241514003802a004c008806503b607441a88155000e080c00f89c50c82183c00981730362002c05184730006066c0068af9013608fc01d400d80be0494738808f0892003200bc0070199005600081db002606946e88015002e00640368fed0c2a177c02f80808033001c61a80fb1789005e0038c8f01f62f5a00ac00700fa2caa005d0a70025001e0038342801308bc1b480a50015001e00a8029000e046c13a800114760a1c23288770012385200ac005002e001e00a8013034a0004100811b04ea28ec0ee801910ee335c2ff8df3000e064c2a4801c8033076c6e881dd002a004c0d280010402046c00280d71c2a17fc6f980190df6006c00882a48037046c00a8013040200040d2800503b6) (ReplayFast.packedGroup 1 0x46c0018001000a09d400a84650cc6002a000c1db001e000c0ee80050a92000421f827503a201dc004805f000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23594 : (runProg 6 (evenMask 217) (s23594,get4 s23594 0) p23594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h76 h84 h86 h88 h90 h94 h104 h106
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4842 u42 42) u93 93) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1424 90),Z5863,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2541,(R Z7143 u118 118),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5214 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u4 Z1827 4),(R Z6231 u82 82),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2755,(R (R Z7275 u82 82) u104 104),Z2755,Z2755⟩,Z3703⟩,⟨⟨(R u15 Z621 15),(R (R Z5490 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2040,(R (R Z6645 u104 104) u118 118),Z2040,Z2040⟩,⟨(R u63 Z3023 63),(R (R Z7454 u85 85) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3876⟩,⟨⟨Z941,(R (R Z5771 u42 42) u106 106),Z941,Z941⟩,⟨Z2327,(R Z6970 u70 70),Z2327,Z2327⟩,⟨(R u63 Z3242 63),(R Z7777 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4498 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4883 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6062 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3553⟩,⟨⟨(R u79 Z341 79),(R (R Z5264 u84 84) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6336 u85 85),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7297 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3747⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5656 u42 42) u93 93) u96 96) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2108 u42 42),Z6699,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,(R (R Z7571 u28 28) u104 104),Z3071,Z3071⟩,Z4010⟩,⟨⟨(R Z1046 u22 22),(R Z5793 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7009 u70 70) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R Z7810 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4578⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5065 u78 78) u84 84),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1757,Z6106,Z1757,Z1757⟩,⟨Z2652,(R Z7221 u82 82),Z2652,Z2652⟩,Z3616⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1911,Z6535,Z1911,Z1911⟩,⟨(R Z2884 u24 24),(R Z7363 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3799⟩,⟨⟨Z758,(R (R Z5719 u38 38) u96 96),Z758,Z758⟩,⟨Z2224,(R Z6898 u70 70),Z2224,Z2224⟩,⟨Z3113,(R Z7657 u28 28),Z3113,Z3113⟩,(R Z4174 u78 78)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5815 u38 38) u126 126),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7036 u70 70) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z7840 u118 118),Z3321,Z3321⟩,(R (R Z4661 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R Z5154 u78 78),(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨Z1798,(R Z6203 u82 82),Z1798,Z1798⟩,⟨Z2687,(R (R Z7250 u82 82) u104 104),Z2687,Z2687⟩,Z3651⟩,⟨⟨Z512,(R (R Z5309 u84 84) u126 126),Z512,Z512⟩,⟨Z1998,Z6591,Z1998,Z1998⟩,⟨(R u113 Z2955 113),(R Z7420 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5747 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2263 u42 42),(R (R Z6920 u28 28) u70 70),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3139 63),(R (R Z7683 u28 28) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4242 u84 84)⟩,⟨⟨(R u90 (R Z1338 u82 82) 90),(R (R (R Z5842 u42 42) u106 106) u126 126),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2515 49),(R Z7066 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380,(R Z4758 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4861 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1471 u30 30),(R Z5872 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2545 49),(R Z7154 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨Z300,(R (R Z5236 u84 84) u96 96),Z300,Z300⟩,⟨(R u4 Z1831 4),Z6270,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7281 u82 82) u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3719⟩,⟨⟨(R u79 Z659 79),Z5503,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2050,(R Z6651 u104 104),Z2050,Z2050⟩,⟨(R u63 Z3037 63),(R Z7467 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3881⟩,⟨⟨(R Z964 u84 84),Z5775,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2338,(R (R Z6976 u28 28) u70 70),Z2338,Z2338⟩,⟨(R u127 Z3250 127),Z7784,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4887 u42 42) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6070 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z7187 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨Z353,(R (R (R Z5270 u42 42) u84 84) u106 106),Z353,Z353⟩,⟨Z1871,Z6436,Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z7304 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5690 u42 42) u93 93) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2125,(R Z6711 u118 118),Z2125,Z2125⟩,⟨(R Z3093 u28 28),(R (R Z7616 u104 104) u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4038⟩,⟨⟨Z1148,(R (R (R Z5799 u38 38) u42 42) u106 106),Z1148,Z1148⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z7018 u70 70) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3271 63),(R (R Z7821 u104 104) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4606 u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5071 u78 78) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1762 u106 106),Z6156,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R Z7226 u82 82),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u65 Z437 65),(R (R Z5291 u84 84) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1920,Z6547,Z1920,Z1920⟩,⟨Z2912,(R Z7380 u104 104),Z2912,Z2912⟩,Z3814⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2237,(R (R (R Z6902 u70 70) u82 82) u85 85),Z2237,Z2237⟩,⟨Z3117,(R Z7664 u28 28),Z3117,Z3117⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R Z1260 u26 26),(R (R Z5820 u42 42) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2477,(R (R Z7041 u28 28) u82 82),Z2477,Z2477⟩,⟨Z3325,(R Z7846 u118 118),Z3325,Z3325⟩,(R (R (R Z4670 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5165 u42 42) u78 78) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1809,(R Z6210 u82 82),Z1809,Z1809⟩,⟨(R Z2696 u84 84),(R Z7256 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3670⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5444 u93 93),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z2015,(R Z6603 u104 104),Z2015,Z2015⟩,⟨Z2965,(R (R (R Z7427 u28 28) u85 85) u104 104),Z2965,Z2965⟩,Z3855⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5756 u38 38),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2285,(R Z6929 u70 70),Z2285,Z2285⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7734 u104 104),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R Z4422 u93 93)⟩,⟨⟨(R Z1362 u28 28),(R (R (R Z5846 u42 42) u106 106) u126 126),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2524 49),(R (R Z7075 u85 85) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418,(R (R Z4767 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4868 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5931,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z7160,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5249 u38 38) u84 84) u93 93),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u4 Z1836 4),Z6291,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u63 Z2814 63),(R Z7286 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3727⟩,⟨⟨Z689,(R Z5608 u38 38),Z689,Z689⟩,⟨(R Z2056 u38 38),Z6671,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z3050 127),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3923⟩,⟨⟨Z969,Z5781,Z969,Z969⟩,⟨Z2344,(R (R (R Z6980 u28 28) u70 70) u118 118),Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R Z7794 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4897 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6086 u70 70),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2624 113),(R (R Z7194 u82 82) u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩,⟨⟨(R u4 Z366 4),(R (R Z5276 u84 84) u126 126),(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R Z1896 u38 38),(R (R Z6466 u28 28) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R Z7333 u28 28),Z2859,Z2859⟩,Z3765⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2134 u106 106),(R (R Z6889 u28 28) u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3105,(R Z7643 u28 28),Z3105,Z3105⟩,(R (R Z4123 u78 78) u84 84)⟩,⟨⟨(R u88 Z1161 88),(R Z5803 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7024 u70 70),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u127 Z3295 127),(R Z7826 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4626⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5120 u42 42) u78 78) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1783,(R Z6170 u82 82),Z1783,Z1783⟩,⟨Z2669,(R (R (R Z7231 u28 28) u82 82) u104 104),Z2669,Z2669⟩,Z3637⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6562 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2929 49),(R Z7390 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3823⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2242,(R (R (R Z6910 u70 70) u82 82) u104 104),Z2242,Z2242⟩,⟨Z3121,(R (R Z7669 u28 28) u104 104),Z3121,Z3121⟩,(R Z4222 u84 84)⟩,⟨⟨(R u94 (R u90 Z1315 90) 94),Z5824,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2493,(R Z7048 u82 82),Z2493,Z2493⟩,Z3352,(R Z4690 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5175 u42 42) u78 78) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1815,(R Z6219 u82 82),Z1815,Z1815⟩,⟨Z2700,(R (R Z7263 u82 82) u118 118),Z2700,Z2700⟩,Z3690⟩,⟨⟨(R u79 Z555 79),Z5465,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2025 u104 104),(R Z6623 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7431 u28 28) u85 85),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3861⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5760 u38 38) u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2293 u76 76),(R (R (R Z6939 u70 70) u85 85) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3194,(R Z7751 u104 104),Z3194,Z3194⟩,Z4446⟩,⟨⟨Z1376,(R (R Z5850 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R Z7100 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452,(R (R (R Z4777 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4876 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z6034 u70 70) u82 82),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2570 113),(R Z7172 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3536⟩,⟨⟨(R u79 Z328 79),(R (R Z5260 u84 84) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1847,(R (R Z6322 u85 85) u104 104),Z1847,Z1847⟩,⟨(R u63 Z2826 63),(R Z7291 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨(R Z697 u30 30),(R (R Z5632 u42 42) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2102,Z6687,Z2102,Z2102⟩,⟨(R u127 Z3061 127),(R Z7478 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3979 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z5785 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2351,(R Z7000 u70 70),Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4550 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5058 u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6095 u70 70) u118 118),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),(R (R Z7201 u82 82) u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨Z406,(R (R Z5281 u38 38) u84 84),Z406,Z406⟩,⟨Z1901,(R Z6476 u28 28),Z1901,Z1901⟩,⟨Z2871,(R Z7340 u28 28),Z2871,Z2871⟩,Z3774⟩,⟨⟨(R u79 Z751 79),(R Z5714 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2212,(R (R Z6894 u70 70) u104 104),Z2212,Z2212⟩,⟨Z3109,(R Z7649 u28 28),Z3109,Z3109⟩,(R Z4151 u78 78)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5807 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7029 u70 70) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R Z7830 u104 104) u118 118),Z3317,Z3317⟩,(R (R Z4650 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z5144 u78 78) u96 96),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1789,(R Z6194 u82 82),Z1789,Z1789⟩,⟨Z2679,(R (R Z7235 u28 28) u82 82),Z2679,Z2679⟩,Z3644⟩,⟨⟨(R u12 Z460 12),(R Z5299 u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6570,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z7397 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3831⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2259,(R (R Z6914 u70 70) u82 82),Z2259,Z2259⟩,⟨(R u63 Z3125 63),(R (R Z7676 u28 28) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4230 u84 84)⟩,⟨⟨(R u90 Z1324 90),(R (R Z5838 u42 42) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2505 u104 104),(R Z7052 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3372,(R Z4726 u126 126)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5187 u78 78),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u4 Z1822 4),(R (R Z6225 u82 82) u118 118),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2719 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3696⟩,⟨⟨(R u12 (R u4 Z576 4) 12),(R (R (R Z5474 u38 38) u42 42) u106 106),(R u12 (R u4 Z576 4) 12),(R u12 (R u4 Z576 4) 12)⟩,⟨Z2036,(R Z6639 u104 104),Z2036,Z2036⟩,⟨(R u90 Z3006 90),(R (R Z7446 u85 85) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3868⟩,⟨⟨Z925,(R Z5767 u126 126),Z925,Z925⟩,⟨Z2301,(R Z6961 u70 70),Z2301,Z2301⟩,⟨(R u63 Z3235 63),(R Z7766 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4466 u126 126)⟩,⟨⟨Z1389,Z5854,Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R (R Z7116 u28 28) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3463,(R (R Z4783 u84 84) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4852 u42 42) u96 96) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5864,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2542 49),(R Z7145 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z5215 u42 42) u84 84) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u4 Z1828 4),(R Z6234 u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2764,(R (R (R Z7276 u82 82) u104 104) u118 118),Z2764,Z2764⟩,Z3704⟩,⟨⟨(R u15 Z622 15),(R (R Z5491 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2047,(R (R Z6646 u104 104) u118 118),Z2047,Z2047⟩,⟨(R u63 Z3024 63),(R (R Z7461 u85 85) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩,⟨⟨Z960,(R (R Z5772 u42 42) u106 106),Z960,Z960⟩,⟨Z2328,(R (R Z6972 u28 28) u70 70),Z2328,Z2328⟩,⟨(R u63 Z3247 63),(R Z7779 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4502 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z4884 u42 42) u106 106),Z35,Z35⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6063 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R Z7183 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3559⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5267 u84 84) u96 96) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6347 u85 85),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 Z2841 127),(R Z7299 u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩,⟨⟨(R u15 Z735 15),(R Z5664 u93 93),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2109,Z6700,Z2109,Z2109⟩,⟨Z3073,(R Z7590 u104 104),Z3073,Z3073⟩,Z4011⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z5796 u38 38) u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7013 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R Z7815 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4590 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z5066 u42 42) u78 78) u84 84) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1759 u106 106),Z6130,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2653,(R Z7222 u82 82),Z2653,Z2653⟩,Z3617⟩,⟨⟨(R u1 Z424 1),(R Z5287 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1912,(R Z6541 u104 104),Z1912,Z1912⟩,⟨(R u88 Z2892 88),Z7365,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3810⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5721 u38 38) u96 96),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2229,(R (R Z6899 u70 70) u118 118),Z2229,Z2229⟩,⟨Z3114,(R (R Z7658 u28 28) u118 118),Z3114,Z3114⟩,(R Z4178 u78 78)⟩,⟨⟨Z1235,(R (R Z5817 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7037 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,(R Z7842 u118 118),Z3322,Z3322⟩,(R (R Z4662 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z5155 u78 78),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1799,(R (R Z6205 u82 82) u104 104),Z1799,Z1799⟩,⟨Z2690,(R Z7252 u82 82),Z2690,Z2690⟩,Z3661⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5311 u84 84) u126 126),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z2001,(R Z6595 u118 118),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z7422 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5753 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2273,(R Z6922 u70 70),Z2273,Z2273⟩,⟨(R u63 Z3140 63),(R Z7684 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4250 u84 84) u126 126)⟩,⟨⟨Z1341,(R (R Z5843 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u49 Z2519 49),Z7067,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3395,(R (R (R Z4761 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5883,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z7155 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u4 Z1833 4),Z6280,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7283 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3721⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z5587 u93 93) u96 96),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z2051 u38 38),Z6660,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3042,(R (R Z7469 u85 85) u104 104),Z3042,Z3042⟩,Z3882⟩,⟨⟨(R Z965 u84 84),Z5777,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2339,(R (R Z6977 u28 28) u70 70),Z2339,Z2339⟩,⟨(R u127 Z3252 127),Z7788,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4518 u38 38) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4888 u42 42) u106 106) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6074 u70 70) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z7189 u82 82) u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3574⟩,⟨⟨(R u4 Z354 4),(R Z5271 u84 84),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1892 u38 38),Z6439,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),(R Z7306 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩,⟨⟨(R u79 Z743 79),(R Z5698 u93 93),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2130 u106 106),(R (R Z6884 u70 70) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3094 u28 28),(R Z7617 u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z4042⟩,⟨⟨(R Z1151 u24 24),(R (R (R Z5800 u38 38) u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R Z7019 u70 70) u104 104),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3272 63),(R Z7822 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4608 u38 38)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5092 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1763 u106 106),Z6159,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R (R Z7228 u28 28) u82 82),Z2666,Z2666⟩,Z3632⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1922,Z6551,Z1922,Z1922⟩,⟨(R u49 Z2914 49),(R (R Z7381 u104 104) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3816⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5728 u96 96),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2238,(R (R Z6904 u70 70) u82 82),Z2238,Z2238⟩,⟨Z3118,(R (R Z7665 u28 28) u118 118),Z3118,Z3118⟩,(R (R Z4211 u84 84) u96 96)⟩,⟨⟨(R u90 Z1264 90),(R (R Z5821 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2478,(R Z7043 u82 82),Z2478,Z2478⟩,⟨Z3326,(R Z7849 u118 118),Z3326,Z3326⟩,Z4678⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z5172 u42 42) u78 78) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1812,(R Z6214 u82 82),Z1812,Z1812⟩,⟨(R Z2697 u84 84),(R (R Z7258 u82 82) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3686⟩,⟨⟨(R u15 Z531 15),(R Z5454 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2016,Z6611,Z2016,Z2016⟩,⟨Z2966,(R (R Z7428 u28 28) u85 85),Z2966,Z2966⟩,Z3858⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5757 u38 38),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6931 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3182,Z7736,Z3182,Z3182⟩,(R Z4426 u96 96)⟩,⟨⟨(R Z1366 u28 28),(R (R Z5847 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2525 113),(R Z7079 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420,(R (R Z4773 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5943,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z7161 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3522⟩,⟨⟨(R u15 Z317 15),(R (R Z5254 u84 84) u93 93),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u4 Z1837 4),(R (R Z6302 u28 28) u85 85),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u63 Z2815 63),(R Z7287 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3729⟩,⟨⟨(R Z694 u30 30),(R (R Z5610 u42 42) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2083,Z6679,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z7473 u85 85) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3931 u96 96)⟩,⟨⟨(R u4 Z973 4),(R Z5782 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2345,(R (R Z6981 u28 28) u70 70),Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z7795,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4898,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6088 u70 70),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),(R (R (R Z7195 u82 82) u85 85) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨Z368,(R (R Z5277 u38 38) u84 84),Z368,Z368⟩,⟨Z1897,(R (R Z6467 u28 28) u104 104),Z1897,Z1897⟩,⟨Z2860,(R (R Z7336 u28 28) u104 104),Z2860,Z2860⟩,Z3767⟩,⟨⟨(R u79 Z748 79),(R Z5711 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2135,(R Z6891 u70 70),Z2135,Z2135⟩,⟨Z3106,(R (R Z7645 u28 28) u104 104),Z3106,Z3106⟩,(R Z4138 u78 78)⟩,⟨⟨(R u88 Z1162 88),(R Z5804 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2401,(R (R Z7025 u70 70) u118 118),Z2401,Z2401⟩,⟨(R u127 Z3296 127),(R Z7827 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z4630⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5128 u78 78) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1786,(R (R Z6174 u82 82) u85 85),Z1786,Z1786⟩,⟨Z2670,(R (R Z7232 u28 28) u82 82),Z2670,Z2670⟩,Z3639⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6563 u118 118),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2932 49),Z7392,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3826⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u12 Z2249 12),(R (R Z6911 u70 70) u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3122,(R (R Z7670 u28 28) u104 104),Z3122,Z3122⟩,(R (R (R Z4225 u42 42) u84 84) u106 106)⟩,⟨⟨(R u90 Z1317 90),Z5832,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2501 u104 104),(R Z7049 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3353,Z4710⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5176 u42 42) u78 78) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1817,(R Z6220 u82 82),Z1817,Z1817⟩,⟨(R u49 Z2701 49),(R (R Z7265 u82 82) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3691⟩,⟨⟨(R u79 Z556 79),(R (R Z5466 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2027 u104 104),Z6627,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z7432 u28 28) u85 85) u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3863⟩,⟨⟨Z917,(R (R Z5761 u42 42) u106 106),Z917,Z917⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6941 u70 70) u85 85),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3199 u30 30),(R (R Z7752 u104 104) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4454⟩,⟨⟨Z1381,(R (R (R Z5851 u42 42) u106 106) u126 126),Z1381,Z1381⟩,⟨(R u113 Z2530 113),(R (R Z7111 u28 28) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3454,(R Z4778 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z6035 u70 70) u82 82),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z7173 u82 82) u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3539⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1852,(R (R Z6323 u85 85) u104 104),Z1852,Z1852⟩,⟨Z2829,(R (R Z7292 u82 82) u118 118),Z2829,Z2829⟩,Z3739⟩,⟨⟨(R u15 Z726 15),(R (R Z5634 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2104 u42 42),Z6691,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),(R Z7479 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3982 u84 84)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5787 u126 126),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2352,(R (R Z7002 u70 70) u104 104),Z2352,Z2352⟩,⟨Z3264,(R Z7802 u104 104),Z3264,Z3264⟩,(R Z4554 u38 38)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z5062 u78 78) u84 84) u96 96),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1750,(R Z6098 u70 70),Z1750,Z1750⟩,⟨(R u113 Z2636 113),(R (R Z7215 u28 28) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R u1 Z408 1),(R (R Z5282 u38 38) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1905,(R Z6483 u28 28),Z1905,Z1905⟩,⟨Z2873,(R (R Z7341 u28 28) u118 118),Z2873,Z2873⟩,Z3793⟩,⟨⟨(R u79 Z752 79),(R Z5715 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2214,(R Z6895 u70 70),Z2214,Z2214⟩,⟨Z3110,(R (R Z7650 u28 28) u118 118),Z3110,Z3110⟩,(R Z4158 u78 78)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5809 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7031 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z7831 u104 104),Z3318,Z3318⟩,(R (R Z4654 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u4 Z149 4) 12),(R (R Z5148 u38 38) u78 78),(R u12 (R u4 Z149 4) 12),(R u12 (R u4 Z149 4) 12)⟩,⟨Z1791,(R Z6195 u82 82),Z1791,Z1791⟩,⟨Z2681,(R (R (R Z7236 u28 28) u82 82) u118 118),Z2681,Z2681⟩,Z3645⟩,⟨⟨(R u12 Z470 12),(R Z5303 u84 84),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1977,Z6579,Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z7413 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3832⟩,⟨⟨Z811,(R Z5738 u96 96),Z811,Z811⟩,⟨(R u12 Z2260 12),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3126 63),(R Z7679 u28 28),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4233 u84 84)⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5839 u42 42) u106 106),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2510 49),(R Z7053 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3375,(R Z4730 u126 126)⟩⟩,⟨⟨⟨Z249,(R Z5190 u78 78),Z249,Z249⟩,⟨Z1823,(R (R Z6226 u82 82) u118 118),Z1823,Z1823⟩,⟨(R u113 Z2738 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨(R u12 (R u4 Z580 4) 12),(R (R Z5481 u42 42) u106 106),(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨Z2037,(R Z6640 u104 104),Z2037,Z2037⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7450 u85 85),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z3873⟩,⟨⟨Z926,(R (R Z5768 u42 42) u106 106),Z926,Z926⟩,⟨Z2318,(R (R Z6964 u70 70) u104 104),Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R Z7768 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4470 u93 93) u96 96)⟩,⟨⟨Z1390,Z5855,Z1390,Z1390⟩,⟨(R u113 Z2537 113),(R Z7130 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4859 u38 38),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1464,(R Z5867 u126 126),Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z7152 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5217 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1829,Z6242,Z1829,Z1829⟩,⟨(R Z2775 u22 22),(R (R Z7277 u82 82) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3706⟩,⟨⟨(R u15 Z634 15),(R (R Z5492 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2048,(R (R Z6647 u104 104) u118 118),Z2048,Z2048⟩,⟨(R u63 Z3025 63),(R Z7463 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3879⟩,⟨⟨Z961,(R (R (R Z5773 u42 42) u106 106) u126 126),Z961,Z961⟩,⟨Z2329,(R (R Z6973 u28 28) u70 70),Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R (R Z7780 u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4506 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4885 u42 42) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6066 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z7184 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3560⟩,⟨⟨(R u79 Z346 79),(R (R Z5268 u38 38) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6410,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7300 u85 85) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩,⟨⟨(R u15 Z738 15),(R Z5668 u93 93),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2121,(R Z6703 u118 118),Z2121,Z2121⟩,⟨Z3082,(R Z7598 u104 104),Z3082,Z3082⟩,Z4018⟩,⟨⟨Z1129,(R (R (R Z5797 u38 38) u42 42) u106 106),Z1129,Z1129⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z7016 u70 70) u104 104),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3269 63),(R Z7819 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R (R Z4594 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5069 u78 78) u84 84),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1760 u106 106),(R Z6142 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2656,(R Z7224 u82 82),Z2656,Z2656⟩,Z3618⟩,⟨⟨(R u1 Z426 1),(R Z5288 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1913,(R Z6543 u104 104),Z1913,Z1913⟩,⟨(R u88 Z2903 88),(R Z7378 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3811⟩,⟨⟨(R u15 Z760 15),(R (R Z5722 u38 38) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2235,(R Z6900 u70 70),Z2235,Z2235⟩,⟨Z3115,(R Z7659 u28 28),Z3115,Z3115⟩,(R Z4182 u78 78)⟩,⟨⟨Z1247,(R (R Z5818 u42 42) u106 106),Z1247,Z1247⟩,⟨Z2454,(R (R Z7038 u82 82) u85 85),Z2454,Z2454⟩,⟨Z3323,Z7843,Z3323,Z3323⟩,(R (R Z4663 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z164 4),(R (R (R (R Z5158 u38 38) u42 42) u78 78) u106 106),(R u4 Z164 4),(R u4 Z164 4)⟩,⟨Z1800,(R (R Z6206 u82 82) u104 104),Z1800,Z1800⟩,⟨Z2694,(R Z7254 u82 82),Z2694,Z2694⟩,Z3663⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5312 u84 84) u126 126),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z2002,Z6599,Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R (R Z7424 u28 28) u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5754 u38 38) u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2274,(R (R Z6925 u70 70) u104 104),Z2274,Z2274⟩,⟨(R u127 Z3162 127),(R (R Z7685 u28 28) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4251 u84 84) u126 126)⟩,⟨⟨Z1356,(R (R Z5844 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u49 Z2520 49),(R (R Z7070 u28 28) u85 85),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3412,(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5887 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u15 Z309 15),(R Z5243 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u4 Z1834 4),(R Z6286 u118 118),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7284 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3722⟩,⟨⟨Z676,(R Z5588 u93 93),Z676,Z676⟩,⟨(R Z2052 u38 38),Z6663,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3045 127),(R (R Z7470 u85 85) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩,⟨⟨(R Z966 u84 84),Z5779,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2340,(R (R Z6978 u28 28) u70 70),Z2340,Z2340⟩,⟨(R u127 Z3253 127),(R Z7789 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4890,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6075 u70 70) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R (R (R Z7190 u28 28) u82 82) u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3575⟩,⟨⟨Z357,(R Z5273 u84 84),Z357,Z357⟩,⟨(R Z1893 u38 38),(R Z6454 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7325 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩,⟨⟨(R u79 Z744 79),(R (R Z5708 u38 38) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2131 u106 106),(R Z6885 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u28 28),Z7631,(R Z3096 u28 28),(R Z3096 u28 28)⟩,(R Z4046 u126 126)⟩,⟨⟨(R Z1153 u24 24),(R (R (R (R Z5801 u38 38) u42 42) u106 106) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2398 u78 78) u126 126),(R (R (R Z7020 u70 70) u104 104) u118 118),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u63 Z3273 63),(R Z7824 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4610 u38 38)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5095 u42 42) u78 78) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1765,(R Z6162 u118 118),Z1765,Z1765⟩,⟨Z2667,(R (R Z7229 u28 28) u82 82),Z2667,Z2667⟩,Z3633⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1923,Z6558,Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7382 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3817⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5729 u96 96),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2240,(R (R (R Z6905 u28 28) u70 70) u82 82),Z2240,Z2240⟩,⟨Z3119,(R (R Z7667 u28 28) u104 104),Z3119,Z3119⟩,(R Z4214 u84 84)⟩,⟨⟨(R u90 Z1265 90),(R (R (R Z5822 u42 42) u106 106) u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2479,(R Z7044 u82 82),Z2479,Z2479⟩,⟨Z3327,(R Z7852 u118 118),Z3327,Z3327⟩,Z4682⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5173 u42 42) u78 78) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1813,(R Z6215 u82 82),Z1813,Z1813⟩,⟨(R Z2698 u84 84),(R Z7260 u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3688⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5457 u42 42) u96 96) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2019,Z6619,Z2019,Z2019⟩,⟨(R Z2987 u26 26),(R (R Z7429 u28 28) u85 85),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3859⟩,⟨⟨(R Z887 u22 22),(R Z5758 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6933 u70 70) u85 85),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3183,Z7738,Z3183,Z3183⟩,Z4438⟩,⟨⟨Z1369,(R (R Z5848 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R (R Z7080 u85 85) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3434,(R Z4774 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4872 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5951,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z7170 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3524⟩,⟨⟨(R u15 Z318 15),(R (R Z5258 u84 84) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u4 Z1838 4),(R Z6310 u85 85),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u63 Z2820 63),(R (R Z7288 u82 82) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3732⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5618 u38 38) u42 42) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2095,(R Z6682 u118 118),Z2095,Z2095⟩,⟨(R u127 Z3056 127),(R Z7476 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z3947 u42 42) u106 106)⟩,⟨⟨Z974,Z5783,Z974,Z974⟩,⟨Z2347,(R (R Z6994 u70 70) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7797 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4899,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1735 u38 38),(R Z6091 u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z7197 u82 82) u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨(R Z377 u24 24),(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1899,(R Z6474 u28 28),Z1899,Z1899⟩,⟨Z2862,(R Z7338 u28 28),Z2862,Z2862⟩,Z3771⟩,⟨⟨(R u79 Z749 79),(R Z5712 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2189,(R Z6892 u70 70),Z2189,Z2189⟩,⟨Z3107,(R Z7647 u28 28),Z3107,Z3107⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z1174,(R Z5805 u38 38),Z1174,Z1174⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7027 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩,Z4638⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5138 u78 78) u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1787,(R Z6182 u82 82),Z1787,Z1787⟩,⟨Z2671,(R (R Z7233 u28 28) u82 82),Z2671,Z2671⟩,Z3641⟩,⟨⟨Z455,(R (R (R (R Z5297 u42 42) u84 84) u106 106) u126 126),Z455,Z455⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6566,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z7395 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3829⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5735 u42 42) u96 96) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u12 Z2251 12),(R (R Z6912 u70 70) u82 82),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3123,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3123,Z3123⟩,(R (R (R Z4226 u42 42) u84 84) u106 106)⟩,⟨⟨(R u94 (R u90 Z1320 90) 94),(R Z5834 u126 126),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2502 u104 104),(R Z7050 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3357,Z4714⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z5177 u42 42) u78 78) u106 106) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1818,(R Z6222 u82 82),Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R Z7267 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3692⟩,⟨⟨(R u79 Z557 79),Z5469,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2028 u104 104),(R Z6631 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7433 u28 28) u85 85),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3864⟩,⟨⟨Z922,Z5764,Z922,Z922⟩,⟨Z2295,(R (R Z6943 u70 70) u85 85),Z2295,Z2295⟩,⟨(R Z3200 u30 30),(R Z7753 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4458⟩,⟨⟨Z1382,(R (R (R Z5852 u42 42) u106 106) u126 126),Z1382,Z1382⟩,⟨(R u113 Z2531 113),(R Z7113 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456,(R Z4780 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6038 u70 70),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7175 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3540⟩,⟨⟨(R u79 Z334 79),(R (R Z5262 u84 84) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1858,(R Z6330 u85 85),Z1858,Z1858⟩,⟨(R u127 Z2834 127),(R Z7294 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3741⟩,⟨⟨(R u15 Z730 15),(R (R Z5635 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2105 u42 42),(R Z6695 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7486 u85 85) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4006 u96 96)⟩,⟨⟨Z1037,(R (R (R Z5789 u38 38) u42 42) u106 106),Z1037,Z1037⟩,⟨Z2358,(R Z7006 u70 70),Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z7808,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4558⟩⟩,⟨⟨⟨Z88,(R (R Z5063 u78 78) u84 84),Z88,Z88⟩,⟨Z1751,(R Z6099 u70 70),Z1751,Z1751⟩,⟨Z2645,(R Z7217 u82 82),Z2645,Z2645⟩,Z3614⟩,⟨⟨(R u1 Z411 1),(R (R Z5283 u38 38) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1906,(R (R Z6486 u28 28) u118 118),Z1906,Z1906⟩,⟨(R Z2881 u24 24),(R Z7342 u28 28),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3794⟩,⟨⟨(R u79 Z754 79),(R (R Z5716 u96 96) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2217,(R Z6896 u70 70),Z2217,Z2217⟩,⟨Z3111,(R (R Z7653 u28 28) u104 104),Z3111,Z3111⟩,(R (R (R Z4162 u42 42) u78 78) u106 106)⟩,⟨⟨(R u88 Z1218 88),(R Z5811 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7034 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R (R Z7832 u104 104) u118 118),Z3319,Z3319⟩,(R (R Z4658 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R (R (R Z5150 u42 42) u78 78) u106 106),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1796,(R Z6198 u82 82),Z1796,Z1796⟩,⟨Z2684,(R (R Z7237 u28 28) u82 82),Z2684,Z2684⟩,Z3647⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5307 u84 84),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1978,Z6583,Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z7415 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u12 Z2261 12),(R (R Z6916 u70 70) u82 82),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3127 63),(R (R Z7680 u28 28) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4235 u84 84)⟩,⟨⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5840 u42 42) u106 106),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2511 49),Z7055,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3376,(R (R Z4751 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5191 u78 78) u126 126),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1824,(R (R Z6227 u82 82) u118 118),Z1824,Z1824⟩,⟨(R u113 Z2743 113),(R (R Z7273 u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩,⟨⟨(R u12 (R u4 Z583 4) 12),(R (R Z5488 u42 42) u106 106),(R u12 (R u4 Z583 4) 12),(R u12 (R u4 Z583 4) 12)⟩,⟨Z2038,(R Z6642 u104 104),Z2038,Z2038⟩,⟨Z3018,(R Z7452 u85 85),Z3018,Z3018⟩,Z3874⟩,⟨⟨Z934,(R (R Z5769 u42 42) u106 106),Z934,Z934⟩,⟨Z2319,(R Z6968 u70 70),Z2319,Z2319⟩,⟨(R u63 Z3239 63),(R Z7774 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R (R Z4486 u42 42) u93 93) u106 106)⟩,⟨⟨Z1392,Z5857,Z1392,Z1392⟩,⟨(R u113 Z2538 113),(R Z7138 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467,(R (R Z4806 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1470 u30 30),(R Z5870 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2544 49),(R Z7153 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5218 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1830,(R Z6246 u28 28),Z1830,Z1830⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7280 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3716⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5493 u42 42) u106 106) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2049,(R Z6650 u104 104),Z2049,Z2049⟩,⟨(R u63 Z3030 63),(R Z7465 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3880⟩,⟨⟨Z963,Z5774,Z963,Z963⟩,⟨Z2330,(R (R (R Z6975 u28 28) u70 70) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z7781 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4510 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4886 u42 42) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6067 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3561⟩,⟨⟨Z349,(R Z5269 u84 84),Z349,Z349⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6422 u104 104),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u127 Z2847 127),(R Z7302 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩,⟨⟨(R u15 Z741 15),(R (R Z5671 u93 93) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2122,Z6707,Z2122,Z2122⟩,⟨Z3085,(R Z7613 u104 104),Z3085,Z3085⟩,(R (R Z4022 u42 42) u106 106)⟩,⟨⟨Z1142,(R (R (R Z5798 u38 38) u42 42) u106 106),Z1142,Z1142⟩,⟨Z2376,(R (R Z7017 u70 70) u104 104),Z2376,Z2376⟩,⟨(R u63 Z3270 63),(R Z7820 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R (R Z4596 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5070 u78 78) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1761,Z6150,Z1761,Z1761⟩,⟨Z2664,(R (R Z7225 u82 82) u118 118),Z2664,Z2664⟩,Z3619⟩,⟨⟨(R u65 Z434 65),(R Z5289 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1918,Z6546,Z1918,Z1918⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7379 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3813⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5724 u38 38) u96 96) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2236,(R (R Z6901 u70 70) u82 82),Z2236,Z2236⟩,⟨Z3116,(R (R Z7660 u28 28) u104 104),Z3116,Z3116⟩,(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R Z1259 u26 26),(R (R Z5819 u42 42) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2475,(R Z7040 u82 82),Z2475,Z2475⟩,⟨Z3324,(R Z7844 u118 118),Z3324,Z3324⟩,(R (R Z4666 u42 42) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z5162 u38 38) u78 78),Z194,Z194⟩,⟨Z1808,(R (R Z6207 u82 82) u104 104),Z1808,Z1808⟩,⟨(R Z2695 u84 84),(R (R Z7255 u82 82) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3665⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5436 u42 42) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z2003,(R Z6602 u104 104),Z2003,Z2003⟩,⟨Z2961,(R (R Z7426 u28 28) u85 85),Z2961,Z2961⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5755 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2276,(R Z6927 u70 70),Z2276,Z2276⟩,⟨(R u127 Z3164 127),(R Z7686 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4342 u42 42) u106 106)⟩,⟨⟨Z1361,(R (R Z5845 u42 42) u106 106),Z1361,Z1361⟩,⟨(R u49 Z2521 49),(R Z7072 u85 85),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3417,(R Z4764 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4865,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5915,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z7157 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3510⟩,⟨⟨(R u15 Z314 15),(R (R Z5248 u84 84) u93 93),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1835,Z6290,Z1835,Z1835⟩,⟨Z2806,(R (R Z7285 u82 82) u118 118),Z2806,Z2806⟩,Z3726⟩,⟨⟨Z682,(R Z5598 u96 96),Z682,Z682⟩,⟨(R Z2054 u38 38),(R Z6667 u118 118),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3049 127),(R (R Z7471 u85 85) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩,⟨⟨(R Z967 u84 84),Z5780,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2343,(R (R Z6979 u28 28) u70 70),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z7792 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R (R Z4526 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4894,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1712,(R Z6082 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R (R Z7192 u82 82) u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3577⟩,⟨⟨(R u4 Z364 4),(R Z5274 u84 84),(R u4 Z364 4),(R u4 Z364 4)⟩,⟨(R Z1894 u38 38),(R Z6455 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z7330 u118 118),Z2855,Z2855⟩,Z3764⟩,⟨⟨(R u79 Z745 79),(R Z5709 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2133 u106 106),(R (R Z6886 u70 70) u85 85),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,(R Z7632 u118 118),Z3099,Z3099⟩,(R (R Z4122 u78 78) u84 84)⟩,⟨⟨(R Z1154 u24 24),(R Z5802 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z7021 u70 70) u104 104),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3274 63),(R (R Z7825 u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4622 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5117 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1782,Z6167,Z1782,Z1782⟩,⟨Z2668,(R (R Z7230 u28 28) u82 82),Z2668,Z2668⟩,Z3635⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1955,Z6559,Z1955,Z1955⟩,⟨(R u49 Z2921 49),Z7389,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3820⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2241,(R (R Z6907 u70 70) u82 82),Z2241,Z2241⟩,⟨Z3120,(R (R Z7668 u28 28) u104 104),Z3120,Z3120⟩,(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R Z1287 u93 93),Z5823,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2492,(R (R Z7046 u82 82) u104 104),Z2492,Z2492⟩,Z3351,Z4686⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5174 u42 42) u78 78) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1814,(R Z6218 u82 82),Z1814,Z1814⟩,⟨(R Z2699 u84 84),(R Z7262 u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3689⟩,⟨⟨(R u79 Z551 79),(R Z5464 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z2024 u104 104),(R Z6622 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7430 u28 28) u85 85),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3860⟩,⟨⟨(R Z888 u26 26),(R Z5759 u38 38),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6938 u70 70) u85 85),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3188,(R Z7749 u104 104),Z3188,Z3188⟩,(R (R Z4442 u42 42) u106 106)⟩,⟨⟨Z1375,(R (R (R Z5849 u42 42) u106 106) u126 126),Z1375,Z1375⟩,⟨(R u113 Z2527 113),(R Z7081 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3437,(R (R Z4775 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4873 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z6030 u70 70),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2569 113),Z7171,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3525⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1846,(R Z6311 u85 85),Z1846,Z1846⟩,⟨(R u63 Z2824 63),(R (R Z7290 u82 82) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3733⟩,⟨⟨(R Z696 u30 30),(R Z5621 u38 38),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2096,(R Z6683 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R (R Z7477 u85 85) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5784,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2348,(R Z6998 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R Z7800 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4900 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1736 u42 42),(R (R Z6094 u70 70) u118 118),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z7199 u82 82) u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3594⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R (R Z5279 u38 38) u84 84),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1900,(R Z6475 u28 28),Z1900,Z1900⟩,⟨Z2865,(R Z7339 u28 28),Z2865,Z2865⟩,Z3773⟩,⟨⟨(R u79 Z750 79),(R Z5713 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2191,(R Z6893 u70 70),Z2191,Z2191⟩,⟨Z3108,(R Z7648 u28 28),Z3108,Z3108⟩,(R Z4149 u78 78)⟩,⟨⟨(R Z1181 u85 85),(R (R Z5806 u38 38) u126 126),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7028 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7829 u104 104),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩,(R Z4646 u126 126)⟩⟩,⟨⟨⟨(R u12 (R u4 Z146 4) 12),(R (R (R (R Z5141 u42 42) u78 78) u96 96) u106 106),(R u12 (R u4 Z146 4) 12),(R u12 (R u4 Z146 4) 12)⟩,⟨Z1788,(R (R Z6186 u28 28) u82 82),Z1788,Z1788⟩,⟨Z2678,(R (R Z7234 u28 28) u82 82),Z2678,Z2678⟩,Z3642⟩,⟨⟨Z459,(R Z5298 u84 84),Z459,Z459⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6567,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z7396,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3830⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u12 Z2252 12),(R (R Z6913 u70 70) u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3124,(R (R Z7672 u28 28) u104 104),Z3124,Z3124⟩,(R (R (R Z4227 u42 42) u84 84) u106 106)⟩,⟨⟨(R u94 (R u90 Z1321 90) 94),(R Z5836 u126 126),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2504 u104 104),(R (R Z7051 u82 82) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3359,Z4722⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5184 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1819,(R Z6223 u82 82),Z1819,Z1819⟩,⟨(R u49 Z2707 49),(R Z7269 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3694⟩,⟨⟨(R u12 (R u4 Z567 4) 12),Z5471,(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨Z2035,(R Z6638 u104 104),Z2035,Z2035⟩,⟨(R u90 Z2995 90),(R Z7445 u85 85),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3866⟩,⟨⟨Z924,Z5765,Z924,Z924⟩,⟨Z2300,(R (R Z6945 u70 70) u85 85),Z2300,Z2300⟩,⟨(R Z3201 u30 30),Z7760,(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4462⟩,⟨⟨Z1388,Z5853,Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z7115 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460,(R Z4781 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6054 u28 28) u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R (R Z7176 u28 28) u82 82),Z2594,Z2594⟩,Z3542⟩,⟨⟨(R u79 Z335 79),(R (R Z5263 u84 84) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1865 u104 104),(R Z6334 u85 85),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z7295 u28 28) u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩,⟨⟨(R u15 Z731 15),(R (R Z5653 u93 93) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2107 u42 42),(R Z6696 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,(R Z7487 u85 85),Z3068,Z3068⟩,Z4009⟩,⟨⟨Z1038,(R Z5792 u38 38),Z1038,Z1038⟩,⟨Z2364,(R (R Z7007 u70 70) u118 118),Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z7809,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4574⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5064 u38 38) u78 78) u84 84),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1754,(R Z6102 u82 82),Z1754,Z1754⟩,⟨Z2647,(R (R Z7220 u82 82) u104 104),Z2647,Z2647⟩,Z3615⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5284 u38 38) u84 84) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1907,(R Z6491 u28 28),Z1907,Z1907⟩,⟨(R Z2883 u24 24),(R Z7360 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3795⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5718 u38 38) u42 42) u96 96) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2223,(R Z6897 u70 70),Z2223,Z2223⟩,⟨Z3112,(R Z7655 u28 28),Z3112,Z3112⟩,(R Z4166 u78 78)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5812 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7035 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7838 u118 118),Z3320,Z3320⟩,(R (R Z4660 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z5152 u78 78),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1797,(R Z6199 u82 82),Z1797,Z1797⟩,⟨Z2685,(R Z7248 u82 82),Z2685,Z2685⟩,Z3649⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5308 u84 84),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1981,Z6588,Z1981,Z1981⟩,⟨(R u113 Z2953 113),(R (R Z7416 u85 85) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3845⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5743 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u12 Z2262 12),(R Z6919 u70 70),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3128 63),(R Z7682 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4238 u84 84)⟩,⟨⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5841 u42 42) u106 106),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2514 49),(R Z7061 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378,(R (R Z4757 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5211 u84 84) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u4 Z1825 4),(R Z6230 u82 82),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7274 u82 82) u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3701⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R (R Z5489 u42 42) u106 106),(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨Z2039,(R Z6643 u104 104),Z2039,Z2039⟩,⟨(R u63 Z3019 63),(R Z7453 u85 85),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3875⟩,⟨⟨Z940,(R (R Z5770 u42 42) u106 106),Z940,Z940⟩,⟨Z2326,(R (R Z6969 u70 70) u118 118),Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R Z7776 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4490 u93 93)⟩,⟨⟨Z1393,Z5858,Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z7142,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488,Z4828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23594 ok23594)
