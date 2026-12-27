import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s31728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 981870486713958428) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 1135043453861691504) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 136347495825443) (lf 11476787339) (lf 11476787339)) (node (lf 7583637521) (lf 981877083783921704) (lf 7583637521) (lf 7583637521)) (node (lf 134705007206549) (lf 122606687125542) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131113) (lf 945837291111677972) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161207443) (lf 963849490866470928) (lf 14161207443) (lf 14161207443)) (node (lf 12416630952) (lf 1116988373153480750) (lf 12416630952) (lf 12416630952)) (node (lf 68725718605853) (lf 122610311200828) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 1044932977064640562) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 954863182198259736) (lf 88521223348365) (lf 88521223348365)) (node (lf 663621) (lf 7896161328929044070458) (lf 663621) (lf 663621)) (node (lf 7852630117) (lf 7305577260705321746440) (lf 7852630117) (lf 7852630117)) (node (lf 3227955) (lf 990907372917112892) (lf 3227955) (lf 3227955)))) (node (node (node (lf 873778601320824964) (lf 107214061027352) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11342766217) (lf 963856087936237596) (lf 11342766217) (lf 11342766217)) (node (lf 14027440272) (lf 1004413776705437704) (lf 14027440272) (lf 14027440272)) (node (lf 7852679219) (lf 936825693676208140) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 1134986279256260624) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286643) (lf 981877085260431400) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 105014769516586) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 8707800032884510294036) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 117108525670533) (lf 9150593946049359642640) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998013082) (lf 1135009369000722484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766813) (lf 127550328922180) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 891813885987291192) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 7516815384) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1008922871206674508) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 765686707470549000) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 1062960569982206020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 878297596123529256) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 1008892085954936860) (lf 11745452171) (lf 11745452171)) (node (lf 133604958691475) (lf 105012756250636) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329169461) (lf 7748542315054057996300) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706439) (lf 756683909751963664) (lf 13892706439) (lf 13892706439)) (node (lf 11437512781245968695334) (lf 6863008546213539004462) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8120868889) (lf 1004411580500721714) (lf 8120868889) (lf 8120868889)) (node (lf 9298289549712696230074) (lf 91264028999718) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870385950048390) (lf 1134992876326060056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441222253529727008) (lf 1008923970718318644) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1843423) (lf 1044946177043005514) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 7748569360841078079544) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 1135026961187029016) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140421) (lf 136347495825484) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915945) (lf 8707691939896383438856) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457359) (lf 8707773038774536716358) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92918464454791) (lf 117660831105100) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 837761893560385576) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 105013293121556) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748884) (lf 801722101559345172) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 720655664502898824) (lf 79169937899536) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136309) (lf 1116988373153185838) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855771) (lf 1004417078461595704) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664527069) (lf 1098971775351881770) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627467) (lf 954858784151683096) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044231) (lf 1008906378532192310) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 5460866824533992112136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 129749620391996) (lf 3359007) (lf 3359007))) (node (node (lf 1384581) (lf 9150341751067296202780) (lf 1384581) (lf 1384581)) (node (lf 131405666967755) (lf 1117009263874408532) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 7453376393276635529224) (lf 16040943819) (lf 16040943819)) (node (lf 3228003) (lf 9003002014245277368400) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 1134992876326256668) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6510223437) (lf 860278797419986952) (lf 6510223437) (lf 6510223437)) (node (lf 16040943823) (lf 8707529812508821061644) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 783705503086870544) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 1134999473396219944) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269653364884) (lf 1004423674323501094) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554793) (lf 891794094777991188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 1116971880478769168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 100060658843700) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 134153237332028) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056383) (lf 9002920932959310135346) (lf 2056383) (lf 2056383))) (node (node (lf 720662262378037388) (lf 1116992771199516696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565257) (lf 9298113878533520130106) (lf 565257) (lf 565257)) (node (lf 16443580645) (lf 8559955857719852957704) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 1062977062656868412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 13086851096) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 1116978477548535836) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 1004423672310235144) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 891789696731480076) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 702640711807500304) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 9298167911833444024360) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839167513) (lf 1004418177033715754) (lf 5839167513) (lf 5839167513)) (node (lf 8255332411) (lf 9002956945263654748180) (lf 8255332411) (lf 8255332411))) (node (node (lf 116558232961156) (lf 756690501989793816) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107771) (lf 123151745384500) (lf 8389107771) (lf 8389107771)) (node (lf 139103053717661) (lf 134153237332036) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056881) (lf 990893079265837112) (lf 1056881) (lf 1056881))) (node (node (lf 1826977) (lf 1117005965339246616) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 981902372551442508) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781959) (lf 8560054936911655288840) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 1062963868517138500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 117660831105076) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 1134992876326748188) (lf 15771984011) (lf 15771984011)) (node (lf 8043744303020015894674) (lf 1044940126306500620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676543674628493180980) (lf 9002920912068589207564) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973577) (lf 6715398548333900709904) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957911) (lf 9297978763947629002798) (lf 101717107957911) (lf 101717107957911)) (node (lf 991257) (lf 990896933328093234) (lf 991257) (lf 991257)) (node (lf 68727329235005) (lf 936839987327434790) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410057) (lf 837761893560287256) (lf 3825410057) (lf 3825410057)) (node (lf 680003) (lf 1117012562409111604) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1044949475577888848) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 9002947957855609290808) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 136347495825432) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140365) (lf 1008919573745631310) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108541542568) (lf 990866690986704904) (lf 128108541542568) (lf 128108541542568)) (node (lf 3359067) (lf 9003056051943247773766) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756683911430455428) (lf 1117005970372755534) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 92366493351976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499029) (lf 1004423673115541524) (lf 7852499029) (lf 7852499029)) (node (lf 7986667575) (lf 828743699860488212) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155217544) (lf 981863889644191760) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136281) (lf 8043735274921919152174) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 1062954527768805432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 8560181056392919564330) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1286173) (lf 1116988373152940056) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 954863184077553718) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 630578719186059272) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 1044943972181000252) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 783712102170083356) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 1008923971792142422) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 9002902895471056437256) (lf 15772246187) (lf 15772246187)) (node (lf 3178861) (lf 9003002015344788996178) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 7822257242551085383708) (lf 3825541159) (lf 3825541159)) (node (lf 53331750395921) (lf 860288693024784392) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 7453313345080875483148) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 79169937670160) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 8265096200508301541416) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 1062972118746890278) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 990873288056537108) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944596496389) (lf 927820695592353808) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104750433446281242) (lf 1116992771199516724) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 51132995575837) (lf 111063492804676) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958111) (lf 891813885987225656) (lf 1958111) (lf 1958111))) (node (node (lf 990878240020267148) (lf 102262098051096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047094281) (lf 1116994970223247418) (lf 7047094281) (lf 7047094281)) (node (lf 2007269) (lf 747672308961034248) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 936857579513495620) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 119859854393368) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 8265096193911231774748) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618214931) (lf 1062972116733624328) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 990868890010025996) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 6420223621556246741008) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 819750793317351470) (lf 64325255864341) (lf 64325255864341)) (node (lf 991319) (lf 1062972119015325738) (lf 991319) (lf 991319)) (node (lf 16980599019) (lf 8707908119275567382548) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 837755296490422296) (lf 3691192343) (lf 3691192343)) (node (lf 4094074909) (lf 1008919572671742004) (lf 4094074909) (lf 4094074909)) (node (lf 1135030266232520860) (lf 1004423676470984774) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018081) (lf 7674737348549831868472) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 1117009263874179096) (lf 1826971) (lf 1826971)) (node (lf 59928820162635) (lf 1135024762163740748) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 9002812823478508863496) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 1062964968028782660) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 136352529055796) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 6862972514117985091624) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 1099000914021089292) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 9002947933666353479692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5435957257) (lf 7895990169053459496976) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 8264979110216524578862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1099000916571226162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 8560280133385698639910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 963862685005709336) (lf 6107144219) (lf 6107144219)) (node (lf 5704884293) (lf 1135030259721961524) (lf 5704884293) (lf 5704884293)) (node (lf 1153045214564942032) (lf 1044956072647655516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326229) (lf 8707908139066776682552) (lf 3326229) (lf 3326229))) (node (node (lf 794657) (lf 756690502795198492) (lf 794657) (lf 794657)) (node (lf 59928551661581) (lf 9150548947436481200212) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 891787497708224520) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 8707809069770579001418) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 981902379597906006) (lf 1138699) (lf 1138699)) (node (lf 385065) (lf 7600878305864728363048) (lf 385065) (lf 385065)) (node (lf 7852433429) (lf 860280998456541222) (lf 7852433429) (lf 7852433429)) (node (lf 16712130743) (lf 8117396136133673811988) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 1134986279256490000) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 9298113871936450363438) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555817037) (lf 12818350140) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056887) (lf 828760192534904882) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 5100699672) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047012421) (lf 9298276005921082507318) (lf 7047012421) (lf 7047012421)) (node (lf 1990891) (lf 8117197971152999383048) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 1044946171204288572) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120682653817520134) (lf 9150368772665060474908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297806) (lf 9298276023513268551766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 8117504215927661133832) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 9150422815860589019164) (lf 3825541129) (lf 3825541129)) (node (lf 7583965201) (lf 105012487815176) (lf 7583965201) (lf 7583965201)) (node (lf 7584161873) (lf 8707691942095406694412) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887797112474236461060) (lf 981863889643962384) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 133053390700723) (lf 8265105207707556298792) (lf 133053390700723) (lf 133053390700723)) (node (lf 1108007568553951430) (lf 1004400584847409194) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 8560181044298291658772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801187861) (lf 9298113855443775946768) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109979) (lf 963872580610506804) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218715) (lf 115461539381316) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 990893079265771576) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 116553870311448) (lf 221207) (lf 221207)) (node (lf 58829979639883) (lf 1008919572671742028) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798631) (lf 8117315064743311228936) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 936859778536783940) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 138551552344088) (lf 1220741) (lf 1220741)) (node (lf 10994736881380318601250) (lf 8265105201110486532124) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092925651) (lf 860278797688422412) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 7453376395475658784780) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 756683907336044560) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337364) (lf 1008901980485484590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967253) (lf 105015306321970) (lf 8120967253) (lf 8120967253)) (node (lf 16846315707) (lf 8560090982201348735014) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 981870486713761816) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 1008922871206674484) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 1099000917913403462) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 8117477220718175928376) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 1117010363385823256) (lf 1564815) (lf 1564815)) (node (lf 42336231399437) (lf 1135026961187029068) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098345) (lf 7453313342881852227592) (lf 8121098345) (lf 8121098345)) (node (lf 3293515) (lf 1098999263142838340) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1677860873) (lf 963877535123947578) (lf 1677860873) (lf 1677860873)) (node (lf 1941645) (lf 8264925063722461151272) (lf 1941645) (lf 1941645)) (node (lf 5704933397) (lf 860288693830090772) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982863588) (lf 8707908114877520871436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417976457) (lf 9150368766067990708240) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 963865983540887598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 105015709040696) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 828755794488393770) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550643867) (lf 1116985074618007576) (lf 12550643867) (lf 12550643867)) (node (lf 47834057990151) (lf 837769591349788726) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153045214564843680) (lf 1062977068226936936) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391773) (lf 114354578554940) (lf 3391773) (lf 3391773))) (node (node (lf 123156108116112) (lf 7895963154052764991516) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695823) (lf 9298140914424935563348) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 990866690986770440) (lf 16040960235) (lf 16040960235)) (node (lf 3490145) (lf 9003074068540780544074) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597722763) (lf 1008926176385433690) (lf 9597722763) (lf 9597722763)) (node (lf 925743) (lf 8264979106917989695528) (lf 925743) (lf 925743)) (node (lf 64327135043605) (lf 1004403883113906214) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 81368424349716) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 837748703044780048) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 981880383795314734) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605909) (lf 122609103093820) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 891810587452342322) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 7516618776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5436399625) (lf 1008908577555447866) (lf 5436399625) (lf 5436399625)) (node (lf 1876069) (lf 6567707497755597504520) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 990906273405468732) (lf 3326251) (lf 3326251))) (node (node (lf 127005338443943) (lf 85767007666204) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465229) (lf 1117012562409291866) (lf 5436465229) (lf 5436465229)) (node (lf 13429788193594314358860) (lf 8560280116893024223240) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178869))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 127005338427527) (lf 1008892084880834588) (lf 127005338427527) (lf 127005338427527)) (node (lf 7583965263) (lf 860264503768612872) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 666609715228344332) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 1135043458626453624) (lf 13624270987) (lf 13624270987)) (node (lf 925713) (lf 1008898681950797864) (lf 925713) (lf 925713)) (node (lf 134155184283858) (lf 1004411579695415334) (lf 134155184283858) (lf 134155184283858)) (node (lf 66528306077753) (lf 990873288056471572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 981863889644388368) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475176) (lf 1135002771931398190) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767885) (lf 127556167467068) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056439) (lf 1098976173398392882) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 963870381587218456) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047094341) (lf 8265096210403906191418) (lf 7047094341) (lf 7047094341)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637)) (node (lf 3309875) (lf 1044956066809086012) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 13086654488) (lf 872488965) (lf 872488965)) (node (lf 15637749927) (lf 981870486714155036) (lf 15637749927) (lf 15637749927)) (node (lf 123159329751184) (lf 1004417075240370184) (lf 123159329751184) (lf 123159329751184)) (node (lf 7718199347) (lf 945832893065166860) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 6198808649475800924176) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579221) (lf 9298140890235679752232) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510272597) (lf 122606955561002) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 8117513229723985657876) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 1116971880479064080) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 116553870311476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218709) (lf 127558314950724) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 909828284765208632) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 136347495530520) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 116555749425228) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257831) (lf 765686708007419912) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 1098989367538040900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 107213658914856) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 9150593952646429409308) (lf 15772016811) (lf 15772016811)) (node (lf 120410953375891) (lf 122604942295052) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 8117477196528920117260) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892968591) (lf 9150341744470226436112) (lf 13892968591) (lf 13892968591)) (node (lf 11437512781245968695318) (lf 819750794793762862) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 991329) (lf 1004413779524010034) (lf 991329) (lf 991329)) (node (lf 2072701) (lf 936839987327369254) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 783718697226534936) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 117655261069364) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 1062972121162809418) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 8117504242315940200504) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 123152819290136) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162629) (lf 138546787516492) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 74771354583048) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490127) (lf 8117504250012521594950) (lf 3490127) (lf 3490127)))) (node (node (node (lf 92918464454789) (lf 123158389325900) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 92364077432872) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 122605479165972) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 801722102096216084) (lf 2023543) (lf 2023543))) (node (node (lf 936828446616682632) (lf 927820693310439440) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655849) (lf 1135002771931103278) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 990896933730746424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 891806189405896746) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111115) (lf 963865983540641816) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 100063074943030) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892581) (lf 6124949611188743929864) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 134148203774012) (lf 3440927) (lf 3440927))) (node (node (lf 1876137) (lf 9297915703657241051164) (lf 1876137) (lf 1876137)) (node (lf 114912858300559) (lf 1135023662652325972) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 7674737322161552801800) (lf 16040943787) (lf 16040943787)) (node (lf 3260771) (lf 8707908152260916215888) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981128999046) (lf 819740899189112860) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965261) (lf 1004393985495842824) (lf 7583965261) (lf 7583965261)) (node (lf 16040943791) (lf 8560036924712169029644) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 79168327057424) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 8265069178910537269288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184283796) (lf 1044940128051331110) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905775554745) (lf 909808493555908628) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 1134986279256686608) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 954863182198259764) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 134155384815676) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023663) (lf 8117504239017405317170) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 1135007169977434136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7046995977) (lf 9298140900131284402234) (lf 7046995977) (lf 7046995977)) (node (lf 1908965) (lf 9002677715489687502856) (lf 1908965) (lf 1908965)) (node (lf 3359031) (lf 1099005860212703292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 113262784528408) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 1134992876326453276) (lf 12416524425) (lf 12416524425)) (node (lf 50033618231379) (lf 1044940126038065160) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 909804095509397516) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 7822122127965194256400) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 1116985074618597416) (lf 64324987412501) (lf 64324987412501)) (node (lf 794711) (lf 990896932791222314) (lf 794711) (lf 794711)) (node (lf 8255266875) (lf 8560280123490093989908) (lf 8255266875) (lf 8255266875))) (node (node (lf 954848892909928580) (lf 783712100156669976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064504349) (lf 7516815412) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520916) (lf 134155384815684) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056865) (lf 1044936275599589432) (lf 1056865) (lf 1056865))) (node (node (lf 1269911) (lf 963886874261880856) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 1008923970718318668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 801715504489578504) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 1098992666072973380) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 123158389325876) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 9298275991627431346204) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 1044957718492545036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 8117504218126684389388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140957193) (lf 6862972500923845558288) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669491) (lf 837765193303277614) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 1004423675128807474) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 1044926379994939430) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 92364077334552) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630403) (lf 1135026961187029044) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095471648) (lf 1004423677276291154) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326221) (lf 8117513249515194957880) (lf 3326221) (lf 3326221))) (node (node (lf 270361) (lf 138546787516440) (lf 270361) (lf 270361)) (node (lf 59928820162573) (lf 1117005965339525198) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425576) (lf 1044909887320457224) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391835) (lf 8117504252211544850506) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92368171745412) (lf 963886881576763476) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 1116985074618105896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820693) (lf 1044940126843371540) (lf 6241820693) (lf 6241820693)) (node (lf 16712130803) (lf 7453313349478921994260) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 1008885487811067920) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 8265096203806836424750) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956382669815962) (lf 1062972119954849848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 8117504234619358806058) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537050976269) (lf 1135002771930857496) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 9150539923744552026166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 7305541231908302716936) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 936859778536783932) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 7822203199355556839452) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 9150593984532266614870) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 7674755336560062316552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244397) (lf 9003056058540317540434) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 7896044218846057807900) (lf 2751782921) (lf 2751782921)) (node (lf 62127843418129) (lf 1004403881100640264) (lf 62127843418129) (lf 62127843418129)) (node (lf 1076488969238724782) (lf 7674674273965792755724) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9887797105876965343236) (lf 927820693310210064) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602945163411) (lf 954855487496159272) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 1098983323579875366) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 1044916484390289428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29139004497941) (lf 9150512881256066826256) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104750433446215706) (lf 1135007169977434164) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718556701) (lf 122609103093828) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 909828284765143096) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489035404) (lf 1116994970222805016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 860169) (lf 1135009369001164858) (lf 860169) (lf 860169)) (node (lf 1892455) (lf 747672309497905160) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 1044943972181000260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 123158389325848) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 954848890426392604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438002440724053245970) (lf 1098983321566609416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1044912086343778316) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 756683905725431824) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299797) (lf 837765192095268910) (lf 64325524299797) (lf 64325524299797)) (node (lf 712729) (lf 1098983323848310826) (lf 712729) (lf 712729)) (node (lf 16980599003) (lf 9003056024455457079316) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 85767007469592) (lf 5838675991) (lf 5838675991)) (node (lf 8389107765) (lf 113257214492724) (lf 8389107765) (lf 8389107765)) (node (lf 1135028616763703452) (lf 1044943978019749958) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304157634784) (lf 8560181064089500958776) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1237135) (lf 1135023662652096536) (lf 1237135) (lf 1237135)) (node (lf 44535388921869) (lf 1008926169741606988) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161895) (lf 828737102253850632) (lf 7584161895) (lf 7584161895)) (node (lf 3342661) (lf 1098993765584617540) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 138546787147828) (lf 13356032135) (lf 13356032135)) (node (lf 1400973) (lf 783718699239850024) (lf 1400973) (lf 1400973)) (node (lf 6241820755) (lf 860278798225293332) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028053) (lf 8707809035685718540300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 8043564121643404345360) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 837765195719196718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 105015708975160) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 8707908129171172032550) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 981877083783626776) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 136347495825460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714698912) (lf 1062972122370768988) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375385) (lf 9003074058645175894072) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 6862945485923151052828) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 9298122900026426048596) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742795) (lf 909801896486141960) (lf 7315742795) (lf 7315742795)) (node (lf 3375457) (lf 8560280153176907939914) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885787659) (lf 1008923977362178134) (lf 2885787659) (lf 2885787659)) (node (lf 3154452497) (lf 7822239234749645635624) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045637) (lf 860285396503117862) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 8560117993903508357140) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 819734302119346192) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 8265105211006091182126) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057755) (lf 14965833788) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 7674674294856513683506) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 116553870114840) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4765294601) (lf 954865381221695546) (lf 4765294601) (lf 4765294601)) (node (lf 1925315) (lf 8559919828922833928200) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 1062960569982206012) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952352403462) (lf 9297942725255005323292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092566125265038) (lf 1008926170815397978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144652) (lf 8560226073697495678984) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 107212047581200) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 9297996768450533867548) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192721) (lf 122604673859592) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 76970377838604) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 86321394720907) (lf 1008885487810838544) (lf 86321394720907) (lf 86321394720907)) (node (lf 133053122240658) (lf 9150548923247225389096) (lf 133053122240658) (lf 133053122240658)) (node (lf 999917328870719638) (lf 860288695306485802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 8117477200926966628372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980840614172431630340) (lf 963849492611383312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855786745484361882) (lf 1008908577555300404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890977949) (lf 122609640030276) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 1044936275599523896) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 117653516156952) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 113257214492748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 8560036922513145774088) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 945866977925742660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 8265123215508996046876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211795902611) (lf 860288693293219852) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 8560181039900245147660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 7822176171160722800656) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 95665028235310) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 122607492366386) (lf 6510256153) (lf 6510256153)) (node (lf 16846250203) (lf 828753594928267302) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 1008892084880637976) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 116555749425204) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 1004417079669555274) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 8560199078488010473528) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 1135024762163740696) (lf 1826959) (lf 1826959)) (node (lf 59929625469003) (lf 123152819290188) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642281) (lf 7674674271766769500168) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342667) (lf 1062977062656868420) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751602697) (lf 1008913531397734458) (lf 2751602697) (lf 2751602697)) (node (lf 15839084684) (lf 783718701655769128) (lf 15839084684) (lf 15839084684)) (node (lf 51132995625029) (lf 1004403881905946644) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863572) (lf 9003074034455920082956) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114908697043081) (lf 9297942718657935556624) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 981880382318805038) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1004411580903374904) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719085) (lf 8560118005998136262698) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 1134999473395925016) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 954863182198439990) (lf 127008023109831) (lf 127008023109831)) (node (lf 876645) (lf 1099005865245966440) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 115454224400444) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 8043537106642709839900) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 1008922872280514644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1044909887320522760) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 8117513262709334491216) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403029131) (lf 1117012567442522202) (lf 10403029131) (lf 10403029131)) (node (lf 7583686673) (lf 837761897184313384) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206611) (lf 105014501015590) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 891794094777925652) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 9297996761853464100880) (lf 12013707411) (lf 12013707411)) (node (lf 8120639513) (lf 9298140893534214635566) (lf 8120639513) (lf 8120639513)) (node (lf 51133398294557) (lf 115461539381308) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 936846584397135922) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 136347495333912) (lf 86322065875085) (lf 86322065875085)) (node (lf 860231) (lf 102262098198586) (lf 860231) (lf 860231)) (node (lf 7315726437) (lf 6789068426640514777096) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 1044949469739221052) (lf 3211569) (lf 3211569))) (node (node (lf 100616656707719) (lf 927827290380206108) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412365) (lf 1135026961187209306) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484331) (lf 9003001974662858768392) (lf 16980484331) (lf 16980484331)) (lf 3277173))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 819750800968704134) (lf 85769423585308) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62128917192783) (lf 1004379691844468744) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 7453151215494289850380) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 702640708586242064) (lf 11476885643) (lf 11476885643)) (node (lf 1369155862459121680) (lf 92366493548584) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 120960574963860) (lf 909832139229970470) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131065) (lf 1044916484390223892) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161240211) (lf 1008885487811264528) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 9298276001523035996206) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057749) (lf 129755190755388) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 1044932977064706098) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 1008906378532012056) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436383241) (lf 954865383100809274) (lf 5436383241) (lf 5436383241)) (node (lf 7852564549) (lf 7748299118475156291592) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 1062970465587003452) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 107214597963800) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 1008892084881031196) (lf 101716168335497) (lf 101716168335497)) (node (lf 123159329751184) (lf 1004418174752014344) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577896691) (lf 1044912086343712780) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 6420169578360718196752) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864371) (lf 1008898683024703528) (lf 64325255864371) (lf 64325255864371)) (node (lf 712789) (lf 1004413778987139114) (lf 712789) (lf 712789)) (node (lf 8389615707) (lf 8560235087493820203028) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 1134986279256981520) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124085) (lf 117653516156980) (lf 4094124085) (lf 4094124085)) (node (lf 123709890928797) (lf 129755190755396) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056889) (lf 936849882932084792) (lf 1056889) (lf 1056889))) (node (node (lf 1319055) (lf 138546787221528) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 1117009263874179148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911047) (lf 7305676339897124077576) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 990906273405468740) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 12550758539) (lf 9298167905236374257692) (lf 12550758539) (lf 12550758539)) (node (lf 133605092909203) (lf 1004411577950584844) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389300) (lf 8560199054298754662412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 9297915697060171284496) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968597014) (lf 8264961095818015064110) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 794649) (lf 936853737799548978) (lf 794649) (lf 794649)) (node (lf 68727329366109) (lf 990883183661121574) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893641) (lf 92362466721816) (lf 1677893641) (lf 1677893641)) (node (lf 581699) (lf 1008926169741606964) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1099000918181838922) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 8560226100085774745656) (lf 3178765) (lf 3178765))) (node (node (lf 270365) (lf 1117015860944044056) (lf 270365) (lf 270365)) (node (lf 44535388872717) (lf 1135043453861691468) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080093924) (lf 891787497708158984) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162451) (lf 8560226107782356140102) (lf 3162451) (lf 3162451)))) (node (node (node (lf 756683911430455428) (lf 136352529055820) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 954855485616848936) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 1004411578487455764) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 8560090972305744085012) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233932) (lf 954842291477315600) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655833) (lf 927837188266770478) (lf 3825655833) (lf 3825655833)) (node (lf 8191345281055680184474) (lf 1004423675531460664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975724) (lf 936842186350690346) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 1008901980485435416) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 1116992771199696950) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925349) (lf 6789032397843495747592) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 909835981346619452) (lf 3490079) (lf 3490079))) (node (node (lf 1876101) (lf 783712100559470620) (lf 1876101) (lf 1876101)) (node (lf 131405666967751) (lf 9298276022413756923988) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 8560181037701221892104) (lf 16846250187) (lf 16846250187)) (node (lf 3309923) (lf 9003056057440805912656) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 9297978754052024352796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436448785) (lf 860285394489851912) (lf 5436448785) (lf 5436448785)) (node (lf 16040911055) (lf 828739301277106188) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 819734300642705424) (lf 1155085) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 927833889731887144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1044957720237375526) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 936830091722784788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944596496403) (lf 7822347307946563190800) (lf 15944596496403) (lf 15944596496403)) (node (lf 11584825526706189451290) (lf 1008906378532012084) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725987057693) (lf 108864469516356) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 9002947954557074407474) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 102259682131992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 860241) (lf 1008908578629353530) (lf 860241) (lf 860241)) (node (lf 16443613413) (lf 6272640657369000624136) (lf 16443613413) (lf 16443613413)) (node (lf 3408183) (lf 1099008059235991612) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 116561319460888) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 927827292662120476) (lf 15637881001) (lf 15637881001)) (node (lf 63228026200147) (lf 1044957718224109576) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880275) (lf 936825693676273676) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 702640714223419408) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286613) (lf 1134999473396514856) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967255) (lf 1004423674591936554) (lf 8120967255) (lf 8120967255)) (node (lf 8255135803) (lf 8707854076080038838292) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747780) (lf 85765396856856) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860085) (lf 136347495530548) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008927827197329564) (lf 1004413780866187334) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050873) (lf 1062950674377506872) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1008922871206674456) (lf 1269903) (lf 1269903)) (node (lf 44535388921925) (lf 117655261069388) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 7674647250169005228040) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 990907372917112900) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 136347495333923) (lf 13355835527) (lf 13355835527)) (node (lf 129204361715851) (lf 783718697629237288) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206032956583854226) (lf 1062972117002059788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 8560226075896518934540) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957261) (lf 783705505100316688) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 7822257252446690033710) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 1044940128856637490) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 8560226090190170095654) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 927833887449874456) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 123152819290164) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 1062972121699680338) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 8707854095871248138296) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 1135043453861691416) (lf 6509830169) (lf 6509830169)) (node (lf 59929625468997) (lf 8265105231896812109908) (lf 59929625468997) (lf 59929625468997)) (node (lf 136355080093864) (lf 1062924286098374664) (lf 136355080093864) (lf 136355080093864)) (node (lf 3473755) (lf 8560226109981379395658) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92368641532038) (lf 1008922877850550356) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664227982) (lf 1134999473396023336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 1062972117538930708) (lf 7852433477) (lf 7852433477)) (node (lf 16712130791) (lf 7674674278363839266836) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 79172353818640) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 954858786031042606) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1098983324787834936) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 8560226092389193351210) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129237020685) (lf 100059182432280) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436399685) (lf 1008906379606097974) (lf 5436399685) (lf 5436399685)) (node (lf 1990887) (lf 7453115184498247565320) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 945866977925742652) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 8264925057125391384604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297862) (lf 9298167937122211463254) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 8560199052099731406856) (lf 1941613) (lf 1941613)) (node (lf 3260781) (lf 9003074078436385194076) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 8264979100320919928860) (lf 7046766631) (lf 7046766631)) (node (lf 7584096337) (lf 105012487749640) (lf 7584096337) (lf 7584096337)) (node (lf 7584194665) (lf 8117396131735627300876) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887797112474236461066) (lf 954842291477086224) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 133603213598867) (lf 9150539916047970631720) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164759) (lf 1099000915765919782) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956185273) (lf 1062930883168206868) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46731190542357) (lf 8265096187314162008080) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 102259682132020) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 114362027737156) (lf 68725718491165) (lf 68725718491165)) (node (lf 1827007) (lf 936849882932019256) (lf 1827007) (lf 1827007))) (node (node (lf 270363) (lf 1135009369000722456) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 7453232278088559411208) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 1062958370958917700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 13087146008) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 1099000913752653832) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 1062926485121695756) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 6715371526736136437776) (lf 9731956871) (lf 9731956871)) (node (lf 11363464596172608782356) (lf 95662612316206) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8120885273) (lf 1099000916034355242) (lf 8120885273) (lf 8120885273)) (node (lf 16980598971) (lf 9003074038853966594068) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 954848888546885656) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 1117005965339246644) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232471708) (lf 1044957722384859206) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3162371) (lf 8707755016679445807160) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 1008923970718318616) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 119854284357708) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500754985) (lf 828737102790721544) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162443) (lf 1044956066809086020) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7305658333200028598407) (lf 1008913531129298998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941675) (lf 7822203205952626606120) (lf 1941675) (lf 1941675)) (node (lf 5704933445) (lf 860280997248581652) (lf 5704933445) (lf 5704933445)) (node (lf 136905641205973) (lf 8560280119092047478796) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059469) (lf 8264925050528321617936) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925142) (lf 9297996778346138517550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 101161445589048) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 9003056034351061729318) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 1008898681950502936) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 138546787516468) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 1098999268176199772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 108856349327420) (lf 3424537) (lf 3424537))) (node (node (lf 15100813469) (lf 756690504405811228) (lf 15100813469) (lf 15100813469)) (node (lf 100344827939109294114947140) (lf 8265123246295321624660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 936823494653018120) (lf 7315742763) (lf 7315742763)) (node (lf 3408225) (lf 8707854105766852788298) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033271307) (lf 1117010368419266646) (lf 5033271307) (lf 5033271307)) (node (lf 7583686697) (lf 9150404808059149271080) (lf 7583686697) (lf 7583686697)) (node (lf 51132995510293) (lf 1004400584578973734) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 8707691946493453205524) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 819734304535265296) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 963865985285799982) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555816989) (lf 122608834625596) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 9002839868166017318962) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 117653515960344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 663623) (lf 963872580610654266) (lf 663623) (lf 663623)) (node (lf 1990851) (lf 8707493781512778776584) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 1098989367538040892) (lf 3244331) (lf 3244331))) (node (node (lf 100617059377319) (lf 819740897712701468) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 9150593986731289870426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408012) (lf 8707800026287440527368) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457393)))) (node (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 1597579) (lf 1597579)) (node (lf 7046766601) (lf 927827290380402716) (lf 7046766601) (lf 7046766601)) (node (lf 123709085573265) (lf 891817738707189768) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 891789696731414540) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 79172353589264) (lf 9731940491) (lf 9731940491)) (node (lf 133053390676114) (lf 9298122875837170237480) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553951382) (lf 105014769451050) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 8707773011286746021908) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840616371454885892) (lf 981863891120898064) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078634) (lf 102262098051124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053766869) (lf 122610311200836) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 1062950674377441336) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 119852807847960) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 963886874261880908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040927463) (lf 8707610875103090622472) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 990902974870536260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 981870488190664732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361361107) (lf 105012756185100) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867061) (lf 8707754992490189996044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 8043537100045640073232) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 1116988373152989230) (lf 31339772796967) (lf 31339772796967)) (node (lf 991317) (lf 105015306387506) (lf 991317) (lf 991317)) (node (lf 16846250171) (lf 7674674288259443916838) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 85769423388696) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 1117009263874179124) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 1004418179181199434) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 8707773031077955321912) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 1008926169741606936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 1117015860944044108) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584161833) (lf 8117396129536604045320) (lf 7584161833) (lf 7584161833)) (node (lf 3490125) (lf 1099005860212703300) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2751668233) (lf 1116999922454822970) (lf 2751668233) (lf 2751668233)) (node (lf 1433647) (lf 9150368779262130241576) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 105013293056020) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498644) (lf 8560036929110215540756) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 114909770817677) (lf 819734300642934800) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825655861) (lf 1008901980485681198) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139035) (lf 1004413779926663224) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 93463052255274) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 95661001654296) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 963870381587398710) (lf 118211393151111) (lf 118211393151111)) (node (lf 876647) (lf 1099008064269221996) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 120952453627964) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 8264898035527627112476) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 9150593983432754987092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 1062924286098440200) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 8560235120479169036368) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11476770955) (lf 1117015865977405536) (lf 11476770955) (lf 11476770955)) (node (lf 335889) (lf 927833887450169384) (lf 335889) (lf 335889)) (node (lf 121510330785941) (lf 122606687060006) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 909808493555843092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 927820693310636048) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 1008901981559586862) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605901) (lf 122609640030268) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105583) (lf 945853783786094642) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 138546787024920) (lf 121506572230805) (lf 121506572230805)) (node (lf 581641) (lf 1116994970222952506) (lf 581641) (lf 581641)) (node (lf 7852597349) (lf 666607515668217864) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 1062963868517138492) (lf 3244337) (lf 3244337))) (node (node (lf 127005875314855) (lf 954848888547082268) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434573) (lf 1117015860944175200) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 8707908112678497615880) (lf 16980484325) (lf 16980484325)) (lf 3309941))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 1035927981531660455) (lf 1116978477548339228) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 7674512144379207122956) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 756683904919994384) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1116985074618302504) (lf 1466419) (lf 1466419)) (node (lf 134154714497172) (lf 990896932522786854) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121032761) (lf 1098959680723976212) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 79172354015248) (lf 14161436819) (lf 14161436819)) (node (lf 16644513960) (lf 837769590141796404) (lf 16644513960) (lf 16644513960)) (node (lf 53332555767837) (lf 129757338239036) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 1098976173398458418) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 100063074762776) (lf 121506572181645) (lf 121506572181645)) (node (lf 860229) (lf 9150539925943575281722) (lf 860229) (lf 860229)) (node (lf 15906709733) (lf 8117233999950018412552) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 1098999263142838332) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 107214866432024) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 85769423781916) (lf 128105521160359) (lf 128105521160359)) (node (lf 15034097808) (lf 990896930509520904) (lf 15034097808) (lf 15034097808)) (node (lf 16846332147) (lf 1062926485121630220) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 702640710196887568) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 9150593959243499175976) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120885333) (lf 945860936517435434) (lf 8120885333) (lf 8120885333)) (node (lf 8389615675) (lf 8707809040083765051412) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747794) (lf 9298275985030361579536) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094124061) (lf 119852807847988) (lf 4094124061) (lf 4094124061)) (node (lf 139103322218653) (lf 129757338239044) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 945857082321043512) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 113257214492696) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 1135023662652096588) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911015) (lf 7674611221371986198536) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 1044949469739221060) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 107214061568046) (lf 11208302727) (lf 11208302727)) (node (lf 15772115115) (lf 1116978477548830748) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056162730178) (lf 1004423672578670604) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434528969722038816768052) (lf 8707773006888699510796) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973581) (lf 783705503489703952) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957927) (lf 819750797209681966) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967193) (lf 1004418177570586674) (lf 8120967193) (lf 8120967193)) (node (lf 68727329366077) (lf 1044926379994873894) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410069) (lf 819747494782369816) (lf 3825410069) (lf 3825410069)) (node (lf 614467) (lf 119854284357684) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 990906280049344592) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 8707800052675719594040) (lf 3260685) (lf 3260685))) (node (node (lf 6509830173) (lf 1135030259721961496) (lf 6509830173) (lf 6509830173)) (node (lf 59929625501773) (lf 954876378217087054) (lf 59929625501773) (lf 59929625501773)) (node (lf 1117020816129425576) (lf 936823494652952584) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277139) (lf 9002947965552190685254) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79174032212100) (lf 1008919579315667022) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 1008898681950601256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820741) (lf 1004413777510744084) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 828743699323617300) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155233928) (lf 963849490866274320) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639543) (lf 7896161322331974303790) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 1044940129259290680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 1044928579018194986) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618171440365453450) (lf 95665028186136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177349128326) (lf 1135007169977614390) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990885) (lf 630578718649188360) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 936857579513495612) (lf 3162407) (lf 3162407))) (node (node (lf 15302197380) (lf 6862972507520915324956) (lf 15302197380) (lf 15302197380)) (node (lf 114912858267791) (lf 9150566962934502342742) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 8707754990291166740488) (lf 16846250155) (lf 16846250155)) (node (lf 3342691) (lf 9003074071839315427408) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 837755297698627612) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 1004400582565707784) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 828739301813977100) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 837748699420622864) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 7896161319033439420456) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839151175) (lf 1062954526560845862) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283625) (lf 945837291111743508) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29138736029715) (lf 8265069165716397735952) (lf 29138736029715) (lf 29138736029715)) (node (lf 11585104750433446281258) (lf 100063074762804) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725718556749) (lf 122608834625604) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023615) (lf 101159633649720) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084556) (lf 954865381221548056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 663561) (lf 9298167921729048674362) (lf 663561) (lf 663561)) (node (lf 1941733) (lf 6789149491433807593480) (lf 1941733) (lf 1941733)) (node (lf 3424567) (lf 909835981346619460) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 117660831105048) (lf 9463472261) (lf 9463472261)) (node (lf 15637749897) (lf 8043735265026314502172) (lf 15637749897) (lf 15637749897)) (node (lf 63228026216531) (lf 1062954524547579912) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 945832893065232396) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 9297861653864642740240) (lf 5301723143) (lf 5301723143)) (node (lf 64325524332597) (lf 9298275998224501112872) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510272537) (lf 1044940128319766570) (lf 6510272537) (lf 6510272537)) (node (lf 16980599027) (lf 9003001981259928535060) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 819740897712504856) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 138546787221556) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 1004417079401119814) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050849) (lf 1098979471933341752) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 116555749425176) (lf 1564827) (lf 1564827)) (node (lf 51132727140427) (lf 1117010363385823308) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076870068535266164902) (lf 8560090965708674318344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260741) (lf 1044950569250865220) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 136347495456820) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 6715398561528040243240) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 1098983321835044876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 8707800028486463782924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2214731785) (lf 7822203192758487072784) (lf 2214731785) (lf 2214731785)) (node (lf 135801968418983) (lf 8043618181331607306286) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 1062972119552196658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 8707800042780114944038) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 954855485616750616) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 1117015860944044084) (lf 1728707) (lf 1728707)) (node (lf 123709890896033) (lf 1099000918718709842) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293461) (lf 9003002001051137835064) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 6420223628153316507676) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 963886876006727764) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355080077480) (lf 1098953083654209544) (lf 136355080077480) (lf 136355080077480)) (node (lf 3490139) (lf 8707800062571324244042) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92368641532036) (lf 1117009268907638868) (lf 92368641532036) (lf 92368641532036)) (node (lf 8781505959233624260750) (lf 819747496258879528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704818709) (lf 1099000914557960212) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 7748461254658811691028) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 1116971880478572560) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 9150539919346505515054) (lf 8120639541) (lf 8120639541)) (node (lf 53332555817045) (lf 1099000916973879352) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 828760191998033970) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 102258474123288) (lf 51131384569877) (lf 51131384569877)) (node (lf 581701) (lf 1116992771199991862) (lf 581701) (lf 581701)) (node (lf 1892547) (lf 7674476113383164837896) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 990902974870536252) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 783712104586002460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8191291231262545068174) (lf 1117010363386036310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 8707773004689676255240) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309933) (lf 9003074085033454960744) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 837755300114546716) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223377) (lf 122604673794056) (lf 6510223377) (lf 6510223377)) (node (lf 7584194641) (lf 8560117989505461846028) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887797112474035109892) (lf 963849490866044944) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 102266796662930) (lf 9298113868637915480104) (lf 102266796662930) (lf 102266796662930)) (node (lf 135804116066455) (lf 860285396771553322) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284712) (lf 1098959680724041748) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46732801155093) (lf 954842293356625936) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109995) (lf 954865381221548084) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890978005) (lf 122609505796164) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445859000902036996286) (lf 945857082320977976) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 113254932774936) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 954876376337989708) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 7748380183268449107976) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 1098987168514752580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 136352529055768) (lf 1155205) (lf 1155205)) (node (lf 10994520702000933650442) (lf 9298113862040845713436) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410953392339) (lf 1004384090159480844) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 1098955282677530636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 6862945479326081286160) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966136882) (lf 954858784151732270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 794709) (lf 860288695843356722) (lf 794709) (lf 794709)) (node (lf 16846315739) (lf 8560054953404329705510) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 963856087935844376) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 963886874261880884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 1062972120894373958) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7674755362948341383224) (lf 3195139) (lf 3195139))) (node (node (lf 1826967) (lf 117655261069336) (lf 1826967) (lf 1826967)) (node (lf 59928551710789) (lf 1117012562409111628) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161893) (lf 7305739390291907379208) (lf 7584161893) (lf 7584161893)) (node (lf 3260747) (lf 1062970465587003460) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 1116999922186387510) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 7895990182247599030312) (lf 15906201741) (lf 15906201741)) (node (lf 7852433491) (lf 1004400583371014164) (lf 7852433491) (lf 7852433491)) (node (lf 139104664461525) (lf 8707854071681992327180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697059465) (lf 783705507516235792) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 954858784151928878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 122607895019576) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 828755793951522858) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 92366493253656) (lf 10537361547) (lf 10537361547)) (node (lf 5839118407) (lf 1135043453861691444) (lf 5839118407) (lf 5839118407)) (node (lf 9445746397716005126304) (lf 1099000919389798492) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375389) (lf 111055641018428) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 7822176177757792567324) (lf 15100813457) (lf 15100813457)) (node (lf 100344827939109294114897932) (lf 981901274516242516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 945830694041976840) (lf 7181262891) (lf 7181262891)) (node (lf 3473761) (lf 8707908148962381332554) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033517067) (lf 1135024766928781398) (lf 5033517067) (lf 5033517067)) (node (lf 385041) (lf 837761894768394280) (lf 385041) (lf 385041)) (node (lf 64327672045589) (lf 860288695038050342) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 9002839851673342902292) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 837748700628860944) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 9150548926545760272430) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294605) (lf 111063492804668) (lf 51133398294605) (lf 51133398294605)) (node (lf 14093889000144529899614) (lf 97861098766386) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85837127663781805736280076) (lf 123151745187864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047094343) (lf 981886979388571706) (lf 7047094343) (lf 7047094343)) (node (lf 1089999768121016514) (lf 6124985639985762959368) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3309867) (lf 945870276460675132) (lf 3309867) (lf 3309867))) (node (node (lf 96218610196615) (lf 837755296490618908) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 9298167939321234718810) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590604) (lf 9002947931467330224136) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 107212852920344) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 954848888547278876) (lf 12416524455) (lf 12416524455)) (node (lf 15034097870) (lf 1004411577682149384) (lf 15034097870) (lf 15034097870)) (node (lf 7852679251) (lf 909804095509331980) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 1116971880478343184) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322962) (lf 8265123222106065813544) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1108007568553853078) (lf 122606955495466) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 8560226080294565445652) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670547) (lf 1008885488885170192) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004372998078618) (lf 1116994970222805044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733455517) (lf 127556167467076) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056893) (lf 1098979471933276216) (lf 1056893) (lf 1056893))) (node (node (lf 10551960966120767406094) (lf 123151745384472) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 99740291233317385788735498) (lf 981901273039798348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 9002758780282980319240) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 1044946171204288580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 4764803079) (lf 4764803079)) (node (lf 12550791339) (lf 9298140883638609985564) (lf 12550791339) (lf 12550791339)) (node (lf 120410819158163) (lf 122604942229516) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528305913909) (lf 7674755338759085572108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222791) (lf 8264898028930557345808) (lf 11745222791) (lf 11745222791)) (node (lf 11437233557518980268054) (lf 1135002771930906670) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 696345) (lf 122607492431922) (lf 696345) (lf 696345)) (node (lf 16846119099) (lf 8560118003799113007142) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1116978477548142616) (lf 14429905047) (lf 14429905047)) (node (lf 499769) (lf 1135023662652096564) (lf 499769) (lf 499769)) (node (lf 778319) (lf 1004423676739420234) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 9002920936257845018680) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 1117012562409111576) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 1135030259721961548) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121032745) (lf 8560117987306438590472) (lf 8121032745) (lf 8121032745)) (node (lf 3359055) (lf 1099008059235991620) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79790579942186610048679940) (lf 116553870311459) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 819747494782468136) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 122605479100436) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 6789203541226405904404) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114909770817673) (lf 837748699420852240) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772813337) (lf 95665028431918) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 936853738202202168) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 936842186350624810) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 95662612267032) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173319) (lf 981884780365316150) (lf 127007486173319) (lf 127007486173319)) (node (lf 942187) (lf 1099008066416705644) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 127550328700988) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 756690506821730332) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 9298167936022699835476) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726059) (lf 1098953083654275080) (lf 15906726059) (lf 15906726059)) (node (lf 3162467) (lf 8707854109065387671632) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624254603) (lf 1135030264486920288) (lf 13624254603) (lf 13624254603)) (node (lf 925737) (lf 954855485617045544) (lf 925737) (lf 925737)) (node (lf 134704470319253) (lf 105014501081126) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 936830091722719252) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 954842291477512208) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 9150593962542034059310) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398229021) (lf 120959097602108) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105567) (lf 990889780730888242) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 100060658843672) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047012361) (lf 1135009369000869946) (lf 7047012361) (lf 7047012361)) (node (lf 7047258181) (lf 666607516205088776) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 1098992666072973372) (lf 3162419) (lf 3162419))) (node (node (lf 100617059360903) (lf 963856087936040988) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523155985) (lf 1135030259722092640) (lf 44535523155985) (lf 44535523155985)) (node (lf 138554371817700) (lf 9003056017858387312648) (lf 138554371817700) (lf 138554371817700)) (lf 3342709))))))
set_option maxRecDepth 524288 in
private def p31728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7218dc3390635113e1a7844e88930d3c224436986960da2250c5450941127e2a2849e893b151424e42d186760b4216ac33b05a9198605d866086d70d2c1b5436786960d9a1b1c34b06c50d961a58364874f0d341d343a9869a0ea2226c34f089912662a284988937151424d45558a821552275c54309d5139e2a184e689cb150c27244e98a8613a22a9c5410aa515462a085508aaf15042ab50f3869643ca861c34f2185441e2c89080a0631514818503d867640f2882c5890cb1440e073804b04111d564018754a20303f409550ff8b12171c87ec56d0cb11e3e401878ea1f705640c44207840a081c006856303cd1ec63d887fca1f31d3c3fe50f7809643c410450f58b56168c34c50f380a616b41b550f1817e02ec01050ef8a461552802c161200943b622b847108da3a3a225c34f089543ae0e28327029e05d2874c4651f59439e23c84651f5d1d7e3d4875ea1cb054c356842b099d438e35a831ca1c3130425c84a71369437e17c82fb05ce251a86dcdcb1ae605ac6c44d61a1b6437c0b781711ac1437e6c3816b1ae143762d185c6a1b735f46b3816d1b9139261db83d11c91436674b84591f6543267578fb908c63fa2225c635089529d653a90c8a1af0d3c24350cfa19e20fa86ac157013e0622869cc6f1a9e118c695444b820e112a868c3271325433e193885ca19b0d342f48576863f0ce418f50cb8066011c03247798f361de253ac2f705ca29d2864c98905c62562863c0fd08994316023820aa187150c2a28446a18316ac2d38716970f08fc18e428b83be0a2a51aca35064e2e1a85fc34f01fa112a85ec6b5063d42ee1a7844a8e871f443a150b98b46081a190c339064142de19c86b5064142d629384268e331c6431e86cea167074c05180e484db0cf4136423783ba01cc11b50b184d242be307860b0aed42ae0ee80730479390e72190ab1c620edc72b50ab9c8642ac1da8e34a15b087c16a820ca1570eec721ce471c860f347154b11a03a42ac17282fb162142ae80e897b05ce25b2854c0390245429e38186f90d3d42965da8bc309e62eea705c21d0426382a6cecd9d042a37f2851c3bd07723eda850c02b2131427e19c86270c560c7284ec1dd00ee08f284dc65b0c52121284cc58306a51ec63e887b0a12f164432c474f8fa21d3a3a8c79b0ea11b062b5856d0d8142562b285670d8140962d69024a12704640ba5091816e0392847c71f06811bb6051809f0dda012c010508d8b021b1c2fb508ba0e21cb438b50898696151c2a2836aa0df075c83750878d1a1a5438b5085828a11c408d508380ee08ea3bfc24104860ea2074c8050efd038e07481a501c5420601c81e6a0ff15dc32585fea0fb041c227507b894612bc4cc507986960134061836aa0ef0084814829305a941d603f83a4a0e720343ac50718d621abc2bb506f816e039a834c5e10c25393e03f83a69c7f38fc7d490691f3138fe71f83b9076e393a71fcfcf07a238fa6f5cdd51bea0edc6f5506d8b121a4c2e3506b8d6614843745069877e0edc71643f18a8e030c1f8506780fe0ea2832c6b7087a139a831c5210dd541866ea8df507a235ba82fd05f1f520f3c727505f879a0f4c7164e4b9c963f7c1e88fa4a0bb1e943ecc7db0fb1416e01a8ff70041416635681530621415e2a085250aa941562a183390d7e1c5a829c1e70072122a828c6530dcd413e31a81070535064e31285770cda19720c8c1910342064a824c561209217da826c0850ade15ac128815d00411a8601a81228d3b1a8437d869ca0971584824c7e9100a1f7a823c5d30be541162ea85f2a0871b1c2ad50418f5a1fae40087eaa07f1b1c324503d8cf604fc16a503b802a003c03350398b0a00b423c8352a06f1194079811ca06319ec09f849c8e9b1fcc3a645f98d121a3c38b412d834a068c136870b05ad049e35984e680df04b4008812680db01bc006806c8ab315042ac45f5869a40c2166c5a3044e0b34027820a8ab717e42ad85f4a06b3fdc09150338ba60eec2fb50318bd202241d3502f8aee184c31387169fef03e407b81bc87e318441f8426b867a09aa3e3c5470c220fd2376c17b0302027c0de80f70f8d1bae37586f90dd91f1e053802102f606047fb476f8a8e0fc23a0c7410edd1ed640287b48ee320143b847398e721f1a3dcc73d0eed1da6403876884cf0cf4133473d8e7a1ee2816c769100e1dca3b3c8050ecd1e063c0877590021dd2815c139027a0082814c13b026e0082813c6b302b6139a812c0530415408e3c988151011408607d829aa03f018403180208cc31c0437e824104d5196e33085670cb5407617782dd05da262280dc4bb0972128c4dc501988a6119c79350178c32185c7a84df1879a37c280ac0fb202718ac14d5011834606ac0c7500fa01e3ca41dc8f38a01f0ef41e78f22a01b268c5de84af175d3c367868f3d07a23c8a786c3bf07723cb277dc3d11ead3bce77d8f0d1de60aa47a44f0d855e0a847864efb9df63c541528f7ea01706940d6818ea0130b1c18250078ada0a4410650058e021be41228320a00703ec01085750539400613c828311953ffe30b86191f11243e4878ffd881610542018b98921f243c5dd8417120d243e204840d07f2243a7fdc2ed05de20da7fcc04b1fef013c0de48d984f20a0c46c4ff5806a04aa7f9c45508ce3a8a7f8c1d10681) (ReplayFast.packedGroup 6 0x3fdc0944a6b8d7a091c1904a07867245b24bdc031170e0082477c1ad01cd21462d48368815b2cb420588ef140e028c0568a07224629ac47781d310a2038c072806300c206b4059897b0042062408f8b3c969f056c28d818e969303ec0944a0791de281c0569131169e2cd60eb872f0ab12af62b285710cb9281e5038b57066a281c5ab8b2d157a2d4a088c24502212af638f81c511de02b442885ef04fe09e47be8a6b157a02dc59a915b169e075c837909104ae44f413382251e292cd60e287dd0f4e0d04428827f04f229ac89e8abc963f1f2c3ea484f8eba1e92426d09f0f47164432e46ab8e5e446a354c705225116ce0ff8111851e0082056d13716a623bc428908304f229ac55e8111140e07140564111816e0cf40eb8541014603848c78241015f407c0aa8ff7031102b64778b5304f22af405b9137210629ac596841d166a075c2a08851140e02b48c3808d140e2d4c13c8abd016e1ca40eb8327015e04445ab872f2291044619386a70a2a1b443af915c815f2d4c2f686150bde2d5c397914722b21ba43758f830e0a162413681f90b8902b613c8abd016e0cf4394860310a2213c42680e1227a25ec02b918d231e08d411f8241163e407c0a78327169203ac1a0819d015a02bc3d0879d0f461d543c987f502960c4c30d81110d521aac2d9518f8442099a5a4c53f10a2053c19383410f4a1f0c0cf83db025e0e5c0de8b4902c6057c80f518d84f22af42f6861504b608fc115822f163e0c9c78d50ef8e5e43ba8acc4ed09fe45628c5c15502ae407a8c4c23f216d457605b8851011a45748c3cb1f225608fc3828267064207dc0ae9134a29f08d42dbc14f0b6d29d60aa8157004116de197914e8b6716cc2db8a74a30b056485b518382aa047c0c651818df61c0c374517f8e961fc28bec3971edd45ee39786b50dd145e63978554a2ef162c11190dca2eb088c88351738ce61c5a8b8c39722df181c1ed516d8d720c7c8b5c62f0e2d455e0ac9156a2d300ac04b51678bce09428b2c5ff22c71af419051618d661464374515f847e44a40d690b6a2bb053c1938176a2b7143438e839aa2b31ba43598b48a2af08fc8aad12922a71c141905151829e453e3538312a29b1b448a5c7f30f3d442e05c90b2815302a40cd910aa29315548a3c14f09da14640bb8b490eae1f248a151458a3215528a1c6ad072e13428a0c2430bd544fe03180a101c544f605b81e105b62c440fa826704da0904385913ba0520b5a1eec0b107b923be4778b52a2731afc2755137a2622d3a89ac0a1013a0082899c4eb09d210dc29a5131898a25ea897c035014d44b635c815d052a0c8a895c0b7225308fc13548ef850623ba893c5ef0e3614540a886a5072e1b4488884d090231b443afc75f102144960a986ad0625448e138827d157a23bc890c0b72165447e0238208a0ef41dc1cd511d8b46082288dc1d50a4e155a88cc1d50ab1445e0ad84e8a22b16b41b451138d4a1342888c79b101d443e0b286bf09d1443608a8174a2170c4c11a826aa21302dc13550ef8a4e42b2872c03303cd417682e839aa1431cac85050df83ae155286cc0331c9542c60eb8558a15b07542aa50a3970e01a2850c2f71fe14266019806aa10b1844135508384fe2d4a83fc6a5099d2cf625f8b3ca0ef1b443f987d4a0bf1de43b250518072392e2c581e6970f010c02281bc94eb1cec3b14065802a019240cc0bb04cd1e663cc87dc902f041c31a829c8da71fcc36946ed806a1bb240ad0ad0411204e19d9076901b163483f480b867a42c2403d0ed21b1201601290849007417c72548018a8243ba3fdc53b21c91fde1df90a28fb70f4485047d1867a2e1a3e7d0df14e91ea61a190988eff175c841454b869a1dfa096c1a7025914e639690508473077411c423d83ba08f211dc1dd04750e7e1a3839e873714e42a541f183b607c20f7c1db03dd07b60ed81ec83e7076c0f9428d868e0e6a0efc1df05190d4e1a1835288670d2421944d18a7613421edc53f07b51e9e3d487a68f331ea43cc419f8fb6067a3aec7db0eb91ef63ed87bc8f871f6c3e1479b8fb61f3a005c79b00151d2e3cd874a8e771f4439d47498fa21d223fac7f70fe91f063fb87c08f13200c3c447f3901a202a3e5c80d0f951e5640687948f0f20343c347e3902a1f8a39fc8150e7d1f2640a87c88f7f20543df4793902a1e4a3c5c8150f151f9e3f987fa8efb20043be477b900e1dea3efc8050fbd1cd640287348f8b20143e246f7902e1bda3f2c8190ded1f8e40986f68ac31f8c2b047e18fc215823efc7df0ac11d963f385608ec71f942b0419f8eca067a3b0c763033d1cfe3b0819e80171cfc005473b8e76002a39bc73700151cd639a800a8eb3071c29c854b0faa20343ac814f02ea202c35386cf0fa620543c982ab0621133e29d84ce87bb14fc1ee439d868e0e7221ac34908693fce2378ff2a1c70ce487141278a86049a865c221219542f619c90bca18f0d3c863509d8bae427283ac34d20e941f631a907ca0cf0d348335039868640e282bc1d520ad393e1a68e4ea0cb150c83250278a42409a134c33d04d109be19e826e87eb151c1fa44e38a86138a1d5c34d07550e961a683a487470d341d143ef8a8e0fba1f6c54707d90fce2a383f285a70cec16942d786760b5a16cc33b05b1111e1a7844686470ce4191431d8672)) (q (ReplayFast.packedGroup 6 0x1e0c19e9223019630241178c8b0c2a489e13b8abaa447321c90b8c77191e1e0c19d9223045e322c30a8b0f244b0b944bc5223990e485c63b8c530372069c60480e10286222a90bcc39191e1e0c0dc81a7045608b460480e11916032c30a88ec99270ce419d8c92990f314c19c833b18f6321c649c2b3054e324c63992158c560a62643c25918a6069c0d7833d18f6321c0c489e504f22812643c16b04b230e211cc327164101c60388c9306760ce48a48c730f0606e40d3833d047231c46438c8f04b231ec154830b15660cfc13b8c7711be08ac0704c8786760ce48a48c7300e208e463885d18bda324c38483390e0231ec37282a90d8e0c2c590423999261c24380833d04aa323c3728c7b05521b1c048cabf04f22d52038c33b06724524639833d0ba202446478a09047201bc0b48c8718e2094c61c809700e201d490b4c8798f605a4647870906721c041858c851872061c64386e90d962dfa642c073012d08e60488c8f1412114463f87a90f561eb43b887eb047102462e8878304aa09646388c7b187201cc6429215190e120403781690122032c910cc090456487e19f8c76990b096461c825518e201cc63d85d10f061c043878097012605c40658c8718121204370822b045e1a7c32d45d186760ce48a48c73034e06bc3a2877118f63214647825504b231c461c830b2156174490f9221190e063c0b88a0ea4430ce43708b7f06662c5290fc59104b230e490a8c870dc217fa642c74b0fe21d143b88239141331fc1e883cd1872486c643423998f60cec19c914918e6282461c825318e20c2c2ea82392436321c3658c84a437120490cc18700dd321613c855a941331ec19d8339229231cc5048c87243631c464284812432487a642c339067a17442e982510112321290fc0390b220ce419e865f0ae2094490ec01b025148663619218a4370c2c2ea90aa941302342f6870906721c040d381af067613b40b886cb031e1ba45068a1b0512282290cc5f70b0631fa90bcc850bd2094290ac3cf18fd484e2c4865ca423061c7fa520f8dc2196a906c615157609dc47649f793ee0ca4504520b8e021c3c34f52098b420da2901c47f23ff03f409451fd8e021c3c34d4783a3fe0cec19e91fd0f0547ee63d830b18e11e0e8fa8c7318fe482c8ff833b1926480c6299209005a11e4906862105161e0c074874f0ff2046c32382fb23f548368fa82ab18e5480e64983390676452401c920318e6079c152858b18ee0c0e9008302a417482c649858518fd482e8ff833b067a47f68fe8a5f04e22ac28ffc33b060247fa904c339067603ac078829718e5431e31490c6a3ff47fc63b920785c60b944a2520586760c02901cc93067600e40f3858b1916480405683030d0631da900c7010e1e1a5a8ffc70106761c3c8fa8c7323fa324c15582a518a631dc84083030b161a5a8fed1f518e60cec8838c53054647ee1808c76a3f300cc8fbc59103cd47d619c833b05320a5c2b3801103cd081619d833d008e08128f9c333211d19a635387e2826b0ca409a866905120b74161908f23e31e2c3ce44a18ada0d9c22284a0a2d718cc8b551ef8cce0a2417082c0a3db1a9c3685091804243c484851eb811e070c0bb51e98c9e195c85751e784d609b412181f90aed479620e86fd0ab1478e2ef85fea2df02c48b741958fb21e6c1cd819509a147860b286bf09cd477e39686530d354776398869aa3b702cc05a8020a3b314948ebc7312159475633c82d8a3a71c74279839aa3a31cc42108558a39f19a409a82c4a39b17bc4a54811939a20444c945cf829e0cbc2e74811865e20428a8c49f17dd173e2e79150a39740ac24f505b80fa416a8e4c50109f62f7a8e3c2e90262199c1624fefa38e3d443428feea38f1a043438f52979b12d42608bcca38b470c4e289b5896226d28e1c4b309922faa8e0c4c3096e26c28dfc4c5098624fa8dec5b9155d3f562628fd4a3771a9c30187e2a37304fc25051b789e625027eac4c3095626e27cece430fee3e741e88fd4a36b131c80651b3820a04040de51b1887e14c28d7c4ad126d46b6284850b09e228fa8d5c3f5083d46a6284850b0a0628da8d3c13102662d728d2c1cb06661c7c1768340a347056419051a18c22030c1f95131826a44c2490c7950f3d106e1fb86ab083642cc05c892117fa102c5de4921882a2f041fd8bca8837106c4908923081e24228cfc1592179106e8cf841108362f028cfcbfd08262ef28cec62b0cb91e5e0a884fb2125173e3cb81768b9b17342b185cea33705648c45199847e0c822a5c61116ae030c136854b03ee07e41b483f4a32f1e4416141ff817e07fc136473f886e1272063c14f03861cfc0b980c701961d6e3b0875502951cfe3ad87570eaa1cfc064814aa30f461c0af8296a32b163432c41f1807a07c28c9c421226f184489b5187a09e461c14c5191822607040ba518d8d4a1b4285fc7030cea19ec85f84e6a30f18cc273516d8062019a8aec13705a105560aa811f031545661449058a29303ec14b5147827e127a83bc71d20ed44f6878826c8c0318040545137818609b2898c6690585448e00b8122a2371d7c0bb47978eba1e5a408c14f0d4e20440bb47598a1a1d62848c24104d542160f4823504d1420e0fa826904ce1c2c0d982d696af030c8424b538e961eca056c0ad16a52cf638486e8965b) (ReplayFast.packedGroup 6 0x326638381b1194632946548cad0afe00ac26692630f561f145838c9924d718ac07d8c8b86420a725d4c47f08a215042a2854304aa49ac6458d1b1a26347426687f71751322e616857b06860f443ed87ad0fd6322c69f926d8ba6321a645c3430fb61eb43f587b30e961eac3da83d1005630b42bd8c8b185a1c1c37f86e919f21b2c30a8bc2991701d42e9839d00ea322a935c5410a8a150c6a18d531a9a349c1dc84cd17532ea45d984af13392d4e11590e48f5332145a987a89a47150c2a39074985b30b46914bcd979a15042a28bd1095e2f725e6c5410a8a131c5e652698092422269ac5450a8e48e2616cc2d06de34d2933cb2913f213d459352658dc215042a184810a55498e1dc8352a4c31b0c32c4afb84f22bea92fcbe304f22bc292ec6ff0e1a1a7a92dc5430a8e02242f483aaa4b318ac14e525780761cd2616c5450a8e0e241b28049185949562a285432481494e2a285430a8e0d8c1b2856b002a0eaa4e0c3cf06a526f616c8304927324e492989bd0a1a2702929c4f50a02271a928c2d51621493e2a28543175213cc5d8524d85ae0a628a5c27912c5312e8a586ce988b3114625524b81fa113a924c58f2101491e25a8b40a48715142a19242a48b03ec85450c38c52430a921c0fd089149061a7907ca47f163c872523d8a86151c91dc5dd074548e60248364988b15142a38371188a0e2c1b28049180928be51b84f3145d48d635f81650641488e2e991b78b0648d288ac053222924e649c91b71275487e02081eea06701d41de9032a37317fc2b585db0bb2421c914474d8b420d9a3a3c74d0e8d412621484ed09c613341de8b9ea06f13345cf4d5b8bba0e9a67dc999098e2e82653c5e90751313e0658c3b80ea0efc04947fd8a5614d40ad84ea851b01d42e9828c8e9f0acc81f816b0ffa1d3c81b4c39858e082a619c41d06cd1cde3b48736851b0efc1464c2f858e0a6a601c67b23712c8600a83a68efb09140b0831a8ed707bc142877d0ed5290e2648a42960f03d4311843490a70e2460a4645876e174c2fb45d18012077a0f5c07103b61c24380833b067a18e436386e5157e41240f58b128b0b0ce419d8b07064e27d2075d21723ea03ac9118d09067e33b4115822d18660e2c6ad40eba172485c601833b06720a642b8833d052e006c1288c2f1876187407585ed0b0a30e438487010dca17446508ca7164232722e8c2b100e2175432286c719e2097c23c802d05620cec19e85d11561191603881db06760cf455f8b1310a607ac17387df0ff2191261dc5ed00e21c24380833d18aa1b9462e82af189d30be19c833b052e0a642b8833d003609448fa8c030bda485c85c80710e121c046178c5918aa08b43728c5d18d61b1c12f8615160530be19c833b052e0a642b8833d0036094407591f5180617b490b8585187201c43848701185e32843728c3b19e1313e363825f157d30be2f680710e121c0419e86e5185e33ec6538c3b84be0acc3638abe985f17b438487010dca2c84669822b045a30541c58d02964311e4016833905661b1c81f8b210ffa0c9c90f4c03a472300c6178ce9067e3412617d1f5045608b4617838b1ab1300e12c8c4f187647d4115822d18060e2c6244c4f867e30f22c2cc4f0b0a160491ccc4104b23492627c3390676488c2c19215189e09646ae4c7b805e31ea91bc0110036029a91ac353246741042f952298b0e171281fc4650c3e40fa911c287245142e619c833b2291417e1ef8420a06713341ce4c8b812e140481940239916009c0118c40991730640158c02840b18a485d407180e20cec19e8c8b040934ce03980751942488c6884c8b844642e2102c20500e130762eb905f2139081664582051a6630746998205191648ca60ec37107163072699cd1f191634cc1028373185548ce686837f1831081611082048ec31e3c3b052318ad617fa903c4d3088d297e9038a5e8d071a0c056522f8ae21962916c00d002e04a2181c33b060548ae00b820ca4530ce419d8d29242a32f2912c07d04a1488e19c833d244317a40448250a36b17543ef448d891a2eac8da899aa43f1d3c08e50f9843e4202806c8cd04f2241a246c48d201a12b425a899e991f03c41558c8f100b43e4402521786720cec90a4c8f8afa0aac647520d937e13c44e24bf5937e12bc5fa4c938a7e02c40cf4c8f8c42314a645c33b067a31fe2d68053041931ee0338c77802a029a639c04906d131c603b85d70739314e34084710c8d30e619c833b1813041c31a829e8f0717742ff45d185ce0b9408d90f90c8d01c6380833b0e1e1e0c0388c7f0ba230e40118c09045608bc63b8a098d3e40722e8cc7f00e200043c18339067609641298c8f18e231ec2ea8c9318a6452463982a10ba20c2c63b8a09047a08b43b88c8b0fd247ee2bd8c878c2a17ca63fc0710f06321c1178c09004e31fa643c33d1916321c8fd920d191d47ee038878304b230e4011922118f5321e3c181b9034e321c12c80e10456487c63d4c8786760ce4643914918e6322c6478615163a488c90b825323f5488e19d9223161d321e64580710f060cec6298c87004a323c6048615161e08ac911d22518ed01c619c807118a6321c6478c7b1926488c9158c8b2452185458e80a3064e2812915cc7b0f0608b490f522980e2314c63d8c93190e323c19e920d1915488e61c8c87191e))) (q (q (ReplayFast.packedGroup 6 0x28c2568c9dd0226299a440c591043e079a42fc37b05151f86115806a88630ff4545428b85160e4c42f428b9a6a320c145856304424392145c6ff0e1a16c49348c830516220456887e100062c1c21886990d070ac43414afb88c6498a145d2691906011c0db870d050e0a2c16a822104150a2e9348c830f762bec58384310556320c58384310afa320c310828b01d21fe46294b97954a10045464ad1a4d22b42583c22123f12bee2d88002910315142a3888085170aec1638cc101e20a2a568cc83044a011c61c47b7870e1eda567c10b000527060c3852c910333048798c7490bf15142a38c1f21e6302a3f0c5450a8e336c8798c788f770894862477583ba097c3bf473988b60ed481b43998732491c4bb4399895a131c4ba4359858e0a62001c359000609641cc8003030e15042a1852d0732000c24086ff030e1c1c2a085430dca14c2001c0030e7118760ee857b23690e6638386ff0eea1ba41cc442f872630121ccc7bb0eea000c61687110e0e06ec2a081b10a860e643f0888104a609ac190842f0c3a164485590f910be354c6488d071962333c12f830b159e13cc568485f83621c1c19081bb0e2209ac42f8ccb1a0232b464486150616097c569485f83761c4413585410a861b2c63e885f193d22066238c4d0d9630fa42fc25f0c2a2be42798afc8fc31f842c8925d10be33ac67286cb19ad217e0db870d0cb218ac92847e1885e18766af8d570d96342a217c42f0d8a1b24683442f9aa61b1c68043998f761dd40018c2d0e0e06c42178399188e354c12986151a020c845c9832516a910be38881bb0a862fec30a8c4d04a609ac57d43998a8a150c42f8615189a10bc1298d231a0e32c46a187e103ba0d1c1a7907d0732333c693861d061615fc60e485f8a82150c5ff84f121491f866a184cd1a991eee634877518da000c61b8c2d0e0e1bfc2a085430a8e41d463383bb0dd2185485247758006096439ccc451885191e23d90c28007000c616838724a61eea2cac63f17c5158612f876a8257006c095442f8a8a151c2cb8595172d10b600d812288571754643403b81f6048a002c41f1a2d000e01d8359160e30b42158003000a00ac2168d131a361edc679842f08a21204695857d0c3e1a0412a8ca30bae30742b087e70c860cb4323442f960e346c61686ff0e1a499434b8d2b0d02115c5e689b0885b30b40158b071a4e346c2bd802b000a000400185451a261edc2e983bf0c2a321c3f487b50fbe0e7430f842f085a34ac2408bce885730b42158739070e349a39cc03b06b230b439c857d160e023438381bb03621de46898d1b0f6e0d1c30f80390b1e33cc12a808b0642328c0ee85d7183a1f841858775197e1dfc07d9003052e097c0f381fb19011fbe20f8d3a8e7300ec1ac842b0e721de49328d2a8e7330b46af91071a0e349c1c58c3104560cfc675442b86b200ec616885f085611442408d451a560efc39c442b88560efc2e980750af6321c3f787491382025a215cb07011a06ec2a281a90a8634f46a28615220e33e419f8cdd0456038461080cb0855217e616857b00760d64583885f110234f430a8d1307a211841a987ad0fd6156c3638cf8910330b42bd85d3077e22043a587f1190d22061df80750a82150c04b81690a59217e61688810ba6217a440c03b06b21144616857b160e220469e8d13069218541e892330fb5220638686390dfe00ec1ac8697185a2c1c1a383bf070e15ec68d87b70c3e1a0464386150fd222043ef491d8b2e00f410b81ee8857245c48e842b12352e5e69b90f319212c1e23e9242938305a4037435986b2318c1b88c2c86b3318c6328c2d0a8a151c1c583650092301a01dc08d035206c401d835918d2319c0c583bd18de30b437f85410e1a1a5c34089c1145213d45de49c18a862eda42fc39306f6308469a8d2c8f6f15142a385970b2a32048798d0e86b30d6401d8c2d0dfe151438685470d2e1de46898d2b0d021edc2668d1b06f60e64687856d06c51eee1bd8d0e8f6f15042a2854317ea2f9a3bcc387185910ce023806a886315142a38c9521e634e21ccc5450a86492a1accc2d072630a469a837b1a6100ee21987bb0f6e34741dc802b185a15fc8618d4b00ea0d1c2a285430a8e27045ce8b9f172e217c1a9842f08620e643d587350fbe00ec1ac87789383430c22a8d4a8f6f1eec4e08467077a02343db49c1877a430c04687070a8206a40d885431a3613348248bb30a0e063c51147bba186023469e8d3f1a260f3c22d87b78a8206a40d88543173e2e8427a818f143d10ce6168451086631a463383bd00ea318c2bf802b13821ecc3a5809702e2317a39cc615244510ce616845108fe2ea464c807303ba1ce46a58d3f1a3a0d242eb857f00560ee41a987ab0f661dc43e28ca52156332c07a86230866002c3ef848f00761de62c990891a611ce6616845108fe2ea464c807303ba06c438387391a7a344c2bf802b079e0d4c3d587b30f8a1de42af87b724d6330a3dbc47f1a7a0d2422885450a8e03d4219800b091e00ec1b28d2c8ef31f143b8834900e6077465290ab198603d4311843300161f7c247803b0b26422469647398bae331c68d84cd20661eec3db87790e722c1c65f8ca52155331e2eb83bd0afe00ac1a987ab0ee21ed48198ca52156331c67e830b213942ae3158ca981f60a72652c3092155) (ReplayFast.packedGroup 6 0x2eca80dc333203505ce0e28331251a213c0b9530b86620c9450c44418e0a1c2c2ba863708820082984c57505354c1e4f28335157d4c16198832513cd285e50b8a05064e2c7250bc331064a285a969c56f25a527ce524827906620ccc4f94a4986620ccc52452f98e261c1438886fd25f14c0e2f083a6a60302e420f4bfd97fa09e457f52ff84f22ae297ec27917d101ee315909680f301ec03c81bca5f701341b34a9b954e12ac54d52f9a182083297bc59d0b4e08ca97ac4ad105d4bce49d811912ed23be0d088eea5e3121424586290cb14bbe95f8486a5db4afc16c480183ae200296bc1a325ad4bae81191ec8ebf1a9428081510ebd4ba62608ba08fff14242798b268e831d043ff52e7860a08ca972d057252d4b8e08a8a64a5c312b44db52c98a3e4b2296fc59d0b914a360e28331068131b6636928ca5bb044c05652db8ada15c430947cb8a7e34d435687ca8ebf05d43af8718a5b306cc07352d783660392968c7050e160a4496882d8a5ab10e424e52d38ae6184a849c14f0656424a968c1ab06454b3e40b90308f971f2c37b52cd8b3a17125f3c60d17cd4b2e31f8e769fe33dcc7f88f609d4f3a9c22a8e94a59310f465152c783ea0bfc90f52c583ea0bfc11952c3893a126409e8366a5830d3c1a58498a57f0d3c31a8576825b07d409652bd805e01aa95dd03106014ae621c9030a50b07441989284a56f12f44e252b585da02b2947c49f251e1262959cbc50c7e2cba958c11713ad2f7625f84c509922f72957c117022a2792956c6a502a21b3c955c75f02e94aa632080aca54f1a9c18752a58986268a951c4c91779447e7a28f3106e23c92636cc6d1f7a0ddc7cb5103a23e440a950c817090d0f5e287835107ad417639581cb0a1241748d2529f8a42445a94ec13f05b14a6e94e929b14094a76089811516754a6e08b8a32a53306842735297899212fc5f05295898a13245fe529383a630c2948c52309154a3e09c844ca51b31b47d5528b83560b62944c131198d4a162859284a50f1cac942d05d1a354a0e28c84e8a503270c26189c8a4ff12bc5e7527d883a42c28f2c1d723c949ee08181bc8da71b4c3cf52799e1a386470783b71c213d3e36586c71e9d49de0fa83049bc70dbc6f1527582ca05742264de79bce0dec6fe521f827e0b5a2cdc59b243d49ce7eb8e5907723eea938c1c5066a423a8adc0e122b6038a937c7cb0f3d49ae8d9844ca4cb498c6f3836f1bb9498e1c4837d1f294976089814aa4a706640ba5251820e12123acc71d0eb1492e879907904cd491e1b380bf04cd490e8e080530c22320a919cbfd13922fbe2578beea447057480f51f1a3e202b458782e912f147c68f882f505c2261a8f8cb6f05be272280bd0171e8e18547a24d8fa3e236fc10a8d8ea3e308741098ebe935712c425e89aaa3cf3d446e0838b1e59472640b82d8a38f2a942628956a387059419151c180a6082203ec0bb00f9430e39281cb2185165631e85949bd337a46ff83711bbd46d626291c09d6318547d44e9f9d623a7a4dac9b517b945c626480ac9d63186430b8eb09d3f3a8430a8e9ea2b7075c20f51478dfa1c2c34f5143801e005403550e1808e011416c50d98fb601ba863c6110841431616c8300a187471c8f8834080fb01f413350a583660382844c611084541f68d9844ea0931bf43858696813308746ce409583ea0b5a000c0990002025281fc0490e993b5676a82131bfd1fd61f2841e8faf02dc133461b8fae1fd430d5037a06e0bbc17689c8a06f02b417d8978a06718f45e0502795560bec4ab501b8c7a0bbc78f500384c6184a70fce1f076e386a7f8c3b91c4d3f660d081ad01c13f1e7df8fd90772396a6abc1d30311354e1f08e4e9a9b01241b34d4b83a603826a1c5670ac60b1c61c8017053d34fe85791e6902715d44094afb805a2bea69ec2b3207d1d3e2c0874e990f0edc9114759865a1d625f5c59d190d19168708bea8b07160c3224d3b89ea472269bc0b122e134d60a9914298d304ec6344b4f83aa2d3a696c1c722b51f6e397880086870d0c3ed477f83ba1dfa68dc72b1fe1345e23f90c69a03150c8134c8d90be3232675ceed04be3b32672c1a1035a039211dc0730baa08ea66ec4d30751333e33d9146999716742cf8716998f199c1614cc38b1608ca658c23f246932b60a3846f12e5329600d801101ba06140534ca382b6139a64cc56f0ad21712648c05106c9128600b8139094132262f083aa990f17642c38576990716941b34c818e261c2c2a2813d093e31e602681bc98eb31d420b84150812241a63acc75123e102c4824c75883210345dd4c6983f60b5a633c1d3016a06f2629cc7518a631a41bf8c6698a731d46298dd506ee376a63acc7918d231d46334c7998a6374263acc6907223e42633cc671f4d31a61c28c6898db31b41b8836d1fc931b67e483831f8d31a61c583731f89319e1c883791f25314e6298df306e2378a629c38306da3792623c22f21b10c0e88390810b160c0a622d16b053930c62a380b9037930761a585ad20e120be4178576936b19fc8e189b4981707440e589c4980b30141e683b71edd30167ae83bb1ead2ffe1928327140527fe192832713fd2fae80d89c5203612a45f54bfb85120ae25fac5e9011214841d44be78c1215da5e6c72d0d2d2ede314844e975318ac32c4a2f945e)) (q (ReplayFast.packedGroup 6 0x9dc4b34a4784f2235251ec487091610dc29849b98ed62bfc2578af68ed7131c25a8af28eb703f42414593902e42ac2424443801a31da1f7cf491cda0acc78a4395876a0f3c72240418082028c0e983950bb2110c1f792d32626462c3b5932287df010405193612645010622183952646164c991839504b24d840208443072a2c4403092f907de4c643829333060a4cbc2dc8ebf04aa3c6c3ad8edb04be4c121f7c3950bb2110c99181d707de028c9b092d32626462c3b5c5ff0a4e063a1f7c443072a4c8c1f7859384561764382870b23ca4b6c30985a704aa4bb416981ab026e322a020c44323e20e542ec86130b26018464192f9018a083c382830504aa1d6c50b8ebb1dae3c4412f80410ed50fbe26483ee8f7f16e478d43efa646110c1ca825926c2015c3828b110f7e2dbc12a81310eb60fba3dfc0ad2646110c02b8b11262e4d4419892528eb70c8418e922302064c22274c58d0bfd0fbe0568a4716022e442748bca872b0fbc221806300c21c4c388839503a61d6c4dc8835265e4ccc8c5932326c21efc98a8c8325b64c4c4e586590c7a31b406b8a3d037926e63ad839513721bf49724a3d83661c4c38890110312149459649b9a52a1d6e1f7844300c601843ad8b1105b63fec4dc92d717f2107451e4bf98e164b6c11082d32692096a51ed233162126e638592ec8eb70fbc221932326c24c543ad8e1726651d6e264875a8f7f1c1437e85270dd11d6e1ca93230dfa12fc82b9336872b28f44dc83ef26464d8498992db0886018464183950eb64cbc9b1822b0cb2406c4e5475b88860fbc991806126c2320c4dc84c907291d4e122808a89d3053c0e081130a7e4d7a1cac70b26664c5c9a88b01072a12cc8a84395815a0cc49b08bcb016214fc0e080570e0a04bc0d592d702961d6c1fb87530eaa05443df87a117f212fc8b7908f17c20e54600852309d126e61f7932326c24c4c96d93631371385e99585b90456385c7a8535f81621d6a70bce1707a23caa4dcca3d13724d7c221522382c2488a929c6fd24a54d8e38286fd0dca1ba4291865ca6c3075c05c841d01c94d7e623822b26433c7430a8f1aa4a7070497e87a10f4a1d543ae90df029613b492952fd8e520d02976c22b04420b5a950d25925410fbe22180db07de034c06c809d0146018c3858c4704560884129901f25fa06ac0ae82d725d94bf638987050e2206f4190902925db2c4480b8a171e2a3c3c1c18f1aa46704fc7ea4ae78e4a0d021f7c34b07dd110e22185d90dfa1c2c91990df2162107496d93130c2617fc2d285190a464a3c573523388863f5491992e184b2038a919d3190bb21c2c12c90a5093e16941f292ec857f04c415f514b84f22baa5fed23317fa4b844e14fed8bde3fb25fec4c7096a2fa25f7d14b17de4bf4970932897df452c5fe8bef2665452e99092fd265212b48a552fd898e12d497e532197fa4ccc2579320a6bb16941b5535b9efa18547bd535984f22b829abc3b91d294d46056933302264c5a998d33109d54d2e2f79076a69304449a49338a67f4cfc30c86151be94cfe6f986171bf90fbe1a692d301720fba998c4e9087e14d25e8c0b500a928f6998933e8887110c37e90b126451fd628584f11479110e3858443262a10741f2935088871fd422180a3135626e64f980ad09924cba4d5c9ab070e0e4c6e149ab9ebe0e246e54815902a12cc26484bf17a120564d589b1094a26e23fac7f5083a075c07080b3102a4ce412d4ae795ce4ccc94b84bf266d4ce62f18250902b02d496990a5267208cc40a81e126964be299cd2d3214a1c2c182821f267207849a5c28f23b51fd63fa934aa6474c8c9aac4c509864cca221c6fd0e0a110c99e86e4a6a746d4991cbfd09924ca2221c44301c64b6447786fd21624c8c38591c50e0a1bf4385834b26a6445499c81e317ce18ac372535386961c2c24e835d03c62f9c2229134a6471c2c8e292db0b4a184c2f190b726454cf62c492cc88871bf438286e9267a02e49a78442a6a34d2c050809d264d4d3e0e980a301c14d366678fd488874cf41f2841d0e164d342968fd525821264221849f027a44d4852534da67a0f9420e87050dfa1c2c372847b09323f529a5c70b214a47129a4c01b05394cf637e933d268f437c20f53458b4a0d8a9a1c817090942960d190a4a68302d409d8054a67f02b41769333a666272299ed2db267a4c4e2b19312a67b1c1437e841f0a461974372533b802a00340fd902900a94ce64de8232a66f09e45775335854e3bd297bcf1f1cce0aac77748158e261c2c97b881504654cce13c8968a6630bec177932f92f209e44ae53238e16320c029801704660a74991532d93424cae13c895ea653270c13c8964a5474a8c4cf5327a3963f52409cc691025472e96091ca9ff73fec05682fb1045286e19283310666286a96cc1a325b14c965ff8b8f142a0cdc58d51c5893e3f567ea91c4a6470c144dac21f05b1191632291b513694bbe31592eea5db1c2c641836300a6127411981e325da0c12990c27915ed4bf697e8af295cf12f42588ae704f22f3a0bcc331251a213c0bc531f895621d298ec25b063e0942987c0fb261d4c6e77980aca633161c966531793e209e452349ed93da290298ac7130e0a1c4437e8ccb259a4c4e2b28612a6232d5419a8a0493db09e44f6530fa612476a986c5150a02) (q (ReplayFast.packedGroup 6 0x15423f0c0330fc1500e3978550a8031cc49eb53ff81b230c29fec07f004108de185825f046d0e762e9839ca7f71c9c1cd45f18d8e16042f8528783a24a1a9fcc64b0ca22f9a9fbc33b0ce21c5a9fac6630e160b140f4826c994f022465353f380a64fca7fcc66f0d313b8e7fc820c9b473b8c773837f1b454fce2d683669bcb0dbc6f253f18cee127a9f7d16b05313ab67568e95076a3a72954c63b25514fb6318862d0e2d4fae5d38b230c7a2e929f4c0bb04d54f9e31386250e2d4f962c8865ea7c7419c35e85e906414f8608f812121e14f7e16e82891a36248418753dd8cda19ac2bb501b8bf6406a9edc2552105472633d91c8a7b3148c2a853d78cde1a5a9eaca7704fe2dea9e9c65317991b8e39686e2a7a3192c5e653cf892601441b452278cde127a3d4c3d10f51296e2b1856725864a3c226801706cd22c64588a5b04ee2302467d227119d4f361b19345279716a438b53c9999617129e3c2e111910d765c8835c91630a0c13c88b0a78b4454136861126894f0e3988554a7830084878804704d9230e461828315552ede2458bb709094efe0268364a77b18a42234a7d94fa3ef29ddc4a510dd4ee62b692fa80d301a4021804907e54ede54a85b91525312e199871f189646929dac5e5074506663d0879d0f1e1e4c0cc82c2a767194c9d8c5290dd54ebe967903ca39304fc6679031238247229d6c6f90e061a5a9d5c7030dae2f3242fc85f18594ea63988558a72316842e4419b83360f6a4e7c9cf04f2277a71fc34b1c7d210e9c88842a23f3c941c38f4486ef447c1bb8f2b06da3cca9d3c21104363b3269ec5811a791d3e014874ea007178c8015101830e44022abc72f0aad4b5633992d4a5071acc94152c78ce24b1a944c2e925110f7630383dc894319cc25052c98d6e4b2294fc6b3253d487e33d921ea38316b48e04d538bc2354a0f5c58103d546e62c391b8a73b00b464352438b4e490a723c3e51905294e13f827914a538fe2d2857696df2dbc5e04e2b9c7e391c1e183cb076238aa9c0d38105f24e729d2d3a5274e0f0c1e58e0ea74f384c1e88f24a74b3d1c79683c51c314e8e1d88f2296df2dbc5dd53a1879e0f04709539d85ee268a035c011002e01aa97ac4c725e94e6626b81669f4317841d14e479c8e0ecc1e28fa09c8f38d41d68e469f8b3f147c8837b1f4d3f161c3836f1f893ff69ce8ffd273210045cd539f86de0e1c1c08fc4a1db16743094807900e43b423784551d5149fe93f8bdaa73b3ff49cc8bbaa73709c456f53999ffa10241fc8bc89fd706ac27344df810e137c0b34b97959a0c9c4f54a7d9fd6118c7594431972e29f42078430a72f09c413f8aeca72b09c45725393816e038293fd27f135e26de25189b6a4ff12ec93f539184e209fc57e538f8bc6096a4a1c95704f2250a9c6c4a91531186e393861b0735400e2d39002a71716749c4c58b0b9129f6541840514f94e1e2d283e50c253f261c583731f914e162df85bd17c14e0e52a827915254e064a582fb150d4dfe6f583ad078637ba880c03508fa44029bec59d0b0e1722423ca7b064e277a421caa504f22962420c84104fe09c44234841908609e44204a9b953612c42618a98a6f73c946dd838b1e894ba69749379898613144ac52e992aa132455345578a46155a640c363190646d497484d719014dde2df85bd178141a68348dcb1b860e0c6e35069a0d20e441c58f58a0d33d7c1c28f7a87d30fa483452e9990646d400b844c991718d46454a2d945a102c2018a1c945b289c1fc8a2c86ef447c1c183771e414ade5de92e9133d46d638585a525864d12751cea308c23a425eed1b517ba4adc4d64e3b9ae638cc1b98e3aa6eb0514733537383a2072c0e2893aa6e3041c243536f847e468a888c4fd22214aae353814f25554db635281510a02133a955d2ab0da14dae0e581c5127d4da620f9120a6cf0d3c009801f26cb048c242533181fa18da3cccd2d0f3216da5cac3251729292e0af93309433292c19483351431292e525832717294d8e298848a887b10f429a46d386661b4c946535f8b1a2ea29a8c3b91e6d4d26284839aa66717841f083a2a657331c0ccc199062148ce14192329f3b14743714e439d7e22b23fbce431f3a1fdc1e983cf1f414c5e28d90aca2231c7c1948d35222247b2369c5150da54c2640b8c02a21b144c88652f98bde47b2975d2eb0b6d4bb629186e696df131c4d048c996de232288bc51b222d4b967878f1d076e3c4a969c02f014d1d7e19b875e82f3044c0bc528584a648d2929c5230dd1489e1419226a46709dc581522784ee2bb28f2cf450d023d22467c91704f2233a8b7c5d90bfd454638286fd04b21b92847c5d9203717f42bb4b6f85062dba7fdc72b25093d4617a88889db748dc3504ebf84f2229270bc4b51235322e083844c98ef14643714c6d98da0bb4177889e98db02b417d888a91eb00bc03348c9919223d2457c8af06660cd445348af915e0cc44784bf98342155a5b7c277158d232613c88c886bb2dbc463405586ba01525c8c283244d2dbe13c88ec965b09dc56f4af791b609e449240418082291e57984c91111246e523891b11a1247e57b891e948f09dc5234af785062bda523c28315e9247e523891e923709e448d4af784ee2bf2579caf311b209dc5804af391b2248a444caf3050609e44444af3913a) (ReplayFast.packedGroup 6 0x1c149b789931a32268c141889f01462d3c88889be89a310144e2861113521c1437e883709a2149c35586e90dce47a42c689b1215e328c315919f015a264c19289bf13464ccc27b917c89a310144e286111352182c49f84d10a32148c4df83a3134626c41cb8d29015a01bc08c8e7c89a324fc30787050dfa20dc37486e7211e47a44d1862b136214443e880ad00de434408c8e82832f0e5c35681531a6a13443e681970f820f6a694c331015910162a48d29080934ce11a830e880b272430889c5080a24fc1419369113d101630889a91392101439381c707361f4c3ee87930f4e34ca6adc283113d34ce4e4870b015a09fc19892fd203a256416d81f521060b4c11a823f050e264c0a7830c9a532724141889f04fe25644e286111352101469487d703ea02b458889a326d23fec49f4d29938a09046948d25139934a630889c51a52356c4d1850b241a4a7c49f4d298e0a1bf427686e89a3f27140f481f51a3e2622692c5091345347e144832518161cac80e93df06821bcc3d0878f058134662f789a29a2f02b458891f29a2b0a0c4e44d11891633742434d0d827e19ec81e82d919e307d41834cd9939a145449f415f82be10fc2724cbd83a6063258fc30705ad13461cd8b1f09a13286379831098c308d41864c4fa7e6333a620c71b25f130662b1856d0cbd3026196932a97a7030c9f6926a958f1c1438886fd199641b2560c6710d3d247648e8e5b1c6e0f0c7284a53a7d64aa4959482990520082527ca4f256a268a527c2ef05f625c24f3c3c9078e38d248ec91d078a0f447f3491d9f7e0f2c7d547f18fe20f141e88fe28fe33eec1e58fa68f6b17042e185768ef70ecc7078e13075a38421d9c77b1e4a0ecc791477b878a4d423a7ca5327362a123a4c3c31cad1cde17b89c88e6b329c12d45f38be6129c26089ba8be72f4c25a89b28b3715ac2b285c68af715cc2b485fe873b40c4812428d85de0ccc31e82b8850b0cec09b927b047719c416a423794ea06220f5c73703dd008e038833906760cf40f58ca12876008c0758cbd046e08ec60c821319e20c2c5608a51057a08b466c4237804603ac65e81eb287608dc692833906760cf468f861515a62b1c1448aba847708ec01180eb197a07aca1d8ca106720cf41178cf10616294211dc071042a15ea011c0710e6a07ac65082371a4a50ec11d87730ed2023403881b9034e166c686828d1a22008c1e58d1507be0a140708420850b07ac65082371a4a50ec11d87730ed201c42cd8d0d051a344401183cb1a2a0f7c3bd903f1a3e185482f8284804707ac65082371a4a50ec11d87710fd217548fd8d1f287207ac65082371a4a50ec11d87770e9234cc0468c190046032c049428d83d6328411b8d25287608ec3b887e90eee1cf43a4808d0baa0efc14691fb07b2347c81f8c190046313a0f5c2371a4a0ce419e92211a220d1c2e9825318820efc1ce874f0196306467885f3197a07ac3da474f99e21d3c1ce8253188208dc692807106760cf42f98cbd0f6a1fc4527830328811fc6129839d046e349462085f3197a1ed419e8339244234441df8d330ba60d1c3f8809303d6008a3f8c39d0e8a1d9c48e943c8f6b31040d381af067a31840c482a713cd1d3e03887358426085460c857b988e347a1cec2770739025e014816b012d0e7619e83392442344411b8d2504a631041df85d319e217cc65e857b00460e7461d8d290e961fc484645f386720cec604921721723464694874f18c115ee2bd8cf1067a0ce49108d11046e34941298c41077e174c1a385f303d71cd469482a90c4207aa39ad107045650f22f9c33d0672488468882371a4a094c62083bf0ba631840148c3b0e961fc413c85f28af708dc69285810af634a468f9217197a311c1cec33d0672488468882371a4a094c62083bf1a660d1c03881db1832008c01e8c3b0e8a1ed439a839d01ea03c42658d191a2e318211bccf1034e06bc19e825504b23284a1d8c41046e32f490b90b91a5231840c482b313cf05ac4f24237988201c419c81a7035e0cec19e830b046e2b043b982bd0ed2336448e830318c206240b589e6923b01c4115822d1832247468f5441857a336282fc0c5019a417c68a543fa076356aa1ec33f19b150ee038825f194150e62d0822f2711395e40183c50782395aa1bcff7006204a2753cea708de11647d85435a0361b9268eca1f174e14345d04c299a3a30a43bc4d3183ba01cc39a4c299a3a311c6988c288e8f0b7c464411b8e8e046aa19c5450a8e504a698c5450a8e0e2c1b98c2d282634c2a18c40f27f550be4ab89df022629a2995c2e105121a9c31e932b0f0a0ada995c78b0f264caaa16d1c101864fcaa15c15b03aa146c0c647fb89f21feaa13d42714fd50a63378498a84f12fc4a554258caa19342bb5423867a183c38b542183a6028c0c754138b420d8a0b1c16328254ff601793fca83f15c432f511ba2361b3aa0ed03d191640c2a0dc1131671328e31386291945506629a91e0a82f059435f831e82f30bb40bc50458fd24112a0ad3e70c5218940da849ca827057c010442d801e10b28a6d14d068150464278340a7b31cbc9ec513982ca44e25fcc72f0a322fe494146b78d6e1aec2bb5359a6b22f02a07c0b907e5503696685c50b420fcaa05c087075104ae007812aa813167c3398576a80f00dc0f354058e62))))) (q (q (q (ReplayFast.packedGroup 6 0x14a429d88830fba1e9c68b547fa8be520426284c910f94aaea2f91912556132440f852510594aae4378525107d4646a2f947ea237073438e84ed069a0d3c08992ad10e244e442c8861029e1a9c3ac92ab0796446a427c3352322213c8d25463897e20ba8e9c5750ad215cc2b7852921de474a7e8c01f003200740098863095e20a27e0c87f0666212a7add46310793a0625984a5105938761a5834d069e3f442478fc08ec31d8470e83b91eb539ee1a5834f1cf6123c7405483a90621b4a42d42d1059520e25184a91065474e43588731f3712ec4174f6d8c721b3a7b2cf9b091e3e3a7adc34b069e3d6c2478f549c4712cc4194e1d86960d3c70e848f1c45211625585750ad220762b9856f098a20ba3b0c34b069a0d3c7b2848f1ed914ee25d81cd285a14a4432888307f6474a055c4ed02d202aa058c34b069e517c60188250992215a055d48106960d3c24d81b3069a4b0438583f503561c0c2758c03098e20f442a886310f2219c0e08151251214ec3b08791015602c43cd881d108a34d4895885aa903517c41b84c3106551fe25f84bd106d51f643784c9105905d60e2815102e951ee352871f0d9d51e62ba85690ae615bc417887110ee312e3528c4aa8ef19c48ee509d83621c5a3c0c67105a503d607a81df8616077c3c0909ca8eb056418d50458afe1854187c77f076e1dc48224239861e08e2a39c223041551c638186f90d3551be34c946d8e061b92a35c53f105551a63858268a8cf15d42b4834f0cb2120aa32c3b71f95518e257881ea8c318441a5834d01860fd2a2fc66f258150b626384af285a21bc337886aa85b12bc960886a8f8f030c3e34127a4b2205c0818126943750b4135430f866a0c3a11cc30f143608e2a2ec51314492a5654a8aa7097a2a4254ac4c3096e2a52a2dc6b327a6113245cc8b91509320e89b8c8304d9516658e8b5506524a1aa2bc6df0db21c5aa2ac0ad0992130c4bb5361a6c22f72975c32f25d5514e9f6844ca8a30b5c2d4867b18e51d4e0b08752a0ef35641e88c48838f14340e39076a89f1cc434f544d898a210aa25c5a90cde31caa24c3870045511e8a183a68a0714242818a96a88b10045a6509980924262a21c1d7275129365348279149951062ec85db0e2d50f62828a88a463158c91848b9850622e28f6d43d23d94ace13f92b2a3db47b4476543d84fe0a0c459492584fa2492a1dd0af0aee177c1355439a53624f408c8978a5f34be44ab541f8daa1b6424553eb8db61b7c24553df8ce2477a9dac67127371cb434f536b8bb2177c88451fba26e4c0c8fd535b84fe09f4483522f8aca48ba126c24d0c1644229a8c8ad04ee27ba995c2ff1c2d4c26728810720613cde1db8f36a3f717d413451198e6244624c3c98705ca47ea5f4c4bb17d14be613e889ca567221c1418956a55310ec94fc1391cb54a7634f872d0cbd49ee314844ca4d7222425d891ea42f192c32885769d63485c30c8eb0a42f3e9c30b8fba81cb075c0724e1795e6385c444520d95e6222426088cea3f70b744bc51f9895e246a8f6c27d14d1230e461827f04fa248a8d8c91704fa2a4a8bed17d1cf211b4743517d88de11c47b15173a26e17d27ffcfff26b52c3e3828268930f2c3c1768986a29f3a5c2348e909d6b11bc2368eb4965b2cb44834e59845647e23f8c7f11cb21fc48a78e4ca2230f0c88847478e8e22228a7c7f1078638ca767c6151d9d44461d88f9ea1a314d4298909b89a6121a849d1b10a69423e52585309ab715c46ad505f84fe09c413e88d69d7b02e405983a68ba3085475e412b813e04aa11ec30b0ba208f2811c6e109d13f9e398866f0d3d3bbe39686e50e062f3273ec0b704d9396e337849c9caf1cc493e4e518cf64a7271ac2470d7a0c8a6adc24310150e761ce90f2937f11ec4df4d29844200cc2194d258bca13641d44d1f87be4fca68ccca716ae0e9268ac08307c60e9266cc3e1083d328e2b685670b89302e26c93b493ef088c2d193889393132c65349bf8c52134c22649a983ea09b24c9cf8708f23d723b0c1310ec24a224c4d309207924862b2941e918b0a0c47246ab84fe0a0c4624405a1361962187ca1b13ed02be20286ab2256264c0578325015902be3558405139202bc8958993106e0c3c2fe80b704d6177c136827f12b207e42bb81f5131208d419e80ad060a2c4468f828919ae3bbc397916a861f27246ad830f139220dc05b827f12b2078c69f481185123bba3e9c92106190c3e4e480af080a1f4c397828304fe227c4ac80b7225609b4187826a8fa727246ad8405016e09b40f4833d015e1abc2b3856d0b8a1b943e6c85f27cd1f062a291728b9715b42b385ca815f02bc355430f846a264c68f80ac815f02bc4e289a30812273405789c51a4a1f04605871d07364a1c3e987d50f261fcc20280b704d608d489589930d4e0c3c36782a501591f0620283292256264a057c0af0d57345444f40af8a822734202833d106e02dc0eb826b046a272413f8959225609044d1899306521aac05180af269d1aae4e6893f19b216dc8118c4089ef144484944d18ace17fa202c405138a272430889a90e5213444e684f7127e4dac19a86ab0506227c05b81d71346145489389bf04fe32c44ac8993102247b4046880927261e4c8a7918e8d5727242688d19139913de30889a9139210144e284d1139a) (ReplayFast.packedGroup 6 0xdf41c783891f21115e23684571f59114e234846708a63eca27dc4fb0a26141c5fb4623a0be22c2303c4eb09ca1acc29a457b8af60ccc1988a368af72cfc19a89fc8aeb46c4141827f117515ce9ad88b88adf4acc97c456988260ff444945598b0e17fa29dc0130c9a195469f448f86fe3c821decdb706e236fa1cbc37307163cca1a7c38b1dd10d3633882d68697403c70a42fd8e061b9a178cfb51c660ef47cf42e99f8e39247d183bf1c6d0a7e6028f731ec20ed47c2419789e20fec0cb419b83a6028c9c9419585e20bf40564125816e26a200fc235050e4a9a00ec7c30f360ff41cb819b2225006617d92708027007c009834f0032049414f9485090a042c091834f0032049400e829f290a1214a2f819528cd0a7e092801d28be14ea0cac01d28be0d2c1a78c03003215d400f801302520a6c241919f0c722c441a5834f003a126c960812f0cc6517c601829f10ae02b442e8289032a0b0a14fc12506960d3c00e849b025e300c263882510460a7c413412586960d3c00e849b0346006496086fb0aaa04bca2f8c03003e004c419887d10aa130417487210906121431c810b202a049443f81231096467c42d829f8512331c0cac78d0f0e0c945fd412580320d3c00e834b0936068c96086fb0aaa20cca2f887d09821c8424185750ad2498207acff31d2211647d6401d803215d42b485730ade211400e882f10e603d487791d728ce21d4260886a81eb006400f8013069e4d94422801d107615cc2b785690aea20bc00c801f00260d3c4358125022a3fcc74880ab88a63a3a00ec019003a4d9c740401d803202ac3f290ef28ce0072055c01923ae388a00cc01901ea12ac05580191c4603d2055c0190af603d200ec4b12775006600c8169255651fa00cd47f01564b0437d801d0026029c1a5834f0936068c601945f03661c2c2ba801f0032156406d8c99032a44a414f89ab219e13243038828832b517c64c834b069e300c00c856f041a4b9c42040f5815615d42b485730ade20bc07a8187032a0d3425f886a869b13b428f90d7109218e4a3c4195a3a603d61a68877032a03d44394195907615cc2b785690aea20bc0e580ab011a13b43958194869b20ec2b9856f0ad215d441781cb01560234276871f032b05e442440f590c22124055801f21de148c41d921110d60cc408c83511cf102c631180f4815715d42b485730ade065405592f5103606542a480b1069a12bc7ad8fd1104614a43b0833310710d362b480ab032a15d440e40b181560654058931f0aea007c14d85690026079c40d82ff27be05a4055881b032a007c85490d70c7212ac2ba85690ae615bc424881f105d02c60b480ab1036065400f80b1069a42a486b86390ca6123c2578849103f21dc19b911a891f007c0b490a90aea15a42b9856f06960d3c4178823103e39ec1518efd091e3be21a6c19501564c7a058c0ab032a4c7c05880ab10360654410834d10ee12bc41c434d832a02ac4158337069920ae42484af10452086396865321c61ad412a86e4903f05a400f90a91046435c19b865310710d362b4801303ce0d34115822d135502c60ca81690156206c2ba801f0ad215cc2b780b12152435c31c8653103e12ac417481f81560654257884910b221dc195911a869b0d2c1a68f0e816302ac43a80ad10ba0cac3b0886481570654262945f106e0d2c1a78c032582126c0d587030162206c0ca85490aea007c14d8823063e209c1448c09015620e4294881e9037065440d94850a7712ec29d481b832a517c2a485750ad215cc2b794831f3621aa391c41f084e02e41fa4195903620840ca8862869b0e1c1b783891ed2311c6e24195869a206c410819510e63f043b0434d903620840ca8873003e0d3c29488630e461b848548486832b206c410834b069a0d3c60192c10936517c05887030e1606ac0d9887d10660ba427583f510f2219c4318195072e21fc294883d1066007c009834d1096048c08983051cd50656361881b10420d2c960870b069a0d3c24d81b307ea219c38181ab09d621e4a2f887d180611442ba801f0ad2218c298839702d20654425829b0cb218f478448218af6145c291852509da15d400f85690ae615bc009812321ae18e484b945f105e21dc4388c4b1091206e40d857b0aea15a42b9856f1042517ca31886a904351f425e919110e9206e436948310e6517c43e84c110651f96258887c8f970e347c9472386960d3c39187cb0fca0efc40d8e2e8e470d2c1a787231c3a0ee4729848f1c79206e2478e288fcb0d2c1a6834f1ec91f2e1e883b70f951c8e1a5834f1f62123c7ca457b89621c8c3988e810a46145c2bd87e5096620d441c88310bde38741cb882b28c249f4410827b10351f9600f8019003a004c25988288f970d2c1a6834f1c72123c7204723896620da390d42d10d9181e1a592c10e160d341a7849b03660fd40d5870309d6198ca2f84ed106e20c441588350e42180c3e5831f104d14ee25c8836832b0d2c960870b069a0d3c24d81b307ea06ac38184eb016204bc331945f09da14ec419881f105a20dc418882b28d61c8c29483fb072e20e435281950f221f94303882105ce4fd229dc34b069e126c0d592c10e0602c4143853b098e212c144831f10b514ee1a592c10e160d341a7849b03660fd40d5870309d6517c601886f10fa20fc43d8869039a)) (q (ReplayFast.packedGroup 6 0x33ca4e0c58b0dfe08b40f3800d1f42311c6218c0718c60dcc63241b78152001461481bb0a82151c0db82a9054e270463e8c5b0902000c623806f269e33824e0cc6f13822b3a63ecc13000506de05481b70556335c6858e59182e304c1c98c2c98271a4c386c22d060d1bfe37f8c2d0152311c609943306fa336a37fc5b10dfe15042a2870d0d3e3f5261bc889022e233a611c38b1a5528260069122938308f467741b78152335c62f823d000502a60d482db1412311c0dd81b70e1a270419f8c7d01c202a416a8c23180e30dc0a480cb0e29308e1518cba8e2b0b7444640a9992a28242c587150e221c1c0dd86ff015239bc11181e7001a0044104912924b102a664a862b0352282462381bb13820cfc63e80e1036e0b6c2a0870d0a8e0b5c14d80171f4202a44878c231a5d31f664a8a090b160b6c38381b703621c3401b825303ce317c190822305460b5c90a8cba93833254504833f007245d40028c2909022d240dd871104da0b6c38681b705ae311c2a0854318fa32ec15e89c1035206ec07088c89f4730d469583731a7132560db82db0e1a32540f482d70dfe1a6c80e4c959412325415882af18be00b463e4c95941232540168c6f055a342a504c85f05b61c340db81e905ae1bfc504402d8b16088c84040279f4600b40138c069f47318c0128c1a9f4315142a38f9a9f3b168ca394f9b8b420daa670c425121e3382693c0310245344e1be836f1835324e2d185c898470df41ba8c22988708f45674bbd982e0dcc67a47e386f615142a38d0f072648e460d44cd8c92157c846430f9a56351465a861504be0c3a1a9c57f005a0d4a0a9cd2b1abe4e746a240a98a82151c212400589da001405481530e0e15042a28d271739054e00280a90a86310a054c4cd0a820014594815316f20c940548543176613b40d481b10a8e063c67e90750fc52b7656e8279177513366898541000a2ca40a98b79064a02a42a18bb309da1c1c37f854719fa1ba42668b99a47633e20a9c541000a02a45948543176606c40a98d13144a42dc198925b19fa1f8e2668cf882a71504002815315ba13b40d8942104ee24120a9c70703624dbc11f90b71a2502a62a0800524aa3e745bc8b290a8a2eac7cd832501522ef4332872502a61e741a085378396267a0a9c5410a862ecc3568547173214dc3f18603177502a692a80050a823e745bc8b2909da1c1c37f85450a8602a45df86e70a724ef2054c3250a82150c5d981530d5a151c5cc854517561c4429b899f0266072c8d287a50f3a067c649879301522b727cec70703620c7a7cdc005036e150438682db05aa2d8416e8b2889e72a242798a80973b41ec4cd84bb1739349e29c848c9a2700142a08543189a2efc5d98501144931365dc8a2b09e6288a621d24f095e2694279899c977313d42868bb88fdf1ffc59743af84f24c12002cc430a82151c3f783af076a0012621d23d18851fbe2a085471a260f043f7428b807a00fc1454c438a86151c83a8c4d1a4e0f4c6214c4d879a0f3c6264bd38c22151c19e8bd28d9f190428986ce9f2b13c4a184f65866a0ca44984f5b90e63282032c00f00c91b4e177863d0bde1b4a793c71f0a2a023c0bc4e418a124a1a3b8d1c1199d08f62c58e4081d318842c086c70baa19243fc877101d208f224cc4990272126a784c5890d262ea23ffc7ff165213f45a24ef98cde1a6a724c5011c913ba62c4865e98f3014463c4e818a1250c273dca75031539be0f490c10b46217a735c0c10041394e2078ffa9c93054483f926f24e139061169080893312646678673053510d607984349c7b1acc3724e398a262efa00ec4fd0c06007271bc71b0bde4632717c70b0dfa1a626a1c21f1a86079a711c5170aaa068c39f4e1d8b46162434785f927ce179c2bb4de38b4a4f2a6adc2eb1ff5004e009943a9a7f004c90b4d178026406a650c013227932660098d5a8f6b004c3da4c8580265092640c01327f9312e00994348d6f004c35b4c05802650220b1c01302c508de009823697d7004c9e04be780264f8253ac01314e92b1e00993dc93fb004c89d49a980264fe2088c013022125ee00992229173004c8c548b180264cea441c01317cd21fe0098bea90fb004c8f4487b8026424243cc01323b521de0098d3e90eb004c82d4873802642ba2d9c0130b6521c6009897a90df004c89a486d802643da405c01310151bb600986ec90d7004c845480d802620320c9c013032521a6009907090cf004c8174865802640a2431c01320552186009901e8043004c0104577802615da42ec32d22b1209e3d0879d0f1e1e4c413485b8bea34647d093e887330e6405648598c6213542274857802617e42f3942490ab06bc84e483b8ace20ea414c3351051115e23484568f9b01c43e6474987ee1d22425c713158d21262a29414908b1acc7ce48418cd64f4241fc01321e120f62d28c808da71c7c369483b8ada4bba41cc501255920de0e0910c82f3072c0bc48138cea204a41ac2e5218520ce5ab924a906302e43b7482f8a425082416c72f22c120ae1dc802b190920a6280947a904f3284161482583ae1f6a411c82308aa116473448239cde11bc793482183aa14940c5481f8ce20c0240ec115022e27e240dd1730fad1f9630893028e4319b42d746638e42198c1c08de28ec30ccc51547218cc637441ba8dd48cc7) (q (ReplayFast.packedGroup 6 0x321482445e58bca0ada59cc0ad12e6131c59c4cbf8d161a4415b4cbb8cde0ada65ace3b07260dec6b54c9f8bbe15da0a0c01b028130d6084883e86f330d41b6c3791b8a0db46e1437986f20e147aa4c5f8292317a24bc051092d32566d983891e1d32361c38f0e98fb31f47af837b1ea931f61b783871ed131e64318c9098df25ec190434f9b4631bc1a78da498df0dc41b98da898cf498c6f34c65958e1a62631ce21019a032c6e34c5f828e35f262dd3751b65181e303852c98af07a403881bd10ca1d12628c72d0dc92fae00b8bea989b06b40d2818c988b1c0c37c8698988706140bf81bc987f01249f98c82987733c41824295852a15da61acf671b8e0dcc7ac4c2d958e1192614c6db0ec930963b28576984700445984c2181f60082455c8ab1842222c08c88849843045408b88a69157225447281131155307e92c8299026e1002127c28f049e008260dc2470bd5138e35b84e2982f06cc43b4a8b8ad60942200c34d05ae167c2e241db88022a2a08dc1db0235303e431849a97db32140f54ae595ca12cc255893b066a271a572cae5066a26ec2628bec95cb24dc2628a388803210c138827f08022b92598c6470535100e598840328892cc659984151661174e2598bec89c3138442a411b8ba60d1c2c0861f2096411a014c029023630ea603c16110a305740104497892e21425dec5870f052e6617282fb16c92e1e17f9082951b02f4059842490230b7c4084069a81e01a2545ca8d082a100c45f940f15152a3655288c10802503c546424b849605848aa4b418b0e4e4257dc72f2289013e24884d509ae0adc0018e468097013c02581bc959f041c31a8c2e951f11ec9de4a1ba486286c8e04473893a04e4094445d80620d1222dca8f08b63aa42398e8e88b7116c22e8e96951f3a8c7574a07810a06f24e0c1c505da49724d9c3a7074a17942734875837a29d41a2487181b2034c0dd81bc8007000c63c486b80063872433c0031bc5215e001885690bf000c9f7482b800651023f1c00328a51f7e00194568f6f000ca1147a9800650da142c00305091e160018c448ef3000c9e44079800601e23b6c00327d91d9600193e68ec7000c9e6474580063b8a38bc00321451c4600193f68e0f000c63346ff8006332a376c0032371191e001916a8c3b000c43a45f9800646ca2bcc00310e1151e0018a068a8b000c5c3454380061bb22a0c003210d1196001886a885f000c2fc43ab8006219a1a2c00320690c3e0018ff6856f000c38b41bd800606f2145c1c5064e5044875421780064fb483e41f183e2085c54884af151d085e25d938c83e3253c4a884a312a907ae563869a8377000c0bd9034836f000c63c8366801746b4626400584a609aa001c0030702000c1b780030ef200142a3903f001634ba0d8c335250d002e2a08547083d000e00280030a8a151c91c8d0f001606a625584c512e9054e2b685670b9102a64d98329131d00fe30f861c804f15b432e400b800615042a2854716620d5c5a040059a2600146169433183e0e246874005870e1f8a001c1b7000a30a400580030c8e4954668400380161bfc0db800319a239642c88c0f004e30b41c58cbe804f1bfc0db822d03ce32fc0068fa106e63302001c00b0dfe310c38381b10a86151c05481530642000c623822d0b16079c013800d001e004401b8fa1053a496469c857118de353c6288cb5186a34ac1a2803f075603cc0b58d311a8a1d1441540038e0e06c40a983210152002c0dd8003005205ac0d486ff188608ac72c923f196a34ac86987a91abd06ee61687070362054c190800b0dfe151c0dd822b1cb200cc872923f18a2350c2bc85651abe3234727830e83771c1c0d881530642002c0d4cc2d0352308c61a41a98dfe1c440dd85410a8a18ac2c8846482a702a400586ff188606a40d88253031207ac616800302a6396421781bb0dfe06a472c825301c2000c616925b03e230946108075042e025c3a587b3183615fc57d42178772306a0f8c85f03d206ec388826d000605ac0658e4282a7496c37f8c43184630d4115923f21a6357c30a815283d7002c37f8c47045a162c0f3800d1f423e8c37f8693060d02a600586ff1886001461485410a8a33f462f8d0b069203cc3b18253187e02a43498f090dc233cc68383d1091902a63b18253187e496c67c80750dfe310c62f800b1a16396460b8025036e02a415b87850f1606ec2a281a9185a217c3db828b042e076c0f5873b04ba1db40f8913101c2246a3b1c00b1a16164431586ff0e221c1c0dd85410a8a06c41908465a4b20d6414c801104de079c17f8bee8017270400182b308ca30fc1298c9f03ba150c2a286ff18862b3c92089c100060acc2328c3f19fa03cc30f8349185a15f43db8b990eca1d8c60b80250516002c03b8d2319f11d8e37f89c100060acc616822b21ca33cc2b1837124d233d2232c5430a8a1bfc6218acf2482270400182b319fa1194079861f069230b42be87b700522ef464f81dd00e62e643ef87630f561cec1458c17045648fc67983431a0d2e662a185470baa175c5cc8d06977b270400182b319e6150c2a286ff18862b3c92089c100060acc92d8cf919fa30b42be8afb07721eb43f58bbd182e08ac91f926d1a0d2ef64e0838b18592b3e0db8cbb0566315a4e0c58b0dfe08b40f3800d1f42311c4e082b3177a) (ReplayFast.packedGroup 6 0x31962fe8c6494a309e45284f2186f60e1c790524b9dbe1562921c72d18c948f63988696a3d31cb43734d31867634c28edd1fb14ad273e4208d16874f4c0c1d383a50d7632fa218d1e904fe273a1fdc843086209fc1fd9394a17742ec403513da606349415b50f18a42064286bc24323b5409e0de826106993cc6044825a8e6f409c17c87369dbf15ac2b285c894e73cc453941f183e23b7a7b3cbc104fe2a1a5f4c5f52211267e86b90f1133d07c622881f104fe26de5f489b713852fa62548be89e6312dc25f89c304fe255276fd27f1d8709fc0f84ae5a72e4e0a538ca410b7a277252bcca7282e48824a6ca7104723c547618f671dbe253412f835714ad29c6572913d1e2925364a682e514e1216642c854094e73cc4539523b84fe2eea911c58f0bf6430e39690c2946f28441948a36a42f069c0c452158ada113a1f9c88307e54846439826ca3d3273c13889eea3b708042bb51d3999627f2268c57109a141e624584870a2e113a638c70b05b12e862289078973b2e845ce8bab0952267a3dcc77f0f7231c28e1c68b105632128a7c1a3031103a615480e88d9f0cdc367514d8d5e45325dcc50b177138de27e8e369933159464c483b8ae220ea125c0bb049539be0f48e6ea29b1c0ca2d4f4788a250e279bc94b05da298a5efcbb717be28c2757ceaf07863cda757cf3d075a3d1a14ac15d0529119e2338eae99b7336c8a743c1878245328dcd23524813abe2368eae8f331e64541475f83821d7a870d0e120d9447643790a49f673ecc17682eb12a93ece4bb82f714cd343e88e800d1c952ffe43282d488bf117c6878fb2878f311c07143c197fe0f041e38f2ca36740c47ea51b183fa27f28d6cccb05ad46a617782ed136146461be8f20a31b4a8c26292a497ff3d1c79283cd1e850f2681a8bff0792383a8c5c76d09393f467e889a2961b09141914985961a25dc16e8984961b0b941768b0ca2d72f7c522850f146145862d0859f264d3ce61db8f38a2ab3c7478a83c31e1d0a5614a8320a29b3d3479483c31e85451608181bc90a7214c01147998f322a22539ca73129d44f61088ec29e630bdc171898086eb0dd4792836f1e6144ee0ae8d38a26b18ac9f24c239846079a898cf1b043a36ca2b0c03d0b2e1582891cdb507a237027a2cf1b1b660e2c78745d18ba23d125ffd0351e51285650a8bff06622c6a50acbff14292f7e288851517bd446e0e583332219128614b84a10531443638f914ca1ef1bac71e852c947324ec2598a38a1e312cc5d54295848e0a5418f50e990c612726f7c253213e4f926b6cdef1ada0edc6ba4def87a20ee46f750c9810a0942685d0c91a1643a422d4bb78a9246a48784485890a17e45db485990b2122a87ac5f90fc543c668e85050a0e28aa86bc4ab098a266a869c66f2735313e627921ea1a30bec95a50cf81be035c0de47c18f820ada861cac71d1e1b5415b4087810e0e92104c04b041143061d88dd2a15f434424550a38eca484a84ec7050dd138867be8e2107a23d6270dc3c30796386a848cdcb06f637121bac38106ea3c82737c0711cdd421e6489086a117219c6af5087a38247541b147718ee2394283fc2910601063e0c78191006229d283ec1ab0116219283dc4f10a16276a7e2c5091f8941e62258806a0e30c840ae8b31063941b619d8865004206f408182d8a0bf058ca05481f903e1a5a539c2e514e5416e54f84ff13b93f1628a89dc8f973f149cf83750f9535261c083871a91412e17582f90159411e33b85aea06b4e847a183c51c2928fe19c81bc89df34fc372439189de28fa1c1d37b07060e441c28f2a870736d41c18dbea05f0c3c2fc848699f733ec5d24efb874e38aa70fcefb1c3d3fe66228ff90ec53bee1df8efaa0573d846e6838b1f1140a671e8534a03f313c728501d928a0bbc4ac4aaf94da256c17a8aae90b32164243501b9eca25027fbcd3f20913f464d2898d181225fa7e3c8791a953e8606c8fa09f83332c16a42cd83660b341364fb192aa12ac4a84dd9828611e423b8dd89bf7050c6fd84751bbd387670e8b4c9f5b332c16c4fa38cf63f5257fc865060110f621e853092cb1bfc836476b92ca1dac57f4fa181a60c3c4304f35a55e24ac08c895c9d5f336c7574f098eca1db42434ee38e62437a754c70b0dfa1a6a751c6b90d7a1ed274ec5a127e1390e3818e4286e73cb46e083731e693a3e56386969c8f43d434c86710419390e2f58cca9c774a549404e1d9386044c5204e0990c606f2702c6bf2385379e2c8869c828300540a0475f82261d7a6f1d03d2229353e6a78b309b4b069c0dc80e09b474a6ca1c89ae9ad71d9484b4d5f80060da203ccd3900f2059a0c5c1d30315353e16782cb046535164d987f69a8700e49874d3981ba03540de4d3199960ada5f5c01517d52e865ce8ba09a5f15b485d4d2b8e5a1c42691c26105b11e664ea879914ed344e4ad84c51551082e737820a8933413c24c4d0f88ea116a685c45b08f24322683c5db0d7215da5f5c00d17d51f063e086770aed237644582e511b933f615880ac99f32424448883511e533d619e886720f133ce210866299e317e485d4cefa6ae3a72670ce031c120edc7024cdb88de11c42358fb899af219c1b34cd199a23a4c6c483731d313346668838b06e23602668cd7f06fe3a22665c6790cea15da660c60f0c16)))) (q (q (ReplayFast.packedGroup 6 0x35845c7843307163aac0b58e549873005c61c4b8f9b923d741c58f828a2746f4556445788ae144c2888a8888af278c28789d488a7114c22b4b8986660c945c44b8b864a2e2a4a6c94d06660c945c74631a46a322c318445788ae3ee422a8fe88c630c7418d863124e9264e4c98e829f6f3ed472a83b91fa52d463ff8b509a3b291427c8a3a97bf2f7c68e4f97991648d440b44df820a137a752cea505324b6c42f4ea5864241c40d692db1f6d37a632786d510ce345a6a4c7030e161c3c3e04d319a92008a51fca3f05350c5e044831704a129f61dc83d11fad2986530832713a11ade53e90e71d4a1184749437f9bd23f247cb837f1f7913ae35b84ea96d734c417782dd16d53d5e541943d14fd3a1e1e183b11ead06e60d681b9211539865db945d177d359e8c88f18819736cc0658e0c9a6302b41738b0a98c7318c15882a51cc1318e74382a31e05151e2a3914f13612c8643486e4819b318c06680d11acd281e10c82111b2102060408a069363151c698471593620bbc4b9448f8e2a23721dec36306ca15ac5904397891e0e5c1de44bd897e12f44d14e318cda38c2060c0c106d13d3e7a78f530d923d327bec5e120cd015609e80549ed73d647b583b71ef946de1e891b6a25f02248ed4597830e44ba02ac0c100a9046e2cb811a891f3cac2478db4a36f00ac8db507d8baa46da79cc2d305a2332c0d985dd20f938660d9907c87a70f4c70c83cf07a23d3270cce19079a385272fc2a90566397a4c2c98524fe0f3479c4f2d8e0616ba67dc11f02f6000c01049859e5a3d341da8f3c930726140d484c509560b744c144b999f64adc25d84b913454c1632786570aed4be6052809f13f94af695e8f2b072636d295ec38725670e246df527f9e520eec79143d39e5a3ca41e98e0ea47f1e04171518b869a0b8a74ec0a724f1301674e8577180a462a3b6c76d088d464678783cd1e39453e123857694e729cc8c88db4a06b00dc7254947823e21ea21cc439090d0b8e1718946a03702b425c84c112ed3abe7578f2d27463c927f9d3251eca131c50c4f659eca406c19389948097005c0254a5f9b7605147364947928e297a7edc9a1080f224420389969f9741e496d8216892b12546784c91a7e632427dbcde7053537461c98dd0892f125c1fa485790ae2c6a7d8c6ff0aed324690f8363192216a416b4db78c2236da718c66f06d136de061826e9a63458c2bb4a999f6213142598a9899df0adc433867c99b7005400b93990005012e00a816700952e0e66582d28bcf178c2f3842e92db0c3c7fa494785da251a171c2eb05ee0b8c4b64b1b8d1e1a2423287651dd129ce1c4836f1b6d28de6f3829c87930f2481a8f2493cf28c41938b82872313ec2828390929b2c6c1948b5090070c941998b7e81eb0f147b040ab9fe603d423580aa88cf119c66d474990061d244a649cf946e0cd41938b88929b279c7db83cb1c6124361fe8413121921c641585588ea71d4c01040b19fb63bac7e580b11e151d865d3833316451c4e08c81171265117e22f89f9066a2cba2a2c9cf0b4a430a22fc3310ec110ce2198e3102de380a219c17102d63a421bac6db0daa34c20edc61126b901ae0d5914e80d3117c017806d257a10cc06280db00920114035833d06761c0438983390e1201a412c825301461d3c011835115ca0fec1ba92272886076c4a686530dc90fee902806b88be4af4022806d005e21c403543758b9a1f3c1bb41f188122d32035ccef08be01b406d944300da33bc91f815308be4af40248045244e028c06c854501a6036c017843300d607c41a6837514e6498c2c483fa83e301b4677923f02a6117c95e8049008a489c06c854500d61a4c0f8926389164acc243523f88be4af4024806d01b61f2a8a2c6fd17d50fee1f992110862250c3a78a4d05da044c1fd8e6ca1fb058c27550e58d6e139a870c33b1bce4572721c70b1c8538462b190fc9287250c13f827112cd379e07f91449a170c3c094445f988e117c6f3845f00da38441804477998239f222fd01d060e4264790445b9a16116c23b845e901b1b54737880ca1a31cc4397865a95831cc4560500f860e0c0439886710d2d25264a48954928f0b744a346998e1e1c0434c4f3382b649fa708c06b2286498c019923f21ca10cc7084949929224a2708c8650ace4382526d0d114990d2e807834b1e660ed4708527f8a3e062a677c3070b9a426480e8f20929325144a4875912b533866708cef077e0f4474549b7936e49fa97ac2010e414b9e17592e6a5df17841d144e189c243d2870c0df01ae0cec33890e1219e0a7418a825aa5cf0bdc4b8484f82a2213a960d2a916494ad6809862b147f040c07f8a3f05312a1e9bb8a850b722a1a959c4d7089d4abe2f083a8a55b26845d684b517814aae28d91d69073072c41c52a593524122951d29b135d434613f90d0a52b1cb434c528192e60bdc5324de78066392c6f390e4a137426c245526f8cbe179696d87648bc317842f2429385260b62274d22f09d149b66428e2ea1a309c455d4831a47231cc3068830a0972484274501da096434480e420b8e22082a934c84110e6430a693c0fd1a4d498e84c80331c961f2a930c0fb26e110f621e8486a4b7179c2f18cbe9073044c41c52558a52120a927c33b0ce220aa8e1c69123853cce8078e0e9e433c84795836f1e65) (ReplayFast.packedGroup 6 0x40c85b501b83ea487a59cd01b167120fe41f915390e609aa2a1c1e900e2150a7b2cf65015944ee59783291629352637d8d488d0f1a1c8f2463b8c76230a84ac12300362ffa343c6850d0e3f92843cd07064126c68748863136141ee23088ce98c7318c97b500585360a5414c4ff392120a0c5e04fe983fa0b5a7a8cf5115e53d9617d895c9c932cac14188e09373379c14b4569a61a26e2203c569080d06e60d281b882af055c0454de9a4ce13c42858a009247242c1418bc2922710a472443fd87fa104c1ff8bca87fb248c1fe8912924b401401046ab8d5624945564b1993fe2c6267dd1b3060932a60fb939c90f707dc43d4231846201a2640c23918f930ee504916c92230904430440d88160fe42068910903344dc40c4ab986720a5a0b1c16309d528e6120939e903320643f249b18df60e3a0c4c7a903110fee11583fa932b48dc640425784ae01a4115825692cb089403446ed8db637a2241c3392275095e241825725c110ce9ad823884af095c241843312ca028c37683390472214a4b2c2570866120c6d286ec8867096412b84330d1a1a54241858714723694116937d1cfa1f7c86f8843047a250c4b284bb15c906a60d48ab88867120c12b8587147217342e285a10b3e10cc04e80a101ba035467d83048a8b09e455b4433a632161c2e2859f1b4a1f7c21984a58e5e437a219c5870b8a167c85285a123890ebe6548e5084af096412b84831b4a3f642c78255075e10cc39892310bfe45bc41589b10cde26ac11c8fc7015302a425984bf17122cda054c0a9132a1292219c3af04aa163c2418fd90bfe107c8b180b91a964f221d7c2550b1e120c7ec8da504ae42dc5d0843303ae1f6c0708545135632d41d785278a4e402a1d7c06f142e33440b583af1cd515162fd85448867163c12b85fb158e120c12a8ba11b4a107c05c8d4b187649243a78a4d108610c44a1850b022610cc83d8cd09877120c12b8255174230ec20f4e6b84f227925d0c0b716ae456a423cb4f18fd095e12c830704ae211c02084831fb226ac1828ba1199e20547e382390b1e378612a9164974326ac2418fd91b4a09542c792311742075c20e81b697431ccc7ec9231083e26c405c8d4b1fe5211e12c848303363f649bd88471fe626aa423d12b047e454a12bc25709060c14667934d104a205212bc30704aa17ec12b9387135630ac12c85fb0bfa120c1828ccb06ea1f7c66590a51fb242dca10821f261e4e3450b82d91fd22e845cb42578bf617f424180b7264e095c8ad8847226d28e61138c9286e337846f683711ba5152e72890868907152c241822d14711d6e44484c5123d120e2a584830b0e324c9be93710c45120e116854a889f120c3ad844e94333d942648a188a97060c2a586230a964ee484a93bb1cd6476444484bf119d2bde9198af6a12b152c2108e6b187730ac61d92229cd7152c5234b4f96ae491a2a5c1832772152c5a7833d1cd6403a65dd3c5017e030c1b24b4f867a17f42fd92688a974ee49e693c1067a13442108b57226e18440618257047e07d443b8b4f212a152c182873119754f369dc93c1279a1082896c80b225a4e7a9e6cb57279708fc9e4c23913554f0619e85fd0bf61cbc21091370c22030c0fc887710d230a437387c10a32152a768cdf904263b42923d32727e6158c92353bb93e626aa9dcc427030541b60d3855499f722c48364bf7830233ea4dccbbf09fe2fda3b5c76b1372130c4b4475390f21d4a8d5c0d523554e8e817807892cb122c9f5941f12c94e8636a86db0ef11d6e3ad848aa2e745cc910539f907e099a9cec26310f5367e10a821d1b3d4e6699391c0888f111c4035397935e0a0c44a538d8916120c9c1c0fd215127ce4f9835c981f303c40a4e8f8e623a3a9bdc1d727254dde5ab910904d610840d293a8a6eb07540c65371a26e39f421048198bea20629b3cb57194e1f1a934d269060d3f1e7ec8fc71aad2d361418b4c928f04844a348c5918a2cea9b2c09f26bb0294010535b806a1a8401d80f9063539ae26892311cd6412a9abc6a1268f3b6c07b80f91a712e5e13c8b96a54b179432e484783d201c44234c3ba54a0102528d115206231fa423d269187509c6218832714a2211c1388ad294a309fc5284acd956e0c9456649d3864a274a99dce791d0a0e2c6be5331875e285a993cb5727e6202c9dc8266a64b00e487c921ca63f00e45a446318af608e4318845aa61f332c93f52b78a52064293fd245215203dc16c4fada45e3eb41824c3584ce06b40d98c34a4eb06b4935c1a503110a4ea348292a4ab49ac4674fc7823e04847e3521d84d2202c133870b0e0a20fc07d9330a3b733048e1c83f04d546f67f486448527202c13381b3052620fa8cac8172156495401d4df389662eba0c1c1831be60e1c1c98dd49be7060c7d383891be5464616482cb1caa21540de4e6ba38646524cac3250666265251ccb410cc524de51c84c5095624da05ec0bd1cd5453e4159387056d439e14890e2a0f74e1c3ef505ba0f6416a17ec6fb05f9422e9a38420a08f0d6c82349759cde345a252c4a5097e25d2615c02307120e1c615438f9a9212720c1c38f07020e346ed417d830605f40de4fe99ca23e5c8184fd7801e48727e4c59f0fbd3ee604588629d074524810863323452ae655c8279169939560de8319146d358643282d88867)) (q (ReplayFast.packedGroup 6 0x39f4220921080772cd411e803b0376038a21cc1d70aad06ee12b803b214a3f6459a821f0072078c0dd806f1692074c6188439060906ee7e390a9248a2e9422790910375113e12d80fd1f8e44bc21690a51fb2107c182913705b239445458675089d2e9612d9245214a0c148ea930f15b2091c9e447078e0e4d3c0598e0c837749fc182409b9c860b6201dcb350146026c10f81e304a64c940dd803500760c147288bee837742c418286fb24fd026e59a803501aa03749ab81bb037a026c5d24ad98e5e2c8251eca3d15b22b8425a895e95b328f456c4ba590ca0c1259ac22d036d28f613c92ac937b2e9426489988feb075c05c841d01cd1dbe5ee8a3d1fa907c63b7840b03e11dbe59484151655169688783e98b4a0fa23a0c2c7147d11d67dc87f5218110e680f8814836f06dc12c843908ea06dc05182530e8223bc3b7823920d11dbe91a83210df2122c85885308e831bac291851d0dd6094c47790b725ee1b0c10f87d7013a028c96c820f1f6e41a450b933f1d3e26f405c876f1a4a314437283050df60aec16c8817070a3b3c1c5803d1fca3f8c6758fdd03da1d0469e49bda0ea3d0c1c58fe51dda3f8c7e683b71cd510e60db80d50ba2094c04e80a3137a11d401b821f135608e491a8b350916107406e80d50a9a40bc7e5843927ae218c18280411a72394433d8e5510a92cd691a80a326c526f60db809d08ea00dc59a89bd1dde0c1259ac1b704a611d43758523043e42dc35a815d18a221bc18290e724c6015602a841e937b1bac294851d01ba035443293a288eb06dc23a89bd11de32f4375825318ca2cd24dec475036e26f405182530a6648d411c8b359ffe368c99d49bd843e11d40db80a3166a4bdc73e90290e5a4d4a23ac1b7137a1bac06a821f0146094c2e88631171e031499d8ec108ea497c951902b0d8a18547c549bd836e26f405182530a6648d49e449bda5ee06dc06e80d5006e087c0f1809d137a107439786e51e5a1c0c9d686af0d6a31e41828a3705b126f60db82530146087c814872d237a0c120dbc257036d046e7c18f871d8a3e147b7811b1f0110f618f8703275a26f208dc615023506de0db848b036e3f1c10f81e303c2096c4d1843d25224dec97a845f135510f612d843d1347426c653443d890e13b47e380e307ee0b6c4d1843d21263d6c97a845f264d268e24380e325ee39f497a8add1bd2107c4cf81a507ea183424884c3098a11944d152f5a5ea4cbc998cd6d028a3382993d28715b9452e33d8bee836f3f646ab81b6996b452c5ed41b784ae087c99390491cfa038c7ec81e304b64cc40eb841d1d1e15ac12381b719694cc69d68c510a6a119c2bd89aaa64f2f740eb80e1043e078443c881526120c1233ec4910b5218b433e5029a05214b2925c5cd1dbe161c9be924b158e1f7a986c5cb24254bde37e87050dc94bd61748ff105663382976c63d266d4b8635a92df8e5e1b9294ed29d0d393ba677486d7085d49a6433836886d739448ea836a9ba7328c9094a8ba82e2a2c2754d6d9ada374a7a1d33108053c2e7858f43054202c27dbc0c51d62285c76045d1843e094c1334395a74e1742178cfb7072a0bc25dcc6e11771499e35a8c509cd717542fb4cb599a226ac1bf8cb502d6285c1598e6a8a8b151459d5249a70a4eda677c6d50db633ba923c6dd0dae2152919c0530041488e98992de804f158c01351e990d247a2820ccbb26cd0aae1558f8a9d833b047b0503981d236ba76ecdfd04263b4a59ec701167917de2c085f7208240e2760cf5f1b863b042b08edca3eb060c9048662a3cb153439951b3a8863ff2043c4db010d29f653e83bf1f3d46be11c8ff0889f14c4227511ba7a6424637d870323021204372426fa22a09bc6db93449fe3387c7f84fcb9f96121a42cc69310b137a684880e294f30a2c53c4b459bd22d12848d30101c13da6848839306fa3da25a2ca03168a13fc59450c189fe2fca084c86f01c102f60d9810901793b3e7678ecc9fc3061c76d4f639ec63bdc1558e789c37094c13440f59c3603d26bac3c31ae93cb63728f2d1641389e8608ddc81eb03d47134fc582762c7a775cfc51ebd3b467bc8fe11fbe3c2c0748eea9b333b4410e82151b313f167de8f051dce03a47dd4e9b879a0edc74d4dd39bba374c1df8d688877006c21d90e88933333c24c4b3183ea44da55ccab9166113964d984e499eb33d41364b51a0ae1bf44a347ef8fde2d425bbd0471db52d2e00d829504a1186630c91f0948b2684448c28311211ffe35386a516ed1fbe3f787ff09e22d2a51dcfc52236278a2b4cdcb04263b1a005c5690016289452284fd147510f621e853490a30c6c3be8850927f24ec8d7893ea237142c5545047823e150a7fcca531e3d0fce2fd8c2c8107020c1f94fb98fea2902492c28f124925d632786d50db625d2632c06f0c612ee62fd86df18c915861098560837706bc0dd4995888626522b4cbb90ad120be0ad882e9c03183c97a4dfb8e5e4bb2306c60d208d0c5e2f483169a9f1bec6a74c1f8c56307a03cc0dd00f1308e8fa8c228ac318542b04dd98d323fe268ecdd91bf506ee0d081ba945f0bb488d44ef8e5a13ba1c8ca2f07223472683cd07234505c60d581b31f7105be0b6817102de3802706c121023e00820b6ce671e3205b47064d839c320b520a4c1470292360a8b2c29b0532) (q (ReplayFast.packedGroup 6 0xe2478347a3845a392a322c22b007514862908dff070e377a290c38907263ef225cc33506662742246cd9f1da9071e353832f038d0e56957801b0fc50dd60688906817b34041d440bb957a19740c9862921d1029687783750146109c07f80a521a60dd41ca80bb008e43bc05e83c1202e2dba05ed0ef0a52148425c8abd20ce3aba052c0bb008e03fc877848d230214a40529017136d029687783750146108c24686fb0e160e548778047230214a4322865106ea05fc33687030c4a34ac80280bb014a41ac54781870e1e03fc05e8c43092e160e1ef8f20891b03fc877939b1fa90dd61ca80bb008e03fc877837523020f4c80881912736160c23f849d0919160e322849d007247fa1bac0bb008e03fc87785290b064e6c33783751739160e1ca86dd0a4214a405d804721de191425c93a524f24ccc42487a2872b02ec02380ff21de4ec437590631ede4a543228b3909720e541ba80a5013e061c874904f152901d603a858322fe45a254acc630e2b397c99a8e76872b507432240bb808e03fc1ca8b110e5a51bc1ca8b110e2a1ac439680470dd20b8c05d8987152a096c5fa8b91067e3fc25c8c27915852a56051856892d3094c2f54715808e0e545888651276603fc38a40bb8c96194443b80bb10e64ecc396906b01fe346420d871583264e6a20dc6b122810e5602383950a524ec432b91810ca64074634841b03fa21a43748715014a027c8238bff24a20082406cf6505de0bb44b44715808e14a48c092b72022048416a89252329106e97c901105ad0fd633892f920220d321cac0ff276a43bc5ee43778e2a46a417d80ac86eb49e45fa825a808f03fc877825706ea0e54023842703a6028c030818f0a522ee45ee404787ea0e541ba80ff0bf617f40f0903b04ae019c0218049008e474c12a918f0ad20dda1fad0ef072a0fd41ba80ff04ae17ec05188b9227e018485994211aae02cc8118bb918421a1c98d43f587ee3ff48858c74872b01a41bac25921de0dd42138c7501fe095c2fe8255083620341ca83f521020642406d39918a5106e12a82570bf617f4119841b0706314c6368b4f1ea22e4220dc72d101a490a1fad0ef01fe095c2948bb915290dd687781d3014637a20c6c873267103fe73f83f501fe06343758375030e028c66f8f6f25ee4ec4111822d04a64be41348b1106ba0fbc61b841b2596233a73fc0ff031a1bac1ba80a321690dd61fa80ff031a0dd466fc72d0b82170c5904cc5988e4d3a1bac3f501fe063437590ef06ea42d42c5822f0b8a168433148559ac20c123dbcf0b1ef1118661b835c831b162407f83f521de063439685c10d261a247a088690dd21edc0518185216a31d4111822f19324be423086530c9610bc4d4883d0cc51ede0c6872d01fe16241fa85c110d21ba47a090ef06ea42d463a869304b6179c121833b08c315a466f437583a611820c6c5890b8a16842cf90ef031a0dd480891c486eb14a46e9418da1de027c052858922c2171207fc3f521de17f42fd80ff0dc21b6c36a8e7f084e31d412b8f4124524c643bc859f0f6e0dd442a81a7067201c466f818d215633147a4c2bd11913d0632587b49cff028c623900b269d03fe87780ff03a6028c230cc471bd103fe1fa81e121de31d421385fb0bfa0fd412b80ff0b8247a42948f811de64afc111825508c23c941f78f491e82487483d4461867e3dfc7ac8f770562118473f921d119d3e062fe83f504b2088c12a835d04ce487493a40ff84b2095c8778c75084e17ec2fe83f524524c64651859f0b463e0412a918506ba3bcc14e80ff235a0a627c0c5fd067a21dc3ef900a9edf1beca3643f5a06a162c1fa85290b9a194c9d882fd04ae477a756c32522b10fd662390511c96003c756939107e93ab67568f4b835e485a756d30d0d12064436b86dd0dc20adc37f938f1a7d0fd62e6872d07ea1c0c385870f0cda0fcc37243f5a4ea43c4877872d0d36095c90292f7255e0fd420f86629d371b7436b87651f61111e9478446984b009c2c88c249d231bac37480270b2221a2745cead1d363a441dd8e8a9e872dcc1928b229e2f0c1445883068e2f00bc06d8716892f06cc24b4495892a06f240fcf170076207c1834f17867648041824f138d3a2f72787d191147d30e62b38563187230ba1a4d04f23c2461a01fc349007d1ce67898f171e321ce47874f37a59e39421d7d2b9075d3cb60c3896c9c5349946b6837d07123e3c1df8e289ddb135487a4edd8cde0adc60293aa9d9f10842a94229845244da762c06100d13b0603480e29bcb01a40734d43830e4d5a675d0ef21b132f623e91fe98f30b4c315857698cb4b9c79b4c31a47e4072561cac305ca257a29bc1d10a6d2e969ac84c926592cd617282ed16111b4638f86d095373ea47cc83bb1f492a2e1e694648ed7406479484551e951c1e37e909c8ceb161c61692288ad31d1c1ae45578a2e10dc71185550e064a622a5c2b70596217a293c225226d113e1c383891bc9026604c8edc888315a410e82151b2110f654d876b04ea2ff2054d1c10a9500ee12b8b35047a060c22081d3014637a459a844101463f648528707269e00ec17f9401043e149c6a1843d015226aa220cb3500764d5c220821f04b6491489790a900de4eb488d908f2719110601d8b3500de075c39887db0d2e4eb433681e321520a549e441bb816e) (ReplayFast.packedGroup 6 0x214e1e18a8a8877004421d47098e12214a30ec1a70c391c3e397870e95ab1c2c6d844978e16125a564c2ff00d12b160b08b0c95872ea47d64839866e20e2536c589163528f63858d4e9433162460f48f5867241c2270c1a109c1215e19e902690a718cc72a4803834e4d5a3e6c58910ad1dae401913a8ec3075c57d474783ae1ce628b93c28e0343bc380470f8d6631da380c1d3014602941158de88d9322e47ec46c584be3aea041c3a901060e8a25cc03b060105be25c8a6d0662278a0b6d0070aee07f414d416b82de05b470a816b1ce1186605b92108a8702dc43b449b893a126c2d4836688a71ca438f8bc28867114485d43758c2e0dd220dc3df1a990c0e1818d8b07123a5a1fac25d14a10c0e6238eb3070e3a5a137c587263217147e49230808723d463d8043008a310a132cb1104723c52104d1151b6e4efc137417b8fde3b4204dc43b0e061c2c2f58d4880fb0c0c04d812b02f608ac10f823d03c6094c12c85d116ae4c94134807d034a165c383865b2786108c0c1409b825605ec10f81e304a6096401a83030ba22d5c9928293101609a403e83f5035a120480a864d20ca322404d41878c16106a0bdc25306062d5c12c803504123b6c0c3817b013e029449183f523fe09944d9833f053d0fd60c08187006a411c8c1939e84cb027c0c0817b030e069c01a91ff0d8a342a104c30304123b6c01a920304a61b0c5ab8259030e05ec04f84e5136609944c28433208e0fd2219d39f023e0fd639c876b0ec10996095825321061b0c5888265219608bc8a3826884cb04ac12990831622061c5ab826504661a3c5a7908b0cc50996095825321062c440c0803524062d5c0d381e922ea07e482385431a164f9413287cd0e624a7c21188330f950826361812b04a60c0c0f18259006a487411182090866061c19f8f068413420c5ab8edb030e3c1c4c384211ffd04ae883825902563b6c0c386eb06020b8c78386aa8257501c2b1910704a6096401a83f508a6407430c82090256411c92290948413069c01a87031ede0b3c18e8edb030e05ec0c0809f208e3c1c85f82091a1647fc68c87390d8a200c597461987ea094c30c870b04d20c0a30cd2f924fd114e1fa9051220e1a72095c035169204ac5ff43f587ea2ddc1fa83070ce2094c01a927f030e06048c1939f06050fd6883803500de47fc0c384530ae90a8615082af10910c0e18183f50c4603ec12981a7006a42a45a4809f1d062fdc17f84991c2d0fd618180fb06ba094c12c90a9014a061c741854307ea01ec7a886eb1e0e2bda23ed1810e0e1192181c3031db5026e854830501ee026a181c62304b23f8430c8303043e027c444847d060a475c48f86c90976233a364d1d7123e06cc0d3803517ee489c8fc447d8c46394499543038366027c0bd835d006a029457b847d24061a6418186c5930a0f041f189b28c33027c0c0817b1fc20d740d38035061e06f401085790276014409e8569123618640528af7066636cc1be8f108d3340341418b2c8c33222478b91d7095e247a23ecf0706071d1c11d8f50836b3aa4a38869d0bd62b1c31b87b4834f0cf438781b510a618640d386990d8a1b2423e8303093a385a364c70906720cf412c92df15ee233c11c835d0c823422362c1a700de1864429870904b24b7c34c9101034e008c0da83390e021c3c19e8517060649f424e90751432341467b83b714791a665ce8618834f069c30c8701030e155230cc61910a606d4387833d220212745f78303a3fa480411683028b0b0af42c24619811a03ac42987090e020cf4373861915ee09641ae86991aaa33241548cfe8d330ccc68486c51a091866129808d01d6214c19d861915861b2416d869916211b2601186c9199a32dc1c5830304563032364c0230e121c043738ac9158a1b243658ced04ae3572564cd0319a60e2c181822b18292b1619e8ac519660aa40484ac580e20ce419e8ac495871864129808d01d6214c038870906721c0419e823d0dce2b0c6768cd3193632dc3648ac584be0c2c56a4ac384a601c456282bd1586097c19f8c9c958b0cf44248cb90d920abc0484ac386760cf45648ac50a122b0a30cc253011a03ac011885300e20ce419e8cab1992097c30c823d19c633fc1508ab386162aca30cc33b1aa20e2c613806901b608ac6a38ce30d3218625cec70120d9214e8838b9d045a311c4298b3d80460cec19e83890ad23042429d107045a311c12c825306722e44051848110a62cf411c4b9d985639645ce80db1a612e76011833b067a482c1c38b9d19cd3c2e19d833d0ad2334a783cf4f1e3e3c643628f1c9e070904131870b03c227f277acd6105b2028485241bb8022005c0dd42e7815a0b9c5894ed58b1a4e8273fc1d71dda437a73bc4990895379605b8de489e713cc55484fd150513ce27884f29cbf0564741831a9c4332ec8d04dff80760c1a323c6471e1d377e8a390c29b97301c85b49d19b964ac44e84dcb82264b8a07ac0f51c4105060a080809b631bec1658ab88fa310dc28b91e08d531aa43e84d9fa262086c10c8dca9aaf1cb487b4d0f9a02283c19289f89a030c9c1988b14986f1f2c6a6818289d713ac0d6826d227243225fac2cd21892e7657993c706b92e4603780a3014a412c12d4b6f8ce24a5259cd115207a211a424cf0310920cfc77a4a8f8446343a424c3fb1b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16062708f588aa7154c270457d822207ec19d4553847a39640c144e1867e3c921dac8531f9e0ed47ef4181804600d42c7807d005a04a40378181061d134e269837d06de370a269cf5507123712267c153099b48443114439a22a4aa491943e18aee094435c8b4a867b39e419e83871d090ec699983e10a32107a19ec33d188e35f219ec3891cf105ee089817a81230cfc22f93110472024419a892d07624c1c05b8cb1047e1aa4125826b04ce28045ab82870e0a07a44fd8321003a0efc3c882bf06790efe05b823f04ce16cc0fa80a100d23f621d8c27926210246988823904fe02440b78395816e08fc135870506150cf619e8331066a2c4a19ec9f506662832079c23f225900a628086a502a207143d2879f0eba1e6c3f9817502ee444c26786d10e3203cc014433b848e09148e94339847e0c6c0d686a8861708fc125832102ba0784168802084cb008c185823904ca1bf4385887104b50c2e11c9035006e0586011870504ca0c840b0815d03420c7437e870b00420b44752822d18d10b460fb939e84cb08fc12390ec836b1a4c99e417b85da399a058c0370615026e005845f1ef100b601b887901f606b405b8253063602c4168833901a602e406a80b3014601bc04d9443216210e437d823917fe09945888ed71e3a185c01686c51575026e22880fb04a60c6c07e8037080629340f1817b149a100c04d90750a3a08e46e383891eb1026e0da809b17dd05ee37584e502f50ce601b887901fa03ec05c80d5016606940d680a304a601bc2408553136613945a284030f6d02c6168803710f203f407d80d30172035405981a5035a1e8c12983392436028c2a989b309ca2d1420180b1171d0ce6011803710f203ec06980d50166069401d81e70ac62c341808dff0ce23bd2168c03705a20c2e3d180d301aa060a168c253006e21e407e80b501a602e406a80b3035a0b442c88b91090226cc04d91f485a302dc01b887901f6034c05c80d501663bcc016830b05a208ca185c0b70e9e079c61885651d7a3aba168c0d501a602dc129803710f203ec0d6831b014606cc05980b91de600b4168830b0b1646cc2e2430b8ac615ac8408ebd046616842e08b111d5e343c1bc402d805a0c2c5ff8c7f18a50c2e37d90b11ff9069e0118645046503ae4948119128901d68df8a43127501c62548bf080475124011807506760c2c038907704ae0cfc673407186160cec0388339067a02340d3825301d631ac6578ccd04be1382185c3bf072a0ec419e830b0c450e5619d808d034e094c07583bf072a15f42694395877e069c05180710afa315464b8c9b054e161219dc07106760cf46818395011a069c12980eb18ba327465c83bf04be160466943959a0601d4011833d076230f41e88d050c46095c185c22f167901d6011830b072a32bc1298c49067a0ce49108d411a0609546ac84cd0d86340403a44cd86160e5419c876b1a050e561ca82530b350e5664e83950762096c26990b90b690e5619c808d01d6134c0518d0e8617133418585990672187c1ca8d588c3f0efc2da833f19d116d619c839584b20e52266c5991a0634141df825907623c2a185c1a721720c2c6818cb9077e0ec42668cd2861701c412f90b906720cf42da8ccd06162b2a2dac1a70b370cf41d886988b3308d42f68599034e096a2ccc5ed046a01c419c833d0b320efc6818c6b04be096c04680eb09c233322ccc5ed046a01c419d833d04be096c04680eb0afa31746698cb90b030af41518ab08afb01c412f8339067a0cfc62c8cb709c30a9c55944d3877e325c64d84cd80e20cec19e8f48877f08b490243bb8d3617121d8cc471b490e567a58d0e807f1fb43f387e90afa187c01f85b50c850dfe36b86dd1cdd0d1e37f869e83df095c3968f6f19be1a5a0f6c65d1c7e32fa0efd1f7002249620eed40704b506de095818581464912086c3931bb903c62c5822d0d2643fc425859b1d3503be03f83df014e107ca1583a481db0f7c72740cf8d8e1604266407780ee157c2fb40c989a64ccc1ca40778b0219243d8834280cb3aac10e8d8680bf26ac1bf82b319a1010e2ba863b0d5500f69a38ff4804b009402183bb076e3ed2012c043077e0ec41db8e331f4e00945458e92804b010c1db83bf1c660ec47d38f5f021a1fe401180251bb608ac03292d302fe061438b402585b6094c773807703ba00dc6908347004a05140db888123ee3b2c107803d0eea097c3bb87730e861cec3b4805f01da03bc07881ef03da0324067819f0b32465a0dbcf5f04a63b9c7de810f1e0a13847d78acf209e3b2c15d803d04261dd412f902d03d9043e15980f10c42077a086c3b7077e38cc1d88fa7006e0d1c06280db01aa376c0128253013a028c77381dd00ee06dc35b888123ee3b2c133820f007a1dd412f87770e861cec02f810d021e279235bc7f91ebd06de06d8ddb004a035406e8f5f006e17b47de86c70d6e06dc3fcc33f1e5506de01b80d501ba008c2fc80211ebe3ef415980db1bb6042c0db8471028a3bac0f38f9718722b544be904f27a63f1235bcfbd1dce07740858f5f004617b435b8faf1dd603cc69e8de70ff2495c01044e181e60acc4028d3c8087010c72285ed14f9010e2708f9f079a3f4c6a08389008637b2270d1111f9a036c6f683891f3d06be0d784e09637069c7d04b0d9bca440a545c1a71a85) (ReplayFast.packedGroup 6 0x548e98017052e0d0c0cd8e4918c602fc29d8a4f18b63f421a1c093014a066c0328343226e08cc6618c9903c203cc3b58355002e48b40db86fd0c1e2fb496643558e9a10841bc42f7949e0bda1a9c74d19e50d0e0498065068607dc05281e104463f5c61083390ed626aa1a7c987166a22421a1c065012607dc5f389471c1a411c308900302ae216c96481e310e50c4e7e8897085ef196c7fc4281803628e213ad3f313ee314a10ac215174509ce8198b2a84c70cc41928a2723362dea10ac28311fd06de43d8ca080cb06dc032867f012615cc05b806927024d3c54385cd1e36343c11f8b4f072d06c628681b0836f019433f830680cb15cc0328c47012602dc10a8453269e06dc1318281011a028404e827309da09d40eb82f7129605e453142f78046071419a8093016e09fc4d082f724e21e943ae84b302ee2eb40a68e0884eb09cc2768281011a08541318065188e024c05b934f036e114c29b827506260d3c8849129046a173c9ea4273842a098c0328c47012602dc9a781b708a60d0c13a8313069e024c1398280869f18447fe4313838a0c4c69643439dc63d9a140c21504c601946238093016e4d3c0db8453078e4dec1fb853704ea0a041cd83138fba1e9c19a8c6506810a0613a81b70a1a098a0dbc1b713a909d691d8a8284c72f0c13f8a88843719bc39f421580ca4e2c011857300ca3d9c04991091cfa090c2d1858b185901967b382150ae601a410d834304c60c4c13a806f00c906de13f8a2680cb14d40db8a25143e2edc40e8064836f14d40db806517be2edc71c427584fe2682131c023042a15cc10d8343000201a404980b703ae1fd413a937b27e625b404e82812606098c1a7893303e633421a7c09304ba0174668834f06e21ee42658533036e289c5158a1f0b7a13e46fc434380d2066c04943138ae601a40498cc1016e44a468789aa850309cc04942758ae601a404980b703ae0384660827384a6442210dc57300d2024c05b8a89269e275410d87f5284e330423b912927e629dc1978f68843715cc4a58a8304e6086c25d8a7e84e72a240348093016e4d3c4ea8a830a1a2a1438d9109225208d453b87990c2e4baa10dccc10125085610a8f670ae6024c884823500d202dc396915f269e3194687821b150a252c4ea8a770e5207040a783410f3a1e4c189830d0d461c44537828914c5086e049915f00d202dc9a78d0f1cfa44246cf821b0c96194486b830084371cb440f42159ece024c305860f1fed084611d8b62825705a403781f314a604aa0f9c169036e26643898970836f044c08a8b228257196c1814093974a024c13c89a1025612cc5d6412b82561a64049827913422cac3a781751746045c3808a2700de0606198833c82eb1cb4329811c82571a64049827913422cac3a78bc3234a1e843d287550f8604ac5d6817515ba13144d041759342075c39894431cae025c86f83f717362d8c1ee813106aa50a49138101036604f443780e100ae311c4e09401144e11ec98b927a8257024c13c84b313410476011866f27ae1a6c623803a819f00441478bfe8133008c937409785fe313a049cab50e9e1a644af81cb15be1ca4176809306821e943ae84c515ba1cc44af84bf21be2b5c27685170a4a2b6c4f4811302e9024e199833115c61c044f4407780461bfc7378232807f0f7c1de402b867208e2004ca17115e104c687400788da11bc1814001841e01a40008215036e15fc0c0812b007e00ac1078441000e026430a834307a246dc64387ab0f5e1eb483e855f1b2a1f143f387eb1b1a16642ad848d0d96441c8fb8d991aee00444df8d97139210d2003c0010436095c6c74001830204ac01f81b71b3608446c7800104ae3672000c4411b3600ac046820f06860f443d587b30ece1d443a58077091a441c8fb8d8921b6004404b8001000e00241398281023a46dc153855d1b5e07cc15d901280ef0d0c3d687eb0f5e1f9c3d9874b0f561d9c1e8802b041e033c03b9043211a0aa46c4828104ea15746d790810126159c0039021057607ca0c0c389036d01de15983d10d8e01da095c1b7041e060410e821308de04ac72e4181836e06041a9846f1b110d4e107812a830306dc107821508de35dc095d10708da123201fc1b7041e00fc1a98181042a04ac6b18479006e47dc246418186a606dc01f8451041e35cc01b91f7280e12340c084791b110d4e0db803f08a2083c705821d042600dc8fb9407091a060423c8e5c836f06dc10e82131d9506de6ed82151b2500fe1078385088200fc0958d731b1209648838099091a094c0db90391b5104ae220820f042a358c6bb82590256094c04c80a30c2a4d6c50b403f870a083c01f83531ae6096401b809923ee123412986c71cd636a21a9c3850afe08541a98d630f5a09643f58253013210ac6c6403f870a083c1f182151ac6096401b8253280e02648fb8d8d0aca18541db83cd091a17542f88d951b321b1c01f807f19ba365a1f1c385041e366c6b98259006e02648fb8025079a1234129940700fe366436382b31b5215948fd825f20ce2afc28e8ab6870b008c1078e0b043a084c12c80371d8e3b4c0f391f704a615942b3848d1d6e1b1c07485d51d720e140db8ecd1cba17dc01283cd1c9e419c6cc83e3246a28dc652829c8b331b1c846855b0abe16ec3214585848a00822a9c5531eb1)) (q (ReplayFast.packedGroup 6 0x23da188c06b045a0192186c0d1012608fc1348705023605ca185c0d100ca024c5228e4908be044c0fa8c9903c6332c93f833c82bf052c515411b82960cdc3618065012601ac522825702260c2c186833d00de3b6c12d821f048645cc11681e321523a3c07e908f02be002c08d430d80d6019413980928617008c5228113029601ac19b80930d2632fc66082c180de0cf2139c21f03c6078407941738126052c361817300d601941398305047e07d4968909684e7052c049823f0582099c0d68323248a09ca160c09300ca49dc0354273833a0c0c0898a44833b18f41398283121105ce0358093047e019410f8268829701940498173052e06740a581c9858223da0cec19d02960194049839516fa13244c6417382960194049845f16fe08fc49187d702e607d45b3419d829606740e4845f16fe248c0b9c093047e0b740e2912b0fae2f0c22989a50e0a07a497e811302621e843aa878f13820afc02b8287064605347ec808d02e507260bd806501261cb40e48309072a008c04980b71a1e2dec4c681c505ba4bf409887a10eaa1e3c4e093f500ae12e434d43098ca2192c2a142c185062dea0e4c06b148a044c19881c8833b05ec032809316b20e540ccc0cb11e5052e0a58199033a05ec4bf81ef833a05ec03280cb11e62d8c3948113166a0a2c27684a516c212ec2578b5b02ea2d720cec19d03de13245b241ef949e0c24032809303ea3cdc6f981130e4a12d41458bad09da0a0c48084c7094a2eaa0cec1c5149e0cac0a78065012625fc05781f515ce1e743c98a450fae39f411a82410e160c341438ef500c635820ccc1ef038a0b7415a821105120cac0a7809304ba0c2c16089090cce331c57391ef033206743d2879d03d21bd435687c30f2644dc481830d11fa08d43dc83db04d20fdc487881917f10b060a7832b06160a24049825d018a0c4c3d2879d104e1f0c3c9819d061a456418882350f721bcc37a8b57058207a41348267103206b41418bb517364a0c48783da86270cac15a809315ce02ba185c2890f1a1e2c3ca879d06221bbc1a042b585120cac0a782b483df0a24195814f03de01ac10882b58382044c09882df104e0ad416186f106810ad6144832b0f1a1e1c15a421185120cac0a780931342071416e92fd0f421e743c78793061a0c4411a86f30fae07a416041ef80460a2415d832b029e024c16d81ef038a08444d08a4525fa12e43ce89650f2631843eb421180ca024c328864b0a8629120f7c32b02260726032833d00de194c0f7414b8656053c0a58bc502f62d9c16e8289134a04c44138453251905ee032809305fe04d4035414b838a0c241958065012619fc39282ef06821e843c7814b16ce07d44d2812b022612d419e83af1761052e33f830905760a249448312826b420c0fa8f031cf904ce4b882dd12fd0056011809300d602dc0328015269e44849b480631172433c30881b70272267a00ac133012601ac00a80b7269e4484662841d187e04d459a8f20826b25fc4b882dd1e41005603281d3012602dc84181f5050a244400a41338046024c03580b700ca46349a791210146455c03080631172433c099908304822192099d0ef0626024c25f89bd16a22082035c06b1c91032e1418b62818f1a7c2e18bec817f024c5b18b7b23e60a243d0879d0f1e1e4c15f9085254d02561438e0480d7291404980bf019601ac0688113012a2fac063845f22be343a063d16d0679025603280930e1602540f0817a812b1c141a78a4500d6034408980bf00ca024c141833116c6335409880c706162dea035c0bf019629140e480650126029449181330506052c38587050c224dbc5bd806b16c604d440884a1175901ae0fa809525f205ec018806a8297291417680a5124602fc0e491f30f421d5414181330196024c5f5814b067a045c10a8353098a2eea0a5c09317d6029402b810b0062251c0a58b4905ee04bc098821082f707d4841824113f904ce0528333124502fe05f83330662242c05288a8817f291409980bf00ae0bb40e589070e52024c1a087a10eaa05ec454814b0216045c10a8343098a24121a1c353228a415a099c065012604c409988f3203624020bdc05702d205ec4e08d27026204cc4799031120102fe52282ed120e1ca404980bf01a20cc4946879d0f260d0c5ab8421169e0de21a1c065012608d411f824311ee053c1868287051223cc0fa8cc31705032e05f80d1148a0bb4198817b1db6032a14bc6b5061503465138283115102fe0328093033602944918343002a07d40fc8e49069e02fc14b82150c82034214bc0930336291408b80bf042903460498d7b0606412c32d8e7506ea39b40688e73071639a2068c023218e29b205fc0bf0126066c032801503ea0d3c72481f703d20d0c052892306a60a5c1998db31e2a034467c435383aa149486a918326ba064214bc023069e39240498733084642245ab823f10be35ac54a40bf8126066c032801503ea0d3c72481f903ee0d0c05291d903c2088c53a8353017e0a5c2114353921e0a5e061853b0d3902fe0498f1507de1dac642823f22c500560328015012608cc89b819b06a500560498065014a330c0f080f30ed6066c7248c99226e0d0c00a801723f6474c0db82971eb64e7c38282530322318c31480bf05ee1ff42109118817f024c03280a519860784079876b1932) (ReplayFast.packedGroup 6 0xa9c1548302803f2c6c0344019804600f200ac093003e019400c801500523fcc2648a4480af003c140401f8032019404980570052015c16d801f0032024c5228e490396469449190ef233601ac1928263050623da035d2fd1a362eea02bc0150031007e00f801900ca024c00a8a45005302dc115934e803f008c00f879f0fe61e843c787890032019404981310052015c38f809b002a025405b81d3269e028c662812700d64fd403080630f521dac73d84ed0a3648f43ff8f6c812b08547248333022e190404a82b8813700648ec80650126005403584c517760a0c482409581260a1c14483390391015e00f802900ae13145df406b816e4d3c293936880af00648ec84bf174d00a63ce87930032024c877919b008e1cb483593b300522de45948ead176500a601484bb173d00a63ce879309763d0c5b991591645007e0bd81990032019404980b7269e08ac00a4019817e00a400c817b14162d9c02b92710f3a1e4c00f4057803205ec59a809a803f026c014801902f6282c0e080bf16ce046c035806501261e843d287550f121d7400f8b59047e44ac38586fd0c1e182c59a8b090226015c0688b5b0c821e5c15c809516bd015e014801902f62c24505809b00d6019404991a716ba2704254805701962d6a00fc75d017e00a400c817b16ce01ac505809b0236024c032814f0b6e20dc11a8b5b22121bf406884b316b9006604d8029023602fc2298093003e02bc08e81c1029e04ac5b38b65234e2d7435380190a7a19943d2879d033e19a43c986008257026c03580bf023600a400f80af023a07042298065012604ac3c9879d06820b6c09a412b80d6024c03281f50fae08d405780bf023600a404d801f023a16dc097411d88a601940498a271456282c5148a2103962cc417d8ae70a7a199450e91bb0f3902be00f809b00d6019404980af03ea1f5c11f8b7d096a2dd2057c01f013600a45b284b516b9007e04d8029017e01ac032809302ba007c057823f0fae07d45058b65161204ac263875f16c21f445af40af815e01940498a0f16fa2d6493881f51ca21e841438789162a044c146401f82ba026c0578029023601ac05f845300ca024c08e81cb0682282c3ce81f51ca21e4c00f87d6823b057404d80af0052046c08e806a82bb02fc097c15f165d04760a78065012649c43d2879d0eba1e4c41b85b7046a2d5c88487d70e161bf430781f516ca2d6c2638b611c462d7c48992c2815f019404982db20362e6204dc02900d602fc2298065012624cc4d0897f134a2cc40fa817b132e1f5c057853f0c0608d411f898d0d4e16dc3c987950f3a1bdc938866505b6406c4cd4029823601ac05f8453018a0194049809b126626940e2897105ba4a3410887a10f4a26343c4878f0eba08fc89587d70e161bf40f491cf1336047422880d1015e199c01482c5133a04bc39f411d92e207cc4cc86410f2e0ae404a899c81a302dc29d811c8197008c05b853b0972031a04dc02302620aec08d806b017e114c04980b700ca072c172834101a21e843ce87550f1e1e4c093809b046a0904065815d0a7605cc08989c1067a015c25c869d215245240f18223037505ce58a85b7165d05760f982c08137024c032806b017e4424305809b0297096c0f185fe81370b9403580bf08a6072c08d83410f421e3c04987d700ca07dc09380a1013a21bc0a5809316ae44243058e4f011a0b9422981cb06821e843c787d703d2473c38280b7019605740eb80dd1496423c04d800b02f2100a0aec023068a06f419e886302262c920a5c2e500d602fc22981cb02360d043d0878f01261f5c0f491cf00ca049c06880f9067a032c08992c103e5049e11f912b0fae1c140f481f7057e0a1c191897b02ba21bc7ec411b80d6019404983951a1d034617281cb00d602fc229809306821e743c980d10fae08d411f84c914522f142db8b7c81a30b94049806b016e04c405f845303960d043d0878f27ea1d5403281e903ee20d415f91cf14520a1c5d780ad02560ad44e08b7d00ae10ec11f912b10de1c147ec8322817f02fc15d809300ca01ac1ca8d0f0d86032c0a58b2b12e22c540e28729166a0d043d0878f01a207a441a91cf015a2c94184817503e601bc591830308d20a2a068c2bb12e22cd40e28b2b0e520d043ce8793012601941ca8b150fae39f411a82550dfa1c148928b2722e2019404983090dc6211427681f30515032e15d8d0f012624cc5138a0f13f2072c59a813125fa0a243d0879d0f1e1e4c15f82c303d21bcc69987d6817f024c032806b072a343c05f81f502f61f5c73e881b149e08d412a870b019624cc5138a29141e072c97e879d0f26131c8928a2514464a0c3878519024e4a2a065c06b0126019405f81f50fae08d40bd8a4f072a343c361814b165602b44b88b15038a4bf43ce8793098e44945948761164d02fe049806500d60e545ac8a0b12fe07bc584406b81a201ac361814b1c9101ae185831301a2070c22f8e490622114c491806b05b60194049927105061e7c3f980cb0236291435187050d9e02fc10a830d0d7a07e464293ac8197034403582db124649c43cf87f306260a0c18580cb1c9206745e0882918122ed40b98b7a86270c4c52241738d7e05ca189c0d100d60b6c49192710f421e2418588f308be3924188845302260c1408d93ad0c7220e45fd89030d7e))) (q (q (ReplayFast.packedGroup 6 0x11f4183437f8ada0dfc266447d865613ba05ec047017a164410f90f9280e064205ec25708fa02f2300d00b005a313223ec70704d209b4129900a817b095c30b8047026a164405e825b00fa0054300872d0ca611f483584610ad60ea47454601826a011c12b91810c2e188c0f0861f0b220c14300865c8c3f18ac3258854817b04d412b862303c2011c05e8617813e3cc429f4601808e095c09a91811ac202f412d918500fa4d0a05ec2530a7e06442f49203017917e655e90668bef30845ff45f196ae216a023c047014917868798cf4808f43bc09a8427008e08b40c7c22b0305011e07f80a5008e3bbc18341358146074c8778de9031e14a42f0806901ae04d20c7c18f1a9617848779300831f074c0348061031d178605187011d8100b6016807c8aaf16242a6c5a10b8912362a6887f09191536918854c891b123436a812e8a9b21fc2c492290bc215da145cafb0cb5032e2ab86fb0195021e0438c0b0a9e1534001828a81971be406545e78dc216343c145d587be01242ea45e58072480a2f0c5db025d17663988ef88bab107c605854d0515173e381870905a916ee171823b203916de01292728b6b3aa42ec8d3f22dd166e14288b110dd16660128fe28b2b2e2458b8329167d15fe2b98363033205643604575978e34dc5eb437b9d120dec749444f889e15d22bcce29002915d62ba837d06f6376a2bacdd11f2515ce00183648acf143c7f6455f95ca15d400cc25d0031157601a88ce885310a49b6455b8c7a044c181454b80061d3209cc13910dd00d601a801915c912b613f8a16803300d4034801904fe12b22a0c4ed094912b605b934f05cb01bc4d78a3316764a6c0c04193935a506c5184019806a29541728a9100d241bc05b934f26f600640c9894f13a20cf2172ca7f016e01a49a7819313ae253c0e58a930e52103c28593fb0fba1e9c1a082ed14c9064e4eb833114c90626172898105ba25ca09ac1d31172036c0c440bb866e008201ac035026a0e542a089cf0a9602ec0c98221072a273c0c980b703c621dc11184ad16ae09ac8a8915a895b1a742b6825515b22f720c9c0b71cfa099c12a92f681770e542a089cf0a960c240138377017644dc0c98c471a9a3c820c9cdd3046502ee05b81e310ee18a41ca8541139e0c2455e8193146a0ddc2a58221044602ec9bd90a513ce127425689ff170102ee0f081e3004e027412980bb16ae0d8c1cb454b88ca0c242a583048a8302dc0e9819b01461b240c442e585da0b945854135826a088401a813503ee07d47ce89aa8a7f1fdc00a4135826a00d429f80b704ce44dc129915a8a7f39f4623822b228d04d601a813517b90bde1e88014826b0ddc05b8135060a15040f1853f10ee15c42ad822110360bda2adc7f526f6393c17bd2e505ed04d609a854b83ea39f402b870b03c60784232919d1ac1150605b8377060a078c43b85710a7e150412082531e3a20b400a83a91c3d150605b81e310ee328c18283770fae2d3c11083968a7f02dc12a8259231e4dea29ed17112e500d62a08961156e00d429e89ea806b00d429f8aeb0a822bb44b081cb05da4bf456b879f0fe61cc48778af11c6e4c5c574453f8a8225840e58aed156e0bb497e87a50fb22b5c2078ffb1d023e544f5853f24bd150655b8acd06620ccc4f5925f03a6028c87d931f233d14fe4178ae88a7b01bc089833c861f046c359830e806b2bbc2648960806312ec018803501c114ee59d859517c114de623803b0b990dc605b93f3169e39f4641823f06e246d2064c9d7152206c454b40238046032225cc023097107b601181ec868f008c1a340f1804603c2293c0231cfd13ee01192928977008c685414180460502257c0231bbd12560118dfe88fb008c23e448d80463b52137c02304dd12160118f2c88f3008c24a40818046020223bc023184911a60118eec88cb008c322445d80463b7201dc0230075114e01186748883008c2a54437804649a221ac0230c8d10be01192a48857008c9254413804633ba201c0231dd10fce01189b887df008c42c43e380460fca0c4c02303110f6e01186ec82fb008c0be43bd8046453a1d7c02318090eae011876c874f008c7be43918046428a1c2c02314d90dd60118a368097008c02543718046336a1aac0230f990d3e01185e6868b008c9574343804640ba19bc0231bcd0cae011925a8647008c678431380461782188c02322790c3e01192ee861b008c2f2430b80460e9a105c02304150b1601190f48587008c24242c18046433a15fc0230f810aee0118f088573008c6af4079804601e215bc0231ad50aa60118a3c851b008c69c428b8046335a140c023197d098e0118c28809f008c0274217804621d210ac02308b9084601182168007008c00141f3804621aa0f7c02310cd07a6011885e8393008c41541c380461f8a0e0c0230fbd06f601193fe8377008c3c2419f80461de20cec0230ec90666011876282f7008c3a2417980461bfa0bac0230bf105ce011857882bf008c2a0415d80461192097c023085d04ae01183aa824f008c1a2411d80460c3a08dc023056d034601181bc81971cfc21b8fea817f14bc055857b09a502be1c88d3b09f62f642868bd48137046431f8302812f0cac19e4095a2ca438a049ce57012d01ae439910880cb060c9c88662807b00a442482b31cc635e41c58e648053) (ReplayFast.packedGroup 6 0x31fc22741eb8e62170c09781ea8d273ad474a84711f7d1a06123831c8ceb01bc334c0471241199e2b1856d0cda4a721c2c5c107090f061e0918c8ccb4bdc895461d8e9200521aac11b214e0d5434d44cd899a0d3208ec2570381038608e861d10c20382324cd6d072616da323d3f3089d191603480610fc1190e65191048a9b132455543bda28e1c821c6c5890b890e062c5854c8293052452f41c186e21b7c37085fb0bfa07ac1378381038213c458893db00810e066658b1086e31b7c36c864306e2161c0cf43718702190c79085fd0bf61b7c36c8371083e0f9415f8fd486e31b6437086df03de312c291838d0a9e43bc36f86d903820ef41f2837108410e3633988148703447c1c0838d1e55190e5dc86df0db205e42c386e11d520f8a31dc06f07211886670801481a7218406983368c3f0abc15683028c2f230c264856e8c271234651864b09a118263048279135d182601a93968bc712d459b45cba41229ca2dac8ab0506368a065c517019516be2b585650b8916964bc901b09662d0a2cdc72d108916664dd84ab138d154659582791569140e20583f9179613244d344f38b320052278d01d16de0b8a1b0c4f315020d8455144ef9eae139e2818aa90a1e2a42271c04700dd13369a08137826e447225ec72f0dc21542203c5cb21ba18621ffcfdb080e269c1ff889c85a7390c1694485992222c223ed261102911663e3841e88ab25e42f7897c889b256c8e68956809f333c818804f19161dc45e9901e876b0ed417444419c0e3a341e88ea08777185401243b58d0200947f743919cd20e441c48d7a87330f0c00a4391988e39a41c38e72871f015c8fd4311a57e3f0217dc3311ccd0be6320830285473fc400a42659df60052127d3a5002901962c5806483ef38ac00a41b5a75e2c420c5c2f905f6256a0b1c6d70dba046a0b0c255221104ae095845908de375a095cd7f08aa3612057d38b13ee02bc0fb40ff831209e479a40af812a02bc05fc609083d02be38286fd267a162404a859d0e16321469f85770c5202fc01880af19b21ff2018c06f03a600c205fc0b9016e04aa057c59d188e4cf42c48095017e03549a7859d188e4cf42c485770c5202540da80bf1aa6138c69f8c8504a618ac057909f04720cf47ae8eff1e320a8c65640bf8aee18a469f8c850dfa1c147ec90a50316139c1c780ff017d02560eb841d0dfa02540b080a302c64fcc0fb922306e215520fbc59d0dfa1c2c623803b19860eea0b1c161013a028406a809503ae10743858c47049e3aa42e68ca3259a4c548e58cc304ba07dc0b1811d0769093e0b080d5083a028c04a81d7188e00ec29b815324460e6412e8163023a1a820b1c1d702c600d41a1907882c71144191880682c302540eb841d0dfa1c2c623939324464c5401d869a812b075c20e859d0dfa1c2c62381b5267a15541c8809523be149413284d2812b167420e81d70dfa15541c881b50b124cf4382824f0b6a110406a81610142005c04a825305a10256623933d036a1c1437e824f0b3a10740eb8555072216242da844101aa166c24280a30c264b6c2f18921012a11320b0c1b5188e1c1437e824f267a16742c485b508821214051870b076a004400d831102ea058c299830902c211360f684d3142e09e479a8acc888316746239393271e184a1dac86f01c2078443c4399a44e04e6852813d02710e4637e836706c646d400b847b009e49ea1b0c509153d0d663b5894d0fde13c42848b8a86570a7c00a4315843e470202ac05300920152076c31301d904360868389070e37f2086c10d1f750b2e64c91d2859312f44de41ed83da0e241be8e8885830ed454d41ed9afe0dbc6c041df962229ca0d0d27900290636328864b10e634aa0c0c2831d7d04d611f835c8223298419889d28163164405840d18582035c06f897b06e902c631580b10342068c12b80d10d6a0a741ac801b0c32459c088828d04b50446068862b0d6a0a740088299102e095c05881d7008e077c3d182ff20622ff41cc8fff06624c2c50a84c7127d03c6089818081a3034405881d7034218ac5a980e304a6501c8b2832105fe205c67d40d1816206940d181a10c560a3416080d1022204d407883050596046c441915a81e3095c0688111026a1ba407880b10342068c160862b0ca60cac0f6844e826b1cb437e86fb016206840d182c103ae069409a872d03c20c1a09ac307045a0c1414790090c56161409a82470aee0d847ea411181a202c40eb862b102e0a7414c83590036005c30c818d04a234ac2b5811126120da2088cc0317dd034605881a103460a3412b825a8163095c315844d008e02c495a833706ea1d0416582c90d6a034418a816502223f6407386a1280e21bc17f865d0722110492380550585110617f8040822331bc03440b1816202d4315825b16a6110435a82470aee0444396869309dd0446182830703c20442220c25b016618ac226818d22ce488422086dd0a7d113630c80b70e810e46397925286ff041c40b8e770b4a1132127c58902f2172209acf170b5e093c2bb40ff87ca0d8a05ec12f0721011e05280ff008e04d487780bd0a521b7436b85911cb20dfc10f847d099a13be0f7844e899b15dc64c925488fb0dfc0f0821f017a011c36e86250c96067402080570c3d0dfe0238591017a1b5c12b81352102501c12d927506fe)) (q (ReplayFast.packedGroup 6 0x11c474640299ec600a442482b31cc5115622a801485bb0bb416e892e8e2f0f948da4713975248bc37f434f98261c4a0aec5c10d121a3c609834f018d05263448c130b12011c8ef806f029202bc0ae47159352057208ad2f3022a045c5014713878605141c8470f8b5e1ac409747098c9621cc0ae43eda25e1c8c1f647018072049a37fcb8316211a8600a8af70a2a0602296c0470a5910be868842e81eb056c83a80f48d0f37c46fa45e795f64a3a1e1c0150c260f0a2bac58927210f0e6e083c31b6a0f341db8dbd0aea36e21e1cdbb1b820f0c6da45758bce162400a91231aca354c03f8d25025e067c36e91e48a5703fc03781ec8583108c16043dd900e00d2172cdeb26fe389a13bc98f064e24d2098c6a11229024e17289af1676024c2958155122e011c5f191a50f3a1e7c3c987f30966131413b8bcf17b6157494b81d5008e2f8c19980930e6219bc96393a927864c5c5b4842109da2f5c308947b10ba046c31c8b851d464eb2049c7010abe26bc0e586ff0d0e2f8c01a8b3b234a1e843d287550f8613142598bdb179e510c72b80930aea0fdc5e38b6914660f74098837d24b915d600a80350e62510c72b931707ee15d2380d297135d1bfe4d782ed16751a1e02382e48ba701bc6d183908a5709f448b45278a4e046a0d4c1a904ae1a74295842718ea1a1c5798b4f0f9514ae7898f330edd06a60d485310a56121c12b858f04b249d491884d10e66095468380130d3a205c1d68cc506b906a62958531090e095c26892310b1e095412c8d0724ea205c00983ad28aa3be40d445998b3213142e946f783f244da37ad0a51cb51b9e9e183068d83122c23380348d7f1cb466f946e8d0301bc45583908cef371c1c98f7a8ce71644a0342c1921e0b02055c06f0155183e8278817243e46e2305cb531592158c3dd454d923612cc444415582aa19da0b4c60b1d52183c6424155a38e05542a686730d8205a2339c5250a4619ca0b4c06902d119ce33989de82d305a44ef91d90e6e0c1c6de41698a9a2a144608169011e35c476d942f1b0d19ce5568a8514d215344608f2712ad15364ab854d0ce619de54984bf12ad19ce53491c70e62255c8ec88250e8e437c4ef8aad154213b4427404f809e0c020aac155150906060c093508b534004569827711f115168d08041281d006600c854485830b0400a44178b52105c20c89c28b53227420a889a8597420c12082ca8a83250c2188113149913fe62f8c5a86c709545a78943289a2d0420e84c905f63f9c39883631bb2066436a923081d7274407543c18b4248a217ec5410df620047ea84ff0a261bec40083c105fa14a403a918d1c761204a2a839102260cc472987bf13890f0628986fb10020f048c6908b07be26121e0c5130df620041e085418df620047ea86730b52345a29cc59f24510bf617e81c11edd144e37d88010a233f5433d8b1089ff19dc33784fd8b161712277cd691aea4182273c4fd28f5115e37283710dcd0eb63408c6286c32edc8b586be83173cd42ae415b9ed63a1c7b983ad1ec1055622b804702aa056c28786aa82b7115c0ad84e709da253c8eb870e82e70bd417d415b82e6056c28481550a8105ce0aa84570ade4764387415b88ae344c8ec851105f505560c58d1303160d84277845709da1424552815b03a6028c799815502e609e40cd8a58831713fc0c585390a26143c924453989da115c0e993c2831713b422b81d303164f0c17d418b89fe062c287855e831713fc54b818b0cfe0d442e683071e5513fe22b91d905f613fc288c4c912b513fe22b84ed09fa476417d84ff0992254a27fc15b2841115e22b84b1147613fc4f184fd0a72276a27fc4570962145427f85111545115e258845713ae145454b4511896228ec28885399252132c25986f68a2312c451d851512b6132c25986f4896313b437f87010a2212c482d85391521150645f8283154914e6359853925d112c62a087010a2212c445d8283152512c6276870109fe1c2438a80cb12a21c4c25882fa8e2b1c0427684ff0e121c3c389c6b30a711c3e26482fa8e1322f41418aa08e031c0449484bf13ad1c0637f89dd104a228c14189de8dff142c26289288def276406589da8deb2a8c0658a9c8d074aa4010452f8dae14ba2dbc2e919c249e434185b68de7107c27d85348de3462c80e46ef815a0ccc5ca80ac85df0ccc17746ed814601f2371cd0d06090aae1558f0105662122155c2a705551b7e82880008db3078c92142ef86522c72173c2e705ba0bbc5b846cb8ca6314235ec6bd18350b4600682d0868f19b41a344698df211a2340c61f0e2906be0d681ae8203040436540d381a601a22fec6bd0d01166e329859a819f006c06741878bf6061a22ed1a302b218cc18d44478e5a1172209c451088d098e131841288d31c1423444038806484a1f1c5fd07c511e631684788da3286c00046cb892634bc9e746c5834606cc1ba42fb955609e452e88c326f22a9c0eb80692726379436589e1015a407418386c510060bea367c50926951b2e55588c304f22974034819a8d931c749a446c592b24b744f046c192ae01644604173a28605ca35fce6117bd0d5e1ab8fc2810f0f7c043841e81a703640694503a886140a237c46f072104ce59a81328d6f378c3c046ad916e0a0c53d46a98366348a351d115089d1a861418bda8d33) (q (ReplayFast.packedGroup 6 0x2c4407f821b02cd036e0eb8017012a2bec3ed80db00f2170409e8814804f028404e80a303ae21bc0138f9b066e438442884d30472285c3ed852b14e5036e2e2873116421c3c69f40cf850a21ba062c61502a90206067808101be16849c4408580723082040c0df010208b4792408181be0b6c11180cf01be0214062913700ae3264661808103c203cc8e980db169e1284129912f03ed036e04080851932015c06780df0b4220cc1298264818b08a481f408581be033c6238dd5010a3c94116823d062a03147468ec9028a084c4a24085810a036c7ac4085810a0d7206fc0cf01be03847588255169d038608080df1f4e03842c0825703ee087c1c7410184a6033c5a780de81c3033c84c8155043a375206fcf5901be02141ae80db031e3c9206dc2af055a3eac2a98e8c819f036c7c8837d019d037e042862281b7198c11787ca819f01a46ea40c598263eac11e8e8d05663d62042c0c5010a038c0508dd50102033c79287a31f4e3ac406bc21d02a9033e10c8155206a3ac2062c08501c63d6405188ef25b202040f180c5043e088c7928eb1130e40dc50b92c503f608ec3388a6b019e05b2062c08501c63d641298ee51baa02047d480c51d9215847d3822d09c1021632285808103095c2c04063847203cc4f9402781421fd40eb810910c605d424d401980d2009c2328c470d3a02045888f21010a036c034802700321194031801508360dc491880df01ae311c03085d506d230cc0b88217035102066238d29004e01a4232869d01be487c04088150fb63f5205dc11d0f05021606d801904b5020603480db0032018c06b80df04b6052c12b84d10b1e176c8708f3918de0a7200cc02700d2311c00c84650d39006600a808504aa009c034806101b6035c06f8c4700320384044824504563fc41da86ee803300540428255004e01a4030806301b6035c06f80bb05d233842388101003200840ba81a08033006c04082410032121c9e784930ada41e47ea4019803214ec976925e8203009c042806900c2018c06b80df188e040412290d51901040601081750686303a05dc02701b617d44d19360810b035c06f804700d20854013806100c6021412e8241004205d424383dc810b02ec06b80df008e01a412a8215004e488411b817510c202140408141020211e497b87230e5e149a0a0d291091614740a092f70e4508de06b80df008e085401381a1890e201c0abc09304f200d205dc06900c2018c06b80df12f642f412280ba82834f3c249921481a30f4c00a4027804e050491780d100d2036c0a582210456164403d8713225e06820a3c19d27c9050603480d701be05040138c19028e0184623815705fe0a148a38ac110c20224040813f06d21c8a0abc0d701be4ad40138141124201a403184bb1832051c068806101b6311c1158d290b224f948a38e7d0c52295c11b84eb0a6614fa0a0c069188e19540a0873102ae2b1c115869e82af01a40a091d9028e009c0308c470ad6091c6198c808283193432a8147188e0fec8a38141219a3214034806100c61c8c124868318e5050662383fb214e451c326814700d20344030806301b6035c06f856b02ae0bc437b904d1a520ef41e48141048a0dd435b43c987da0082178cc47247234a43904157988e0fec8a3814700d24aa4430808902ae16b43914157988e183420f414781a2036c12d40d1804e01a403080d701be311c2c682550f060f2406892b50bfe48c48b7904b0bb60c740a383690e4631f48ec8238828f009c2c685ff0bb6035c06f83c901a24ad412a8c4704ae01a4030831d002a412c3c1806301b63f9c954866f02e2086c4308217093a055c23d8239028e0bc21e4c02709d10346013858d0f0601a412b825500c6036c3388e191b0618ac0684027804e192c1e486d504ae1cb41a38d168793036c06b80df00d2018c0138d290ca2192c30c82c900c2096c1e48585048a25ec12383ed866e4c721e4c0db004e194412d864b1a52186432980d701be011c10a92210792368c0c5c27903150f2619e8ce11a1d0b2636b86b50a7e45cc12d402780d208ac16480270cae193c03480d701be018403180db10ee0f24694825b14ae14fc36b86dd0a46107c44183ed05fa046a1e4c375066e161412d42c9804e193c06b80df00d2018c03082551b960dd412b81c10cae036c00a858312ea3ce4588402781b62af401382570b1a483c32e862b1a521bfc2c18014804f009c55e806900c2036c06f8bdd102a107457d8c330932407c16483a316220c1493c4147867a32340a3838712723d721b9cf21188e29ca0bec25b002a0d2c1378f20821f043c70783891ac9043e1a5810f07720f440be8371177a0e246dc417d86964e94786808706e5043e1a5810f274a3c340438a72821f0d2c1b89231177a1dec539810f25f6456c210410f869609bc1b885590bb629cc5de877b07ce043c3988427198a3f6429891330b3224dc19a8c94821f29cc1f3858706e2478c76c8bbd1e4615642ed86131e5e45bc268826f0392493c24b88f5053232547788239021e05f41c8434b87920d2c20d8583094a10822c1c34b07a6177475e841b0792456c252c3df14e5106e1a583c9188e160c39283c907a60d2c623841f1e42106c25292308e4b0f4c1e4834b188e160ca1f471f822e0be238ec23f1c091c6694082eb05da253a003c0071f56) (ReplayFast.packedGroup 6 0x201c40b844b191605f471e4075808e01d4018800321ee1cb45ee407580624ec4085805102d200c437584ed000605841fb817126e61cac1cd87dd0f4e063c9468074831f000ca2a417d98d240f40f0892482e31bac28e872d24ce1afc77c904104e10586018801900761254933816082d3042c1fb928709da4e320b0c4ad022104ee7a98f2f076e3cfa085c015008e00c4001801902c205a470e810b02e200ec24a9267142a05f420f80af07ca319c0128a710b7a299c0898954826f04ec09b417d8032125439684b90006107c05c87230ce200c47f880dd0142027421a84391ac105c608580470062000c93c80a1013a107c0b8872325ca28549338fd510c60154241886e82e3006405783e5072d05b600181452651042e0b4810b02c2426c0b480470062000c00c816d007612e424a872d24ce19c450a8345001e392c4d5416d82da41d41ef837282db000c70e816d07460e94126932913da044c97f416d80320f7c087839682d305840238031003205a41c8842d100649e41e9851d094a0e920b4c03102c2006424a859b0076011c00188430cca000c4218a1502d229045c6847517e643ac3ab87930f92449469a823516ae2f220b0c0470062000c00c81611aae12520b4c72904fe27742588a7882cf1844092416180de0e440a5c115032504f6043844e820302748524095982600ea018c095015e04040b0858704aa095c00c8259151e429420080310bf6114c2e085a1162205f2018c095006215ac2ac4031812a161c0578161151e095c00c8259214a10040628fd90c2600c412a80032452421c11c8257271a3254298821b1305040604a858704ae00642e68b411926040426682e2820302545a0801904ae29ca04ac2590062095c00c90a5012a040480e82e30b761bc40629245027a33442a0816126d63804936413d84aa286a080c09504aa095c00c83970da2040204ac003083e00640628fd904aa04f404a814187be113a04ac2570b1e08cc0fe908703c202544098d17279104f600c82551742095c084c6990465040612b801906c60e5a018c257020204f4018869d0cce0f8c8254031820204242e086130b6204f40b080190bda000c1fb825907c642947ec841f1bd21bcc05c84fb037e00c41b086c108ce024c302861b196904f612b80af228d042612b82550006006420f80b916ae00c49a78109025715041c8410980063ecc25b87188203000c5ee40f38c2244aa070c93d0362272a06fc5ef0029036e0e980031bd103160e98003003237a2054ca571fe10256546808a80a3000c20f404f815e38ba013c1692211000e0eb8003009e006420e80271fb2152c00a810f067e134a013c41d00320144027802680a3014417180a90b9a006420e81d70006013c0798731012a1c442e693c30856302c2bc40a980a2013c20e8019089e32441714051802a0064001804f021e02641c98050813336fc1c38db480a3013c00c8003021e036a027c019009e00ec609800303ae107402880df089d01460288019009e00ec20e8305203e02c403d40518032013c01d80510006075c20e87310d164f0c054811b013211ec8da942881334c4c186883d0bce0262054c03b0e62075c9e1868b18264eac37a847b09aa296c04c404f80a2075c20e8307018a013c04a815f0602472466780a90632152a027c30703ae4f0c062873128024aec23d804e818b03840628019089d038600181d7083a006406fcfd90ae5031618380c50e8e107476f94130746095c00180190af103160eb830727861cc412b8003083a006400a80c5012a057ca098c0b1c51031622781990ae64eac26e857f0a65014600181d700324e4a001c0030142027402880e10146200c06f80d503ae0314084812b02021cc4a0082bb0686498a095c003014247da08ed0d71cf9042606f800300a2075c20e801902120c1c9e1847b236a113a084c6fd0e16037c34b810180a2000c18340c5813a01440eb841d020215c408480c5074a0c2c14541098006157c06f805101aa075c403832328020c1a080c41d1c9e0404062c0030abe037c00a805104ae03540eb8019018a05d493d84d70dcd0316753812b018a0092080c0df0006403c02840e195fe0a3206fc05101421e8a028c25900a2000c20e801901be03cc070837281e7504c2ba85d881c30254050809d00a21cc406a81d701c221942e7871081c3000c17140df8e623f9c8538199089d014600c80030b9a014480e80dba5663caa028c00300a2035e13f85b905f5014606b8051000617340aa8737000247041b940d78006173420e8019002a035c3e7873719220eec63340d78032000c2e680d71e7a36e479d80c5843a031206bc019000600542e691e7004a0edc30a80d71b69014620e8d5317d1000e06a81d7083a0064051809d0142000c12b803b182601442e881e301b61cc41858555061a037c04c86d7050220f422740df83ae00643ed80151356024408680250c2a292206dc1d7060a10bc43287db1585014605080030032220401d4003883a006400180278c8e08ca001c9f7012a0064050809d01aa10746618e7d04a609640138017090a000c91a90750d7a0144a098bd103560c6c19086f9157101464d88863075e183c37c831c8007006420e80d5012a39f40518253004e121400b825903ae1c04661809d01b608e419e84d3192a000c0289413130e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4910823904ba0cf4052804f006a052c28285071a3a250203cc06f00a2000c35c831f257e506403c40ab80323f6402882db0076029411c86b920fe0c7a052c06f00a2000c1fb80a506790236018853e80f3322c22d815680ab09e4049404b801600c429f85e904b5002e05180510062000c025800b00f2117c05580af0a62419c04680a300a202bc11c80a123ee02840588c070d22304c00180a300a214c406a80dd0e0200641ca844f00aa4e1c16181468163000c05180510a62035406e8701013a02841468863058637ba055c0a300a201e400180ab015e14c2055c00b00a2196c06a80a301ba1c042c892f080f30054005801900f2304c4d54079809602840188019019e01e405f829e80f3035405180dd0e02012c00580ab000600c402880b1013a028400c83f70a6a11ec27f90e901d644e44a4809d0142037406a80031faa260c03c89fc81d7006405fce4f07be134a055c0191929002e02580d501460374380809d00a200c400183f7001602ac19e80b1002a02fc0528d1125c902fe0508019019e13fc05f40cf841e392c6cf40bf867a037406a8051006202fc1d682b104a60cdc7c6923510de113463483f2817f028c028800307ee25144bb897d08aa24b44bc8279038e25741ca896e816314c4833832a8157002c05180510062000c05580af8146014494282388157117c2989067011b0cfc4c2400b81aa028c06e8701013a028402880310006006401d84b910ca0a34005845f0472059429890671d1615041df83388017028404e80190972219414682db01aa028c06e870100a200c400183f7067a029404684ed001612240b284df06550236050809d003212e4432828d029a00ec16d80d501460374380833d00064dcc04683f7250e387497e87a50eba05dc13f89dc814b0d84080404b81aa028c06e870100a2000c00c85650ae2012c29a83610cbe02944c9804f0076157a052c5650ae2197c31882470471013e00c833d1b92264c78c81430c11012e2b2940700a2013c917857101aa028c06e80190096304c17f8a3f0bfa4f22025c051009e48bc025857101aa028c06e809d014200c4001801913fa08cc51f815d0d1e02bc2fe83130472029400a404f8aca012c2b58019016200ec11985c5003202c401d804f015502c62b29406815715c42b280d50096484400180a301ba1c0404e80a100a200c400c803b13fa094c51f85fd075a08e42a890af014b17ac14f86bb0a61012e05285710aca15ac06a80a301ba027405080510062000c00c9407007621dc62b81ab01561ccc02083130ad6046c35e86bb0b9e012c10640ab81aa15942b8940710ee006401d822301ba38bc03c8074814b15c42b280a101ba03540288003245e501c440887700f202fc03a407983f6033a03ac5710ad6028c06e80d5000631fc51f820d0bfa012c20f83a1235501ae182867b02f9014603a80a5182602c401880030032011c075872d0ca6192c345806f00d6113c02881ab034606cc8528139217a03b419180150c0e02ac14f405180ea03ac03c864b0ca20142080d287029502ae50b8b9707763a9a03cc0a502020c0403a80eb1826006403581e10d32011c329868b0ca21cb401880030502058c35886b30d6a0b2403c83a7013a0a3408289b1002a0a7c0558b97136d0406052807501d6304c00c806b089e1a2c05882ff238204dc16c406b80ea03ac3258651014a0c240358873023a0c02075c075014a02c400c8305060e03ac09281f5026e31c2075c07501d60294183830501620064020810b020242944da410b957a1bec23b4101813a01d405280b10032087c77a40eb814a0c1c1828075016200640758137136903ae052830700ea195c3278543060a000c8a540a580ea0294080810b203a04ac075865702e2167c2e3417d80063f520b8c12b02020294085901d01d6006417e8396825704ac05b810102164074052807500620064075864f0cae21f490881dd080e0474812839682d30554088932081d701bc2e9855f072209fc075412b8202042c80e80a500ea150431d901d000615041c8847f085a00e4874843c80a3220c028410b8202029403a86510ca6192c037810b10e604ac03a865102160404018801905c626a409b81dd20061bc2085c0a500ea194c0808003021619c433782e31d86174a085c0a500ea194c328872d020200c4001811b03ba1ac435986b50a5e042c73e81f30d3d042e91292210a7d040603a810b02021cb4329869f015e0e12080c10b00ea000c0808557238a04e47ea41018216006403a8031000608cc2c881e11faa04e40808d1f27e60f941ad8c1d02361b7424e85910c5215dc4b4853e8273006409c41018032127c08091ca821701d400c86fb0e0601dc0b48171162219ec1c6810a82e305a403a86fb00321c0c03b862500060e347ea82330cf616442a18c7f072d05a600c80750d1219bc085c6a3046501d6028801900ea05c416d8169026e042c0be851305ae45dc351417d82e201d45278019203a0b6c0b48137008e00c481e921f248a07f40fd917703c621a40f0817d124a1b920bed03d017200c44c4881707be43f42db80dd066e01e20b8c07505b605a49ef810a82d301d416d8b110e5a3be40b0c0031305042e03a82db0062042c58886bf05c5042e01880470006355c0188f6f00ea011c03782db003240741bb813705aa) (ReplayFast.packedGroup 6 0x191400192d71a52311c00c83510f965144588818928964aa49cd8783106100660018c4700170e1c3f840058006002c6fb80050146027412c82531bea371c6d392d911de00549bf86871a4a0c8411c8a1706a231447b7933f01d214dc65185af0b1636b401a85768017000c07185910006028c04e825904a6371c477801526fe1a1c69283210472285c00583510dba4cfc3048dd302f20522005c23903061b74365819e800b038c001c00b0006009c344866f0b3e001438186fb003200c40dc8369269e28240d040318016000c013868d003229cc00580270ce219bc0b0402780161bec00180270e06078c0cf40278b9a000e005870b0e0600c4013803b007e000c0288079009e44ac56280390246420407c80f70906159498e40518112000e013800b0e161c0c37d805100060adc2c8866f03ce00341058001153100fe013800b0e161bec028803f056e16443388c22807f00ec922802700161c2c37d8019009e19c425c82e3007e07a2027c03b004e002c3858307203a01e401fc3912256150201dc0190146036a013c00b0e061bec0018019004e00ec0d38077007e074c051934f03363f6405a817b1c8e3e8a01fc08d0032002c013803b007e013c03a839100d63cbc7958ef1191e36d2046c01900161c0c37d8027007601dc0d381e30c5e0b3c1548543245501ae00c800b0e061bec013803b00ee078c385805100d608e42a3831d04a63f62035c00b004e006401d803f009e00640358db280eb002c0f081e3004e006438186fb007601dc01f804f00a2048c14a80be80d70e2c78d404f8006144201fc019004e00ec34e402783c6002c38586fb00a2006431282b7007e150c3388108800b01ac00280270146002c316870b0e061bec0288253212e013c03c88f5250a0c7433d9240809f002c385802704a64424316806b009e035406e8175013a028c05087030df600c400c8077055208cc0f1831d18ae15dc26f85ea80d70014013800b0b3e40d40f185c4809f0014035800a800b002c37d8019000a1a2c346881e800b002c38580270142035406e8175000a06dc37d866f042218b4191867101461c0438180310032094c0f18ac70bd6013c03a8232800b002c01380dd01aa19c4051870106020b8c1c88541004e0354005870b0009009e005862d0e16014400c8027016e066c895826b1cfa08e412185ab0aee16440f1858b00f219c425c82e31e8901e602882390062006424a901d019d009e0138019011a125403c800b00063e8c00c867d16220e5a046c079004e022600c800b0ce212e434e40798016167c9c4800b00f219c4827868d006200647ec862d00a21ed471a80c50472096c0548133192901e6005859f09f9009e00c8051001618b49f2847b011a00c401f802700f20b8c338901c80f31c0c37d80770b22433412d403f8d16425a013c051001618b49f2847b00620342005c0190016036c01340358ada168c9264027806a01440018019007e009c29a8cd90a62136408d8733027a013e097909a804f00fc013800b00621882025c2390679009e025804f006a13b403c8541000609fc01384c515a1009e028816f00060fdc4aa8949250e08fc16d8027203901e6001937307ee38740aa872b07361f743d38079250e4284175897880f301445248090809f00fc001800b006200640278e1d00f2002c00c90a500a20fdc4bc80e1127a272c16d8987206e1d6411d8c6913220a3c0f0875280f34cc400a404f809e012c01f801900164294018827900f21cfc00a8d6d266205b4255896280f3014401a80030a61013e025800b0032429400180b703c621dc96a8cbb08b1012e01a8051000614d201fc035007232f4922806f090210b40258d250c6e000c0288531024610ec0058019214a107c0be83a1007e0b6c2dd87b50d3900fe01c806f024610ec025803f003229cc01c842d00de048c01a843b02fa012c0018cd91a4a00640af813c809700d401c8cbd000600c400580510a62005489c91ae806b002c018853f001600647ec9421001600c412d804f000600d49c68bdc806b00d42c5804f275a329c01a858b003201440258cb12791012e00c800b1fb2022401a858b03c6012c0288031263a02c492291c1015d013e2c88035809600640288031006a15b40528089194e013c03c80ab01920d241719417244208e430c82031f3a033e89881688193012c00c800b214a3f0416b92450b4608042d680ae815701442b68659194e022400c8c130d220c0405580b1800205bc4d540ab8b4e080482a825080f315b402886590096006400590a50a8601e4058404f814a329c04480350ada012c00c800b214a02ac2a1804f016309441a49416815702946538089006a012c00c80b1097202ac1638201019d02ae00c8035014a022465380b1092a12e42b6804b00164294028800307ee186493f82d904a20c5c05591e0816315b402580b10692032430c80cfa82e0942064c2e300a200642d185a7040e44ac05fc2391e8902c60258019001642947e082d7248a080452684310a8205ac30f833c815f00642a08cd08157041c61782db20a60dfc23380c902be0002052c00b0062096a03cc2ff1fd1013e01d8fe8806b012c018800b00323f642bb80350c52439439a4035809600c4005857700323f6401a90650e6900d6025800b0062096c2bb80ab00de00647ec80510006)) (q (ReplayFast.packedGroup 6 0x8160ec8179029604cc60481568407027433141c7813a071c0404201908e027462941f396ae02549f987ca80db04e40c081790296156c0994005800a01b20f8c0050a9901e6002807883d7001420b41e9800a123a0ecc0050b51018e002806283af001435041d3800a30ea0e3c005081904c600281308383001434041bf800a1ab20dec005241906e600285b48353001430b4135800a04d20d3c00507fd00260028008834300142674043800a010a0cdc00508c10606002818083330014355407d800a01f20c9c0051d9d063e0028568830b00141fe417d800a26520bdc0051ea105e60028af682ef00144624175800a27ca0b8c0051db505be00288ae82db0014486416b800a23720b4c0051155059e00288c282c300142b7415f800a47b20aec0050c45055e00288c8829b0014467414b800a0d720a4c00518d9051e0028442827300144444137800a247a099c00515e504ae0028c74824b001491b411d800a4742053c005014d042e00288d8821300140ec4105800a2252080c005113903fe00288ca81f7001447240f3800a237a078c00511e103be00288e681db001447540eb800a222a074c0051165039e00288b481cb001445140e3800a23ea070c005111d037600288d281b7001445240d9800a231a06ac00511b5034e00288cc81a3001446a40cf800a224a066c005114103260028918818b001447140bf800a23b205dc005110d02e600288d0816f001447040b5800a229a059c005113502c60028896815f001444640ab800a227a054c005124d029600288ac8147001444240a1800a235a04ec00508410256002842281230014474408d800a2262045c005058102264d492f680e317cc4e6807117c901b61c8882308d611bc10293bd0c523ca4008801b0a36481c74e4067800a31ea022c37b06de0e1c74c403380660014033804900da08bc3e580051a52464c002803300ce01240228089244e1532044c005148d01e60c088cf0b52046404b4075875214fa032c049000a45b2016c9ab0007019400180791b9d000e01680030112019403a822d1b661a1405682a51b5603ec01c858b259a06dc579408980ca01d41168db3067a02246e7868519f9022603280798aae134a032c075045a088c016800300ca13fc8c9888880cb01d42e0822d005a000c03e80651b9e184c2f2868f0d12096c269871706a9019603a85c1045a36cc1118d910b1600b400186391d5251c403c873123ba07ac388866b19322324802806480f300b40018425226e1d6a03ac58b0b9216842694065857a36aa016d069005a01d46e380651b6601e411180890f02261a044c38106d901e60aa89f7140d0196116806480eb01d4016c02d1b8d01d603a9069047a36cc03c818500f901e607180cd11da0bb444e4075a0d201d403c82571b660cf46e782b1000a095412c89f71b4203341bc8d9104be2d3c463407980ea18ac24640759b8637341cc8dc680d7000c213403b881640da012c01500763d7c03a83d1004a389201dcf5f00ea00540358e2500760ee47b8808718f900ee7c18f5f0076389203acf7b1ebe01e403a8f8880f33dec1cc8f5e80eb096471283c50029009600a806b079a00940018f8300fe165c01b800301de31f2035c2591f11018680e82e3214e1c42029c0370f45013e0298c47009d014e71683891add014655e8476809f39341c38e2c807f3ce42ef8b8280770f3c00a403184aa211a00fc01725520da2002c01f000a000c01880b701ca3ff4760816701e6448400a840b08122db44e18a41171a0ad40f84031803e00140019121013a028400a840b081200c489b8b5707e2468471080f300a6090c431905f037a41bc5208b8d064e27dc8344031802a001400185031ff900be6948274803f000c00f80e30c8a00c41278003003e4b5c07186451a520f1c3e59451005e261a018c005005a000c00f92d701c63b043228d29078e1f2ca2881e3130e0054001858301761dea017c005005b102c00a401f805e001400a840b02aa1024050809d0146000c00f802d25b21fd44e181f11c3a0bb40188e3b05fe0d34338839103f617da018c005003e00b43fa8015081610244e181f105da028c70e89ed017200bc0aa800316da0ad45c6803b070600c42a2940d18fe330a01dc003012a060a018c00311de028c1c183911d46491418f402d800a0054205802f02aa007c05c80d9013a034c0308005002a102c05080a30006191412c8d2904a621848708851130e285c8aa401f800a005420583f9013a028c51689a7005a007c018402d800a3ff40eb801508160fe44d380a3145a000c0738259005a00c60788b32805f083c0348005002a10241fc840b10861fd49ca4027847e05648ab8e5f24d5006611f8b0f26dd002e0f081e303ea0b2a002c00500060e24040400580060204002801500d208840058019013a034c8fd8a5704b2000c0518ec500d200bc623822b004221448ae87cb004e405c50b8f14804f08ac62380031622261ca258fff273608e200cc259013a034c00180a31d8a01a40178c471a52094c11581e3003e056c3eb885105a63abc50b8e9f04722c4407f86530d7d002e62380031a5201a467292d70c8a078c013801901660d443e59451162206240058e2b04aa022a005c7cb00161e0c2ee83db0db1009e001841b1c260ecc9d281c10f050066034886103c6) (q (ReplayFast.packedGroup 6 0x26aa01fc0050dae05dc32980470e5a018408d812f00de0cf401f8677289631f2030c0050dc2192c3288653008e220c037833d00c2146407a801480c305dc02384b702290016030864b0ca20014439814a80c30cc4023864b0ca200144398180800b1b5c39680050ca20692002c1930dae1cb408d866f02ee011c58c800509462852002c6d70e5a046c337804703521944563812f05021c440bb864b0ca6343c28c86e1000a01840c78877030e030c42d41a98ca6138a0c9c6510dae1cb408d866f02ee011c1928331034a284c254819282ef05dc39681ad0ca60a043888047031206a40e041bf886e31f20d6c6530c961944439814c834b1c4408d88f5048e2b1a0bbc653034a05da0d4c2830125069635a8653008e068403780e683430c941988a1083270c94198893081db2d340764017802e0b420b3c00302cd0106020815c8037006c1f0416b982628620a9c40f0d9d010e0018042829f1fc4040838b0405044617f800a8207052c0bc863d0265039e0dc833c807f3d1c20c8168802705240e0400f806201b412b80e7001e27dc009858723ba19ac3368c9f007d039e12a800f22ee004c2c38ca3007f202c0a54013801e311c12c858700da004c12b89f7075a00e401f80e70782077a073c00f0b0e095c00989f700da0eb401c8255243a00c42ec81f0801f003c009807704ae057412a80e680ef00cc227400f80660954007406d80da17ec2c682570c2612bc01884bd013a004c37086db0aaa068c7e0807716223c8203bc6d50db616341f282bf04c501b627484d1091a095c03b806d005501de018858d22de478c9bb815c80db16348f1806d108e13442468b07089d01b612b803109a213a42468ac0802700c412b810302222b0403b935f029e004c9d7847d0539004e03b92310b1e17fc0a781030222095c560935f04aa341c5359245035a004c036414f89a201de12b810302222b04877924500ee18d4818883b102901de39782570066040c0888ac10b1e095c68b82550cf2053c14e86b5216e01dc73781ab163d053e33c8011003646c40f341038206053c14d82990022005c12a8dca829f095c317862b23ba18cc081872f209e37ec22b8b6b263e201a081c4d10b1e0a6c14c81031bc1044612b81110ce2184c8ee411184ae48a429c85af0b460b5c0d1855904de45e2073cb39005500c601882570222184c754814f04aa09a4073414f93ee0446019811081cf04dc26281388063163c12b81a9029e00ac073932303f200c41058095186d053e0d48ca30a720f049918c172389039e2c7934d01ce095c0a7802b27b607f45289115279e124418881c90bf61cca0a7c069022301ac0c140e787824d3204cc16b05da07a2015c033046500962d9829103ca454a001c00302b9003e5a7844e8007000c0238199013200ac0af80e704ae003c824802504b6077413486ed1872182c0c940258132000c0738047033200ac00780251356182c000400f84ae08f481a87a322fa096c007855f0486344415140e78132304c0018047033239644d5802b8666057a001c0990056000c60980751cb2113c5a7823f182639649e440758d16304c12b88410ca221cc12d828102c6090412186b300e9000e01581110132095c12d8243029e1a543d1858b0022000c97b8c510d5e0b341d7843307de157a001c0990056053c12b82310222096c11f82390096039c001414f8132095c015825b047e4eb46288069279100ae04c8257029e40d43398253280e4eb48248c5104d230e4015414f8132053c60980691355053e088917d0abe40d41298037024a476a088d38300d2053c883844f2092054c088839d0e5a4f2c1344153a0924eb4227913716ae409411f8d2b2791053e11e809882231a5c9d690490cde1782073c14502c102660b0815f05da058403480e702220e440a280988223441c08840e581ca0552088c69d01cf27dc64c815301ce1c2c2ce81a10b1231e464282e300de06e41c840e782a6057c4fb826904da08d411f81b3069a1bc40a78155022206fc14180e682a7054c0d0c9f7226e3aa4134826d035a06940d9885705c601a42a58a7282a7011c4fb858902a6068432f81b317ce1bc4034834f02c1039614180e4840f096c1039166804b055412a80250c2a01a4815420d805a0874012414f82ba08fc000814f0dbe392c1c88011254206e20a7c00102be01a40b086df07220eb40a283c281cf0394073814f0e5207141a082890fa5082e03591a0840f003c3d1420389de0f14830408b80fe022601b80a680cf022c8778523024a146439792e125ee070c0dd808900ce04947fa88070a7a064e029803d807a26aa045d0ef00ce022c1034089a1de019c0a3872f0112080c04586d71826064a101c0891ede014c5e64089a1de019c29181251fea051c28c872f01121764224869b0d3a201c33881890b95022636b90ef00ce148c0a3872f068e02241b382028113192c32880890e2a100c718844e840f304c36e86d721de051c0c9c437089d063608c833c82e3098443b408b811600dc1298047028e372a045c673043e011c09292591ca2022c0b883050ca601e603c814a827f01ac0958015010213cc1c582e4811704fc023812524b2095c37183010e5a1a2c328864b0e1221dc439856b0dee06940d9844703260c3c045413f808e049492c813f18261b8c72d914d0319) (ReplayFast.packedGroup 6 0x1b8436e86d7003e14747988abd09b61644028865d0c560092017c01f0a3a00146e940258fca4c7200fcca70dc200140128abd0a52007c12d4025804a00bc32b852c805f009401086d70dba14b4327930503de020a016cca70be1007e03f801e804b146429180050bf2146437087348043011c04586e104b60ec436e8ca70a3a014200fc08904b5006e03e83fb1826113c01085e500720fec00d8c1304ae01bc504812301ee009400f8109042e0d941f5813e803f006c2f2806f0072048c07c8481085a095c00f8d450029007e00d806f0902008400f8e11280a095c1ef853e804b4b5494f9096803f006c03780390b22048c07b80211102007c5614021a20e164401c88810036095c00280210c9e009443b8a09085a4914091812701f242f4016886902120c143979309086d00b62b5825104b5009600280391102006c0d9804d248a048c182930923aa03041b5402180de006e00d812108fe011c60983fb1102164401091d903aa38441828ac3206206ac15c844e80430fec6098257027e00842c8801b0242220424086ed04ae0094348868b0c9a0c4c2bb8f311c1a0d7c04a861c804b011c84b922f25920ea402b83e90e660ada010c3fb1826113a00dc0390252480c023865b0d1611cc00186910cea306491686ed1826095c0f1825b00360fec02881db089d002600b804704a600dc03e8125028e372c0048139029606040ec8113012d002600b800904a600dc8e1887d22a1005e012803704b20054010801707ee00b4017803b22a900be1fb87a3045641a2016c03704b20054010801707ee056c036800923b204aa00bc07d00420cf400a8009005a005c0a581790272044c0c091d920ba04da00bc021002a00940f1800904a600dc5ab8017005e04949cf883f2386088c3269048805f002401b8259013e47649b28a75012a01d407a402d804200940f1800904a600dc12c807d005e00b400580150296040c0bd92e500823c7c9179066805b0cf410f822b052600b40a28138805f0c140178021002a094c01b825900a601ec2f791f125ca359c03f806d1a3234948d1820480f72c4478e405380420054004803704b22c44020402f80420054004803704b200bc18282e700834b946b3851f00d900be0128041043e00ba020c021002a09640bc82e700a64b92017c02104b20c1400a802f05ce4b92017c07f23f605e2010c041013e00940048253006e01f4017802916ae005c1a9802114ea25347fe807506b201ec177833306520a0c079407b80860cfc192945900f30a0c07840758a3e10fc272404381c60a0c5c94029829600a40bc402f808200940f1800904a6096403e923528ea11740ac809b22c64f8c2bb802f0a4a4dd2017c02f0066170409f402f8296005401b807d020601ec30f802f0275010601b80a70472092c0ba402f8f4608ac09f4029865a0762012c15d0ce6002412980370052501c2b1802500fa121a012c107102e413c9cf886d04960092014c02f04a605745ab867304b201f481a815f10920c0c0ae825d00520eb415582a71f1a3b8430a904502aa3dd403a820c805f057c0b3863d03310026129803700fa0024017809f23ee011c89a94750b2219a49f2865b158e18a40208813008630d4111944f03e5010e0bc81d9029a052c0ab832d05120cf477b84631df901069f28629226a220461a817903b2066c0a5832d067900be004859104a600dc12c807d014e04940218081002200bc052865d0c4a189c03c816300822d5c9cf81f50442088c10040798dd2198403c40a58ce60022040d1350efa08e2021c07d01cd00be008884c8013094c01b825900fa002401781e30086029404081b902da0cf4025801700c609cc6038223188a0c82040c0a500fa094c004802f006e06f400b808103721c140258c072331029603e825904a6002401792f7002206f4040c2690372087c0fa8b110721010e021801100864bdc0a6826903720ddc10f8390808706e42bd833c805f002403e81670abe057c31f83030232039413f827d01490026023807d001205340cd817905f2052a004c043000600bc0bf81e30012094c5ab8b87013602742768015008e020488c8351026216540c4928680870054023800904a6096403e8bdd2856045402181e3005e06f40bf8b57013603d400385948087005403e815d00d20584183804300a63abc18181431bed045612981bd16ae027204dc45d0032458c0fc85768013045403e8009008e004408d814b0302026c0994009822a096403e812f001205b60a58175031a0602097c11504a601f400a812f16ae05e40a5871f027104be1fb8ffd2232061426081a680130fdc01b8015014e01b4125800902b5046e129803704b2011c97b8125238504560498253029a2d5c0b68014805f0964375825300fa045412c825300fa18040178467029900be5ab8267013a00ba08ac63101cd01460ce805100224f9203acb530aca511a036c07f014d0186002869c80a701fc68c4011800a014c12b8f6f0022337c5e640538022001400786be80930c947f840118e5a00140078c511ede4bdc35a9471275a003c3d1805313ee004410381bb17e900163298005009201b4383838500050126024800502ee1cb403687070dd2429c440803f1c3601d2024c1e1000500fe25f8138800b00fc00286d70e5a02744d4811b025e19bc0df8c7d0092)))) (q (q (ReplayFast.packedGroup 6 0x34a022c1cf05062b7c20886c90fba1e9c4b391a50025010e569828301fd0106020804713e22c04009880d1ca62b82020c047098e259c4958013101a394c00a4037839e073400e40358b3e1b1401a402786662c0a010c33301a90066009803300320bcc17082f5003a0084557898b1396002c13d896a8043004c278802702f50066010801909e100860098c010152273413d82df00422c140058b70805f00c400a806b0256053a016c05b00ba0072013c2db162207d411940258cfe0092011c1d502390086009819502e5007601180cd0202009c0598727002a0074046802f004204e401683f1019e180c0cb829701c1008605d8101002a009c059840f0042028c6ad8012805f01ac013c007019a008e00a81010bde009c00e808d0042028c19a91270272008c0674027803a023401080a309ea140405980070199007609c8015003a033401780e10042028c00381c501660404207850b2862009c3ea8105002641cc27b402f82ca4622013c007016600c401080a30b36004c0a48ffa803b00840518101003a02cc01380150bde00bc070871d047e004c00786d3015605845ab9245170e027475083490a2e05a2017c0210146005428a81010bde009c00e80b30e36097426592eb046a00bc0658517016208245ab80cf013a0d5a017c02101460cbc28a81011882203c3de871b0bde4bac082835107ae0f5403985d70efe1ddc39e839f07b2071a013c0210146040400a81a70bde1454011c6110186040438d802101462d5c894823525d6038200ec101003a008405181610362008c0a44021804202cc00981eb008e033419984c30156058409c80231c820052011c1110131008600380cd00260ccc09c8161004e02340118105005e008427c864101c251ec404879322b241640578287258e3432011c007019a004c29291d90156415c37c936f01c2302401180ae804f058409c8037020a009c37c9056806f146c00380cd002619048eb8036804f445c65880e1000e033400991d90156302401380ae806f040422886c30cb6146c00785670029008608080df004219040094021816200dc398802f01c21a9c01081010e361b34407879b0ff64c5c0464037894e02aa017c139047e003c01f40218666004a00ec40f0029004e00e8283005e004c0038b550042055400e89790082281419a814b006e010c4c392710f4a12cc3ae8b4301962d1c280815123d62caa021c2ff0b490106009897923b200de25f8092805f02b42648978804309f400ec0bf003a09fc074401d805e004c01080bf000e03c400780b70bde00dc05a816f0a2a09e400e80d90082024439c8517025a02647a64037816e004c00380f10042476407d850f001e052c9558091006e0076009814b017e001c07880b70bde03ac0e586a51c6e44344078099003a2cc40624041802600840a5802f000e06e403781c10096026409a8b86805f0b6c009802101d6001c078804123b202d493887a50f36010c18084b3005d010e16d80130042001c078804123b202d4938879f0fe605bc05f82ff016e145413c8e371882036404880f30a2e0d2438e404181d612fc07d4037865200fc11f80f2805f03bc009800701e2032c81884290121008e0fa802e804345c40754013a8aa052c0108023002603ca011c031003d004e01080ed03a20044078801306521a9c0a980b680430a0c009401f847e00fa009c0ed098a25e2003c0070082153c67580410e5e004c00f80050dae008200fc049006e01141c880430082001c007801f0e5e201c34d8023009a3384527404d8082003c28c801f21de049497081b50891012602180370082004c003800f0a32153c00f872f21de1c0c38580bd100e0b140e18d15024a1882022c0430082004c28c801f0e5e304c40380450e161a341d5867b060901160208519003e001c00980431826201c007854f0e5e1b9497b86af08d206bc20983e70a95010e0218013001e00dc00f8011060e089c1828c1321de4b8419e8f3704ee28d40d085e2808700dc00f839106ee062400294768027007c877804300820054003800f0026019c04e80451b46003c3248069044a44dc0c54045800e0104019813c80870104003800f0026019c00a8ce1010e0112009c0370722018400f90ef00260a0c81b4041803e1cbc008800f1d2100fe004825a807700fc0a64037803e43bc0dc40258b7e009200fc523006e005400f80090695007e00f8523001e45ec2c9872f0aaa068c01b80051622460416a4037803e195c5a980090a46095c6098007013a00540a087f6803f43bc291938c800f4f648778033001e007c00a800900de00dc48e8693000e11b423883cb1c05007ea01800f003e00240fb40378126102c03780370126102c027808f126a0164830403782d21102013c1f5071d0066099800b162100360238037003205e40cc81d5004e00ec292905706a6460c37e800d036d009e0bc8199067a0cfc192839104e6010a00cc019001e011c0bc81990072009c8eb90ad0df61bf40db811f01fa11cc0384027808e00dc0bc85250a36486400a802d004e01240214019808e05e40cc81f500323cdc0178525022201c201dc03b0506033408b80c88077272c08b8092806f01e45aa402f80ae42b437d86fd03fe09a413686a9010a3132012c0d702a900862c4819e803f00bc023801f02fa00840c1401f800a) (ReplayFast.packedGroup 5 0x26ac29082af001500361fa9115005a26c2001c003001200cc0068c13000a00cc001800d1826113c0c1800f0012078c0008017080900360098033000200341c08a7303da0ab4269400d801e002401982330306113c68f80148007000c1168013001200cc01e805f001a004610f81e103c6016402b8049008a205c4d84003802600cc0008003070229cc30f84d2800700cc0078001004e14844d5801900050036290800100ba0016003802e80070acc1c8400180060004116807700020014032801b0072095c0f190f9001200444d5802700c60144006803a800b000411680770002004c12b8033030600240f181e1043e007400289ab00c6005c0c8401d8306007c2458017810e00563248014801700cc95e4001800200cc004800b021e0052005c033257a000600085c10b860044009800f007e00a400e8037158e005c111800b008600ec3988023018e0b74037804b0232062201dc00f007500a6000822303c200a4029800f007e170c3388781067605ac8ee4029800200cc11180530ce2487c634804e8003003c0f081e3006600fc000802900c200b40268001089e445443184451cb500a60f0801100660004029867103f626ac227869f0d6e2494014403b8086015c024841f04c9007e00181e103c600248248011003e06e4031833c803f49d401d805500821c7c02840018056000200ec01f003900a612e802880c305c400e405d84ba040a005c00b0039016e371801c80b309cc00e405780ae0072029c25d031d014612e8178809b32a400e404999320072022ccbb0039010e89b801c8083097409c403b84da007201bc243003900b6120801c804300b4010403180d6198a013c9ab0a421b1c0864025804a059a000c0010043000c17d84c902c1007600a801d02724d5409b800702f2004c013810b234a12d43cf87f3050600842608e37009a157200ec0270082074420a8031006e4fec3ee87a700264694141801c806f00c401d8040806300c40208047008500c60208549006200dc0248051008a035428680da80a301042a48031006e0124013841503a24fec3ee87a7008a035400991a50039013e03591f48093001493340378082004401b4041804e0a0c069804100220114068804903ae004c00e80270bde12fc517855d09661a94026c0b901960372024d1d90aba12fc00e40458506009a020c01102f100ee2848014804f009c5818011004e2c0c003804115f9009e02289ef0092259c361803b23b22c040098027234a18f43cf87f3096a2bd40658adf09ce2be2024cafd098a259a022c9670142004c7938ade806f00dc021c4c512d500de02186a7008a028401b832902a6)) (q (ReplayFast.packedGroup 2 0xc03280090009002e00080330026002c1c0870d0c86003453982a109a5003600081e3001617143868ca3001e00fc0018039006a15f4810400b801e00fc0f1800300720004005801b0bca48bc015800d00ed002e005803300ee14840088001002a016c022401580020172008c00100ba0042005c0130066) (q (ReplayFast.packedGroup 1 0xc00780010b9a01a40108dfd001235cc17b8dda800b0094001c0030016001c0008033070200c2001c00b000e011c001800503a601ac62940058016) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31728 : (runProg 6 (evenMask 217) (s31728,get4 s31728 0) p31728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h44 h76 h82 h86 h88 h90 h94 h96 h98 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z5110 u90 90),Z961,Z961⟩,⟨(R u36 Z2035 36),(R Z5872 u120 120),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2806,Z6889,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),(R Z4721 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1201 24),(R Z5280 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2181,(R Z6256 u98 98),Z2181,Z2181⟩,⟨(R u44 Z3085 44),(R Z7122 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4870 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5506 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2358,(R Z6520 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7585 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R Z4984 u76 76),Z708,Z708⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5687,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2546 49),Z6739,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3557,(R Z7719 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4064 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z999 82),(R Z5159 u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6000,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u49 Z2921 49),(R Z6985 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4750 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1289,(R Z5304 u120 120),Z1289,Z1289⟩,⟨Z2241,(R Z6310 u98 98),Z2241,Z2241⟩,⟨(R Z3123 u108 108),Z7156,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z503,Z4899,Z503,Z503⟩,⟨(R Z1497 u94 94),(R Z5531 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2384,(R Z6559 u98 98),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z7643 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R Z5798 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2623 113),(R Z6782 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3616,(R Z7746 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4196,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1052 86),(R Z5187 u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2119,(R Z6062 u98 98),Z2119,Z2119⟩,⟨Z2984,Z7010,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z344 79),(R Z4781 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1363 u31 31),Z5431,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u44 Z2258 44),Z6416,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3175,(R (R Z7343 u94 94) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R Z562 u76 76),(R Z4920 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5573 u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6618,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z759 15),(R Z5050 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1935,(R (R Z5814 u102 102) u120 120),Z1935,Z1935⟩,⟨Z2682,Z6827,Z2682,Z2682⟩,⟨Z3684,Z7774,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z173,(R Z4600 u102 102),Z173,Z173⟩,⟨Z1167,(R Z5223 u90 90),Z1167,Z1167⟩,⟨Z2144,(R Z6130 u98 98),Z2144,Z2144⟩,⟨(R Z3017 u90 90),(R Z7096 u94 94),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4817 u90 90) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1398,(R Z5479 u102 102),Z1398,Z1398⟩,⟨Z2340,Z6468,Z2340,Z2340⟩,⟨Z3220,(R Z7443 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z658 79),(R Z4959 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1811,(R Z5621 u102 102),Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z6713,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7695 u94 94) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5071,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2006,(R Z5850 u120 120),Z2006,Z2006⟩,⟨(R u113 Z2738 113),Z6848,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3769,Z7829,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u81 81),(R Z5114 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u36 Z2041 36),Z5966,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2846 127),Z6899,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4736 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R Z5284 u102 102),Z1236,Z1236⟩,⟨(R Z2187 u98 98),Z6280,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3099,(R Z7128 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z455,(R Z4874 u102 102),Z455,Z455⟩,⟨Z1447,(R (R Z5512 u90 90) u102 102),Z1447,Z1447⟩,⟨Z2362,(R Z6530 u94 94),Z2362,Z2362⟩,⟨(R u127 Z3256 127),Z7611,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4989 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5692,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2569 113),Z6745,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3566,(R Z7730 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4088 u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,(R Z5163 u102 102),Z1006,Z1006⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z6992 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,(R Z4759 u102 102),Z300,Z300⟩,⟨Z1295,Z5309,Z1295,Z1295⟩,⟨(R u44 Z2246 44),Z6328,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3137 63),Z7162,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4904 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1504 32),(R (R Z5555 u90 90) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2393,(R Z6566 u98 98),Z2393,Z2393⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7648 u98 98),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5034 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R Z5802 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2634 113),Z6790,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R Z7752 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4400 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1059 86),(R Z5191 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2131,Z6090,Z2131,Z2131⟩,⟨Z2990,Z7015,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z359 24),Z4800,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1370,Z5442,Z1370,Z1370⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6434,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3196,(R Z7355 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u44 Z585 44),(R Z4925 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5579 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,Z6642,Z2454,Z2454⟩,⟨Z3378,Z7672,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5054 u76 76) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1939,(R Z5832 u120 120),Z1939,Z1939⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6835 u94 94),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3733,Z7795,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4644,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z5232 u90 90) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2148 44),Z6156,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3037 63),(R Z7108 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4821 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1404,Z5489,Z1404,Z1404⟩,⟨Z2345,Z6486,Z2345,Z2345⟩,⟨(R Z3227 u94 94),Z7458,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z671,(R Z4964 u76 76),Z671,Z671⟩,⟨(R Z1815 u100 100),(R Z5635 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2528 113),(R Z6721 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7702 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z917,(R Z5093 u102 102),Z917,Z917⟩,⟨Z2015,(R Z5857 u120 120),Z2015,Z2015⟩,⟨(R u113 Z2745 113),Z6855,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3810,Z7839,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z975 24),Z5131,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2045,Z5982,Z2045,Z2045⟩,⟨(R u127 Z2852 127),Z6974,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4742 u76 76) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,Z5294,Z1274,Z1274⟩,⟨Z2229,Z6288,Z2229,Z2229⟩,⟨Z3110,(R Z7133 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z470,(R Z4880 u120 120),Z470,Z470⟩,⟨(R Z1470 u31 31),(R Z5519 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2366,(R Z6538 u98 98),Z2366,Z2366⟩,⟨(R u127 Z3260 127),(R Z7634 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4999 u76 76) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u36 Z1837 36),(R Z5705 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6768 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3578,(R Z7734 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4104 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,Z5174,Z1016,Z1016⟩,⟨Z2096,Z6024,Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R Z6997 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1304,(R Z5418 u90 90),Z1304,Z1304⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6344,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3152 127),Z7170,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4909 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1512 32),(R Z5562 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2398 u102 102),Z6588,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3296 127),Z7653,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5040 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1927,(R Z5806 u102 102),Z1927,Z1927⟩,⟨Z2647,Z6817,Z2647,Z2647⟩,⟨Z3639,(R Z7757 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4416 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),Z5210,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2136,Z6100,Z2136,Z2136⟩,⟨Z3002,Z7021,Z3002,Z3002⟩⟩,⟨⟨(R u24 Z372 24),Z4807,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1388,Z5450,Z1388,Z1388⟩,⟨Z2319,Z6448,Z2319,Z2319⟩,⟨Z3201,Z7392,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),(R Z4931 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1723 36),(R Z5583 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2501 u108 108),Z6690,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3420,Z7685,Z3420,Z3420⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5059 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨Z2700,(R Z6839 u98 98),Z2700,Z2700⟩,⟨Z3756,Z7806,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,Z4676,Z194,Z194⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5239,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u44 Z2152 44),Z6234,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3051 127),Z7114,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4825 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z5493,Z1408,Z1408⟩,⟨Z2350,(R (R Z6494 u94 94) u98 98),Z2350,Z2350⟩,⟨(R u63 Z3233 63),(R Z7568 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,(R (R (R Z4970 u76 76) u90 90) u102 102),Z691,Z691⟩,⟨(R u36 Z1821 36),Z5652,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2534 113),Z6727,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R Z7709 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z941,Z5100,Z941,Z941⟩,⟨Z2027,Z5862,Z2027,Z2027⟩,⟨(R Z2775 u22 22),Z6865,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z987 24),Z5136,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u36 Z2049 36),(R Z5990 u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u24 Z2878 24),Z6980,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4746 u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5299,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),Z6300,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,Z7142,Z3119,Z3119⟩⟩,⟨⟨Z478,Z4888,Z478,Z478⟩,⟨Z1492,(R Z5526 u90 90),Z1492,Z1492⟩,⟨Z2377,(R Z6546 u98 98),Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z7639 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5022 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1885,(R Z5792 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2609 49),Z6775,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3596,(R Z7741 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4120 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1045 u22 22),Z5179,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2112,Z6038,Z2112,Z2112⟩,⟨Z2965,Z7001,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4775 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1311,(R Z5427 u90 90),Z1311,Z1311⟩,⟨(R u44 Z2254 44),(R Z6406 u94 94),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3163 127),Z7329,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4916 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5568 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6600,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,Z7663,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R Z5045 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1931,(R Z5810 u102 102),Z1931,Z1931⟩,⟨(R u36 Z2664 36),Z6821,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3668,(R Z7765 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4492,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5218,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u44 Z2140 44),Z6122,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3013 u90 90),Z7034,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z390,Z4811,Z390,Z390⟩,⟨Z1393,(R Z5475 u102 102),Z1393,Z1393⟩,⟨Z2329,(R Z6454 u98 98),Z2329,Z2329⟩,⟨Z3211,(R Z7424 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z647 79),(R Z4935 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1783,(R Z5589 u102 102),Z1783,Z1783⟩,⟨(R Z2505 u108 108),Z6702,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3452,(R (R Z7690 u94 94) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5067,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨(R u113 Z2727 113),(R Z6844 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3762,Z7817,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4696,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5254,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2156,Z6248,Z2156,Z2156⟩,⟨(R u127 Z3062 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4846 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1412 32),(R Z5500 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2354,(R Z6504 u94 94),Z2354,Z2354⟩,⟨(R u127 Z3248 127),(R Z7579 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R (R (R Z4976 u76 76) u90 90) u120 120),Z697,Z697⟩,⟨(R u36 Z1825 36),(R Z5676 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2541,Z6735,Z2541,Z2541⟩,⟨Z3525,(R Z7714 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z950,(R (R Z5106 u90 90) u102 102),Z950,Z950⟩,⟨(R u36 Z2031 36),(R Z5866 u120 120),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2779 u22 22),Z6878,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z962,(R Z5111 u90 90),Z962,Z962⟩,⟨(R u36 Z2036 36),Z5954,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2814 63),(R Z6891 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4732,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5281 u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6260,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3086,(R Z7124 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),(R Z4871 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5507 u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2359,(R Z6522 u94 94),Z2359,Z2359⟩,⟨(R u127 Z3253 127),(R Z7587 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,(R Z4985 u76 76),Z710,Z710⟩,⟨(R u36 Z1830 36),Z5689,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2547 49),Z6741,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3560,(R Z7727 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4068 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1000 82),(R Z5160 u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6004,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u49 Z2932 49),(R Z6986 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z287 86),Z4751,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1291,Z5306,Z1291,Z1291⟩,⟨(R u44 Z2243 44),(R Z6312 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3124,Z7159,Z3124,Z3124⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4901 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,(R (R Z5552 u90 90) u102 102),Z1499,Z1499⟩,⟨Z2386,(R Z6560 u98 98),Z2386,Z2386⟩,⟨(R u63 Z3270 63),(R Z7644 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5027 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R (R Z5799 u102 102) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6783 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3617,(R Z7747 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4244 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1053 86),Z5188,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2122,(R Z6064 u98 98),Z2122,Z2122⟩,⟨Z2986,Z7012,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z346 79),Z4782,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1364 u31 31),(R Z5434 u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6420,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3177,(R Z7346 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z579,(R Z4922 u76 76),Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5574 u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6624,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7669,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5051 u76 76) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1936,(R (R Z5815 u102 102) u120 120),Z1936,Z1936⟩,⟨Z2688,(R (R Z6829 u94 94) u98 98),Z2688,Z2688⟩,⟨Z3686,Z7778,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z179,(R Z4608 u102 102),Z179,Z179⟩,⟨Z1168,(R (R Z5226 u90 90) u102 102),Z1168,Z1168⟩,⟨Z2145,(R Z6132 u98 98),Z2145,Z2145⟩,⟨Z3018,(R Z7097 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z402 u88 88),(R Z4818 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u32 Z1399 32),(R Z5480 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2342,Z6478,Z2342,Z2342⟩,⟨Z3224,(R Z7444 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z659 79),(R Z4960 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),(R (R Z5622 u102 102) u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2525 113),Z6715,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R (R Z7696 u94 94) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5072,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2007,(R Z5851 u120 120),Z2007,Z2007⟩,⟨(R u113 Z2739 113),Z6849,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3771,Z7830,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u81 81),(R Z5118 u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u36 Z2042 36),Z5968,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2847 127),Z6929,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,(R (R Z4737 u76 76) u90 90),Z244,Z244⟩,⟨Z1259,Z5288,Z1259,Z1259⟩,⟨(R (R Z2188 u98 98) u108 108),Z6282,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3101,(R Z7129 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4875 u102 102),Z459,Z459⟩,⟨Z1452,(R Z5514 u90 90),Z1452,Z1452⟩,⟨Z2363,(R Z6532 u94 94),Z2363,Z2363⟩,⟨(R u127 Z3257 127),Z7614,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,(R Z4990 u76 76),Z719,Z719⟩,⟨(R u36 Z1834 36),Z5701,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6747,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3572,(R Z7731 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4092 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1010 82),(R Z5164 u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2084,Z6018,Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z6993 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4761,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,(R Z5310 u120 120),Z1298,Z1298⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6334,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3139 63),Z7167,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4906 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1506,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1506,Z1506⟩,⟨(R Z2395 u102 102),(R Z6568 u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7649 u98 98),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5036 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z5803 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2635 113),(R Z6807 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R Z7753 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4408 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z5192,Z1063,Z1063⟩,⟨Z2133,Z6092,Z2133,Z2133⟩,⟨Z2992,Z7018,Z2992,Z2992⟩⟩,⟨⟨(R u24 Z365 24),Z4801,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1371,(R Z5445 u102 102),Z1371,Z1371⟩,⟨Z2295,Z6436,Z2295,Z2295⟩,⟨Z3197,(R Z7359 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z586,(R (R Z4928 u76 76) u102 102),Z586,Z586⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5580 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,Z6660,Z2478,Z2478⟩,⟨Z3380,Z7674,Z3380,Z3380⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5055 u76 76) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1940,(R Z5835 u120 120),Z1940,Z1940⟩,⟨(R Z2697 u100 100),(R Z6836 u94 94),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3735,Z7799,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4652,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z5233 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2149 44),Z6158,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3045 127),Z7110,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R Z4822 u90 90),Z406,Z406⟩,⟨(R u32 Z1405 32),Z5490,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2347,Z6488,Z2347,Z2347⟩,⟨(R Z3228 u94 94),Z7470,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z688,(R Z4965 u76 76),Z688,Z688⟩,⟨Z1817,Z5636,Z1817,Z1817⟩,⟨(R u113 Z2530 113),Z6722,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3501,(R Z7705 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z935,Z5095,Z935,Z935⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨Z2750,Z6856,Z2750,Z2750⟩,⟨Z3813,Z7841,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z976 24),Z5132,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨(R Z2855 u120 120),Z6975,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4743 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1277,(R Z5295 u120 120),Z1277,Z1277⟩,⟨Z2230,Z6290,Z2230,Z2230⟩,⟨Z3112,(R Z7134 u98 98),Z3112,Z3112⟩⟩,⟨⟨Z471,Z4881,Z471,Z471⟩,⟨(R Z1471 u31 31),(R Z5520 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2367,(R Z6540 u98 98),Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z7635 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5000 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5706 u120 120),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2594,(R Z6769 u98 98),Z2594,Z2594⟩,⟨Z3589,(R Z7738 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4108 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1021 u88 88),(R Z5175 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2107,Z6026,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6998 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4770 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1307,(R Z5419 u90 90),Z1307,Z1307⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6346,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3153 127),Z7171,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4912 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1513 32),(R (R Z5563 u90 90) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2399 u102 102),Z6590,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7657,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5041 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1928,(R Z5807 u102 102),Z1928,Z1928⟩,⟨(R u36 Z2653 36),(R Z6818 u94 94),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3641,(R Z7758 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4419 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5213 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2137 44),Z6106,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3003,Z7025,Z3003,Z3003⟩⟩,⟨⟨Z380,Z4808,Z380,Z380⟩,⟨Z1389,(R Z5451 u120 120),Z1389,Z1389⟩,⟨Z2326,(R Z6450 u94 94),Z2326,Z2326⟩,⟨Z3203,Z7395,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),(R Z4932 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1737,(R (R Z5584 u90 90) u120 120),Z1737,Z1737⟩,⟨(R Z2502 u108 108),Z6696,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3432,Z7687,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),Z5061,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,Z5842,Z1944,Z1944⟩,⟨(R u49 Z2706 49),(R Z6840 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3758,Z7812,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1188 24),Z5240,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2153,Z6242,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z7115,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4829 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,Z5495,Z1409,Z1409⟩,⟨Z2351,(R (R Z6496 u94 94) u98 98),Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z7571,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R (R Z4972 u76 76) u90 90),Z692,Z692⟩,⟨(R u36 Z1822 36),(R Z5673 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2535 113),Z6728,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,(R Z7710 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z943,Z5101,Z943,Z943⟩,⟨Z2028,(R Z5863 u120 120),Z2028,Z2028⟩,⟨(R Z2776 u22 22),Z6866,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z988 24),Z5137,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2050,(R Z5992 u98 98),Z2050,Z2050⟩,⟨Z2880,(R (R Z6982 u94 94) u98 98),Z2880,Z2880⟩⟩,⟨⟨Z275,(R Z4747 u76 76),Z275,Z275⟩,⟨(R (R Z1285 u81 81) u90 90),Z5301,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2237 u108 108),Z6302,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),Z7148,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z483,(R Z4891 u120 120),Z483,Z483⟩,⟨(R Z1494 u94 94),(R Z5528 u90 90),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2378,(R Z6548 u98 98),Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R Z7640 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5023 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,(R (R Z5793 u102 102) u120 120),Z1894,Z1894⟩,⟨(R u49 Z2610 49),Z6776,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7742 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R Z1046 u22 22),Z5183,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2113,Z6054,Z2113,Z2113⟩,⟨Z2977,Z7006,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),Z4777,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R (R Z5428 u90 90) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2255 44),(R Z6408 u94 94),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3164 127),(R Z7332 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4917 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5569 u90 90) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6604,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,Z7664,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R Z5046 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1932,(R (R Z5811 u102 102) u120 120),Z1932,Z1932⟩,⟨Z2665,Z6822,Z2665,Z2665⟩,⟨Z3670,(R Z7766 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4500,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5219 u120 120),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2141,Z6124,Z2141,Z2141⟩,⟨(R Z3014 u90 90),Z7036,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z392,Z4812,Z392,Z392⟩,⟨Z1394,(R Z5476 u102 102),Z1394,Z1394⟩,⟨Z2330,Z6460,Z2330,Z2330⟩,⟨Z3214,Z7431,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),(R Z4936 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,(R Z5618 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2510 49),Z6706,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3454,(R (R Z7691 u94 94) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5068,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R Z5847 u120 120),Z2001,Z2001⟩,⟨(R u113 Z2731 113),(R Z6845 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3763,Z7819,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4704,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1192 24),(R Z5255 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2168,(R Z6250 u94 94),Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R Z7119 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1413 32),Z5502,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2355,(R Z6510 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R Z7581 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R (R Z4977 u76 76) u90 90),Z702,Z702⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5677 u102 102) u120 120),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2542 49),Z6736,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3546,(R Z7715 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z951,(R Z5107 u90 90),Z951,Z951⟩,⟨Z2032,(R Z5867 u120 120),Z2032,Z2032⟩,⟨(R u86 Z2788 86),Z6880,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u81 81),(R (R Z5112 u90 90) u120 120),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2038,Z5956,Z2038,Z2038⟩,⟨(R u63 Z2815 63),Z6893,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4733 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5282 u102 102) u120 120),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6262,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u44 Z3087 44),(R Z7125 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4872 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5508,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2360,(R Z6526 u94 94),Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R Z7594 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,(R Z4987 u76 76),Z712,Z712⟩,⟨(R u36 Z1831 36),(R Z5690 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2549 49),Z6742,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,(R Z7728 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4072 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,(R Z5161 u102 102),Z1004,Z1004⟩,⟨(R (R Z2081 u100 100) u120 120),Z6008,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2940 113),(R Z6989 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4753,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1292,(R Z5307 u120 120),Z1292,Z1292⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6320,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3127 63),Z7160,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4902 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1501 32),(R (R Z5553 u90 90) u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2387,(R Z6562 u98 98),Z2387,Z2387⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7645 u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5028 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),(R Z5800 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2632 113),Z6784,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7750 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4356,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1057 86),Z5189,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2125,Z6068,Z2125,Z2125⟩,⟨Z2987,Z7013,Z2987,Z2987⟩⟩,⟨⟨Z353,Z4783,Z353,Z353⟩,⟨(R Z1366 u31 31),Z5439,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6422,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3194,(R Z7349 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4923 u76 76) u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5577 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6628,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,Z7670,Z3372,Z3372⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5052 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1937,(R Z5816 u102 102),Z1937,Z1937⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6830 u94 94),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3697,Z7779,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4616 u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1174,(R Z5228 u90 90),Z1174,Z1174⟩,⟨Z2146,Z6136,Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z7104,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4819 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u32 Z1400 32),(R Z5485 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2343,Z6480,Z2343,Z2343⟩,⟨(R Z3225 u94 94),(R Z7446 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4962 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),(R Z5623 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2526 113),Z6719,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7697 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z5088 u90 90),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2009,Z5852,Z2009,Z2009⟩,⟨(R u113 Z2743 113),Z6853,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3773,Z7831,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),Z5126,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z2043 36),Z5978,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2849 127),(R Z6971 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,(R Z4738 u76 76),Z247,Z247⟩,⟨Z1260,(R Z5289 u120 120),Z1260,Z1260⟩,⟨Z2189,Z6284,Z2189,Z2189⟩,⟨Z3106,(R Z7130 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z460,Z4876,Z460,Z460⟩,⟨(R Z1468 u31 31),(R Z5517 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2364,(R Z6534 u98 98),Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z7617,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4993 u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5702 u120 120),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2572 113),Z6764,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3574,(R Z7732 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4096 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1011 82),(R Z5169 u120 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2089,Z6020,Z2089,Z2089⟩,⟨(R u113 Z2952 113),(R Z6994 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4765 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1300,(R Z5311 u120 120),Z1300,Z1300⟩,⟨(R u44 Z2248 44),Z6336,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3140 63),Z7168,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4907 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1507,(R (R Z5557 u90 90) u102 102),Z1507,Z1507⟩,⟨(R Z2396 u102 102),Z6572,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7650 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5038 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1925,(R (R Z5804 u102 102) u120 120),Z1925,Z1925⟩,⟨(R u113 Z2636 113),Z6811,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3635,(R Z7755 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4413 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,(R Z5208 u90 90),Z1065,Z1065⟩,⟨Z2134,Z6096,Z2134,Z2134⟩,⟨Z2994,Z7019,Z2994,Z2994⟩⟩,⟨⟨(R u24 Z369 24),(R Z4804 u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1375,Z5447,Z1375,Z1375⟩,⟨Z2300,Z6438,Z2300,Z2300⟩,⟨Z3199,Z7380,Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4929 u76 76),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5581 u90 90) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2494,Z6668,Z2494,Z2494⟩,⟨Z3417,Z7683,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),(R Z5056 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1941,Z5839,Z1941,Z1941⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6837 u94 94),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3738,Z7800,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4660,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z5234 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2150 44),Z6164,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3049 127),Z7111,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4823 u90 90) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1406 32),(R Z5491 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2348,Z6490,Z2348,Z2348⟩,⟨(R Z3229 u94 94),Z7471,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z689,(R (R Z4966 u76 76) u90 90),Z689,Z689⟩,⟨(R u36 Z1819 36),(R Z5647 u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2531 113),Z6723,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R Z7706 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z938,Z5098,Z938,Z938⟩,⟨Z2024,Z5859,Z2024,Z2024⟩,⟨Z2753,Z6860,Z2753,Z2753⟩,⟨Z3814,Z7851,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z977 24),Z5134,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u36 Z2047 36),(R Z5986 u94 94),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u24 Z2872 24),Z6978,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4744 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1280,Z5296,Z1280,Z1280⟩,⟨Z2231,Z6292,Z2231,Z2231⟩,⟨Z3115,(R Z7135 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z472,Z4885,Z472,Z472⟩,⟨Z1490,(R (R Z5523 u90 90) u102 102),Z1490,Z1490⟩,⟨Z2368,(R Z6542 u98 98),Z2368,Z2368⟩,⟨(R u127 Z3262 127),(R Z7636 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5001 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6771,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,(R Z7739 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4112 u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5176,Z1023,Z1023⟩,⟨Z2108,Z6028,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6999 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4771,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1309 u18 18),(R (R Z5422 u90 90) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 Z2252 44),Z6348,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3154 127),Z7172,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4914 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1516 32),(R Z5564 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2400 u102 102),Z6592,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3317,Z7658,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z5043 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,(R (R Z5808 u102 102) u120 120),Z1929,Z1929⟩,⟨Z2656,(R Z6819 u98 98),Z2656,Z2656⟩,⟨Z3661,(R Z7763 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z139,Z4456,Z139,Z139⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5215,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2138 44),Z6110,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3005,Z7031,Z3005,Z3005⟩⟩,⟨⟨Z383,Z4809,Z383,Z383⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨Z2327,(R Z6451 u94 94),Z2327,Z2327⟩,⟨Z3208,Z7396,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R Z4933 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R (R Z5585 u90 90) u120 120),Z1765,Z1765⟩,⟨(R Z2503 u108 108),Z6698,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3434,(R (R Z7688 u94 94) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z788 79),(R Z5064 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1945,Z5843,Z1945,Z1945⟩,⟨(R u49 Z2707 49),(R Z6841 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3759,Z7813,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),Z5245,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2154,Z6244,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z7116,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4835 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,(R Z5496 u120 120),Z1410,Z1410⟩,⟨Z2352,(R Z6500 u94 94),Z2352,Z2352⟩,⟨(R u63 Z3238 63),Z7577,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,(R (R Z4973 u76 76) u90 90),Z694,Z694⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5674 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2537 113),Z6729,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,(R Z7711 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z948,(R Z5102 u90 90),Z948,Z948⟩,⟨Z2029,Z5864,Z2029,Z2029⟩,⟨(R Z2777 u22 22),Z6867,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4036,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z989 24),(R Z5157 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2065,Z5994,Z2065,Z2065⟩,⟨Z2912,(R Z6983 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4748 u76 76) u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5302,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),(R Z6306 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),Z7150,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z484,(R Z4895 u120 120),Z484,Z484⟩,⟨(R Z1495 u94 94),(R (R Z5529 u90 90) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2380,(R Z6556 u98 98),Z2380,Z2380⟩,⟨(R u63 Z3267 63),(R Z7641 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5024 u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R Z5796 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2621 113),Z6777,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R Z7744 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),(R Z5184 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2115,(R Z6058 u94 94),Z2115,Z2115⟩,⟨Z2978,Z7007,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z4779,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,(R Z5429 u90 90),Z1343,Z1343⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6410 u98 98),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3165 127),Z7336,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4918 u76 76) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5570 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,Z7665,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R Z5047 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,(R Z5812 u102 102),Z1933,Z1933⟩,⟨(R u36 Z2666 36),Z6825,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3677,(R Z7767 u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4508,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2142,(R Z6126 u94 94),Z2142,Z2142⟩,⟨(R Z3015 u90 90),Z7065,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z394,(R Z4813 u90 90),Z394,Z394⟩,⟨(R u32 Z1395 32),(R Z5477 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2331,Z6464,Z2331,Z2331⟩,⟨Z3215,(R (R Z7434 u94 94) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4952 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,(R Z5619 u102 102),Z1809,Z1809⟩,⟨(R u49 Z2514 49),Z6710,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R (R Z7693 u94 94) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5069,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,Z5848,Z2002,Z2002⟩,⟨(R u113 Z2732 113),(R Z6846 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3764,Z7820,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5277 u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2169,(R Z6252 u94 94),Z2169,Z2169⟩,⟨Z3068,(R Z7120 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),(R Z4868 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z5503 u120 120),Z1414,Z1414⟩,⟨Z2356,(R Z6512 u94 94),Z2356,Z2356⟩,⟨(R u127 Z3250 127),(R Z7582 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R (R Z4978 u76 76) u90 90),Z704,Z704⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5678 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2543 49),(R Z6737 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3547,(R Z7716 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z952,(R Z5108 u90 90),Z952,Z952⟩,⟨Z2033,(R Z5869 u120 120),Z2033,Z2033⟩,⟨(R u86 Z2797 86),Z6881,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z965 u81 81),(R Z5113 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨(R u63 Z2826 63),Z6894,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4734 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5283 u102 102),Z1235,Z1235⟩,⟨(R (R Z2186 u98 98) u108 108),Z6278,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u44 Z3091 44),(R Z7127 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4873 u102 102) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5509 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2361,(R Z6528 u94 94),Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R Z7596 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R (R Z4988 u76 76) u120 120),Z715,Z715⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5691,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2568 113),Z6744,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3564,(R Z7729 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4076 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z5162 u102 102) u120 120),Z1005,Z1005⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6014,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2943 113),(R Z6990 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4754 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1294,Z5308,Z1294,Z1294⟩,⟨(R u44 Z2245 44),Z6326,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3128 63),Z7161,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4903,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1503 32),(R (R Z5554 u90 90) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2390,(R Z6564 u98 98),Z2390,Z2390⟩,⟨(R u63 Z3272 63),(R Z7646 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5033 u76 76) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),(R Z5801 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2633 113),Z6786,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R Z7751 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4360 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1058 86),(R Z5190 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2130,Z6088,Z2130,Z2130⟩,⟨Z2989,Z7014,Z2989,Z2989⟩⟩,⟨⟨(R u24 Z356 24),(R Z4799 u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1369,(R Z5440 u120 120),Z1369,Z1369⟩,⟨(R u44 Z2261 44),Z6428,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3195,(R Z7350 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u44 Z581 44),(R Z4924 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5578 u90 90) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6638,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3376,Z7671,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z762 15),(R Z5053 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1938,(R Z5820 u120 120),Z1938,Z1938⟩,⟨(R Z2695 u120 120),(R Z6832 u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3703,Z7781,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4636,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R Z5231 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2147 44),Z6140,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3025 63),(R Z7107 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4820 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u32 Z1401 32),Z5488,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2344,Z6482,Z2344,Z2344⟩,⟨(R Z3226 u94 94),(R Z7450 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z669,(R (R Z4963 u76 76) u120 120),Z669,Z669⟩,⟨(R Z1814 u100 100),(R Z5624 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2527 113),(R Z6720 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R Z7698 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5090,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R u113 Z2744 113),Z6854,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3774,Z7832,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5129 u102 102),Z970,Z970⟩,⟨Z2044,Z5980,Z2044,Z2044⟩,⟨(R u127 Z2850 127),(R Z6972 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,(R Z4739 u76 76),Z262,Z262⟩,⟨Z1273,Z5292,Z1273,Z1273⟩,⟨(R u44 Z2191 44),Z6286,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3108,(R Z7131 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z462,Z4879,Z462,Z462⟩,⟨(R Z1469 u31 31),(R (R Z5518 u90 90) u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2365,(R Z6536 u98 98),Z2365,Z2365⟩,⟨(R u127 Z3259 127),(R (R Z7633 u94 94) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4995 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5704,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6767,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3575,(R Z7733 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4100 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1012 82),Z5173,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2095,Z6022,Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R Z6995 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4767,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1301,Z5312,Z1301,Z1301⟩,⟨(R u44 Z2249 44),Z6338,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3151 127),Z7169,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R Z4908 u76 76),Z512,Z512⟩,⟨Z1510,(R (R Z5558 u90 90) u102 102),Z1510,Z1510⟩,⟨Z2397,Z6576,Z2397,Z2397⟩,⟨(R u127 Z3293 127),(R Z7651 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5039 u76 76) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1926,(R Z5805 u102 102),Z1926,Z1926⟩,⟨Z2645,Z6815,Z2645,Z2645⟩,⟨Z3637,(R Z7756 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4415 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,Z5209,Z1069,Z1069⟩,⟨Z2135,Z6098,Z2135,Z2135⟩,⟨Z2997,Z7020,Z2997,Z2997⟩⟩,⟨⟨(R u24 Z370 24),Z4806,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1382,Z5449,Z1382,Z1382⟩,⟨Z2318,Z6444,Z2318,Z2318⟩,⟨Z3200,Z7381,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),(R Z4930 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5582 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2495,Z6672,Z2495,Z2495⟩,⟨Z3418,Z7684,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),Z5058,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R Z5840 u120 120),Z1942,Z1942⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6838 u94 94),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3739,Z7801,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4668,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1181,(R Z5238 u102 102),Z1181,Z1181⟩,⟨(R u44 Z2151 44),Z6168,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3050 127),Z7112,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4824 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1407 32),Z5492,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2349,Z6492,Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R Z7567 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R (R Z4967 u76 76) u90 90),Z690,Z690⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5650 u120 120),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2532 113),Z6724,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,(R Z7708 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z940,(R Z5099 u120 120),Z940,Z940⟩,⟨Z2025,(R Z5860 u120 120),Z2025,Z2025⟩,⟨Z2767,Z6861,Z2767,Z2767⟩,⟨Z3816,Z7852,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z5135 u120 120),Z980,Z980⟩,⟨(R u36 Z2048 36),(R Z5988 u94 94),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u24 Z2875 24),Z6979,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4745 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5297,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R Z3118 u108 108),(R Z7136 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z475,(R Z4886 u120 120),Z475,Z475⟩,⟨Z1491,(R Z5525 u90 90),Z1491,Z1491⟩,⟨Z2375,(R Z6544 u98 98),Z2375,Z2375⟩,⟨(R u127 Z3263 127),(R Z7637 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5021 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R Z5789 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2598 49),Z6773,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R Z7740 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4116 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1044 u22 22),Z5177,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2110,Z6032,Z2110,Z2110⟩,⟨Z2961,(R Z7000 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),Z4772,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1310 u18 18),(R Z5424 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6402,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3162 127),Z7304,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4915 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R Z5566 u90 90),Z1519,Z1519⟩,⟨Z2401,Z6596,Z2401,Z2401⟩,⟨Z3319,Z7660,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5044 u76 76) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1930,(R Z5809 u102 102),Z1930,Z1930⟩,⟨(R u36 Z2659 36),Z6820,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3666,(R Z7764 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨(R u86 Z1112 86),Z5216,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2139 44),Z6120,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3008,Z7032,Z3008,Z3008⟩⟩,⟨⟨Z386,(R Z4810 u120 120),Z386,Z386⟩,⟨Z1392,(R Z5474 u102 102),Z1392,Z1392⟩,⟨Z2328,(R Z6452 u94 94),Z2328,Z2328⟩,⟨Z3209,(R Z7423 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4934 u76 76) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1770 36),(R Z5586 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2504,Z6700,Z2504,Z2504⟩,⟨Z3451,(R (R Z7689 u94 94) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),Z5066,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1950,(R Z5844 u120 120),Z1950,Z1950⟩,⟨(R u49 Z2719 49),(R Z6842 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3761,Z7815,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4692,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5249 u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2155,Z6246,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z7117,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4840 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1411 32),Z5497,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2353,(R Z6502 u94 94),Z2353,Z2353⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7578 u94 94) u98 98),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z695,(R (R Z4975 u76 76) u90 90),Z695,Z695⟩,⟨(R u36 Z1824 36),(R Z5675 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6732,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3524,(R Z7712 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z949,(R Z5103 u90 90),Z949,Z949⟩,⟨Z2030,Z5865,Z2030,Z2030⟩,⟨(R Z2778 u22 22),Z6868,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4052 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z998 82),(R Z5158 u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5996,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u49 Z2920 49),(R Z6984 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4749 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1287 u81 81),Z5303,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2240 u108 108),(R Z6308 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z7155,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z492,(R Z4898 u120 120),Z492,Z492⟩,⟨(R Z1496 u94 94),(R Z5530 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2381,(R Z6558 u98 98),Z2381,Z2381⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7642 u94 94),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5025 u76 76) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1897,(R Z5797 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2622 113),Z6778,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,(R Z7745 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),Z5186,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2116,(R Z6060 u94 94),Z2116,Z2116⟩,⟨Z2981,Z7009,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z343 79),Z4780,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1362 u31 31),(R Z5430 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6412 u98 98),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3166 127),Z7340,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4919 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5571 u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6616,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7666,Z3327,Z3327⟩⟩,⟨⟨Z758,(R Z5049 u76 76),Z758,Z758⟩,⟨Z1934,(R Z5813 u102 102),Z1934,Z1934⟩,⟨(R u36 Z2667 36),Z6826,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3680,(R Z7768 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z162,(R Z4593 u102 102),Z162,Z162⟩,⟨(R u24 Z1130 24),(R Z5222 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2143,(R Z6128 u94 94),Z2143,Z2143⟩,⟨(R Z3016 u90 90),Z7095,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z397,(R Z4814 u90 90),Z397,Z397⟩,⟨Z1397,(R (R Z5478 u102 102) u120 120),Z1397,Z1397⟩,⟨Z2339,Z6466,Z2339,Z2339⟩,⟨Z3217,(R Z7437 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4957 u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1810,(R Z5620 u102 102),Z1810,Z1810⟩,⟨(R u49 Z2518 49),Z6712,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R (R Z7694 u94 94) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5070 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,Z5849,Z2004,Z2004⟩,⟨(R u113 Z2733 113),(R Z6847 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3765,Z7828,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4720,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5278 u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2172,(R Z6254 u98 98),Z2172,Z2172⟩,⟨Z3071,(R Z7121 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4869 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1429,Z5504,Z1429,Z1429⟩,⟨Z2357,(R Z6518 u94 94),Z2357,Z2357⟩,⟨(R u127 Z3251 127),(R Z7584 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R (R Z4982 u76 76) u102 102),Z706,Z706⟩,⟨(R u36 Z1828 36),(R Z5679 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2544 49),(R Z6738 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,(R Z7717 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z960,(R Z5109 u90 90),Z960,Z960⟩,⟨Z2034,(R Z5870 u120 120),Z2034,Z2034⟩,⟨(R (R Z2800 u102 102) u120 120),Z6882,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31728 ok31728)
