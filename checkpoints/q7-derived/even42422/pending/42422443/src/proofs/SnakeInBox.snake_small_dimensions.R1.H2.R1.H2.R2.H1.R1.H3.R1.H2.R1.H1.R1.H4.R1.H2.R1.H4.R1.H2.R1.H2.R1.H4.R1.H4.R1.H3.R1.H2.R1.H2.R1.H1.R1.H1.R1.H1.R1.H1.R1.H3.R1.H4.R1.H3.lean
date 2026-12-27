import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s22878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981877088682983464) (lf 57349) (lf 57349)) (node (lf 8929061901273685835922) (lf 8855220874082240544808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978131) (lf 122607492628530) (lf 67626206978131) (lf 67626206978131)) (node (lf 974959) (lf 7231952432688632627242) (lf 974959) (lf 974959))) (node (node (lf 5435957257) (lf 1008922877850550356) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150619963546) (lf 113262180548666) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 122608834805830) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 1062950674377703480) (lf 3522847) (lf 3522847))) (node (node (lf 10478164982626875818004) (lf 954865381221548048) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035945575395639430) (lf 1008919574282502222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441399517284) (lf 1099008059235991647) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342675)) (node (node (lf 7046766631) (lf 1080969471201902616) (lf 7046766631) (lf 7046766631)) (node (lf 48933972369429) (lf 860288693830090772) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461525) (lf 7453313349478921994260) (lf 139104664461525) (lf 139104664461525)) (lf 123156241842243))) (node (node (node (lf 172037) (lf 954870335600754742) (lf 172037) (lf 172037)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 1004418177973239864) (lf 53332555767837) (lf 53332555767837)) (node (lf 1827007) (lf 9002857882564526833714) (lf 1827007) (lf 1827007))) (node (node (lf 1220629) (lf 1135039058432458864) (lf 1220629) (lf 1220629)) (node (lf 16980123837) (lf 138551351017536) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 1044946171204460618) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 972885277557784644) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 1080977167783411728) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 8855446081551400173658) (lf 1941707) (lf 1941707)) (node (lf 16175194347) (lf 6789149491433807593480) (lf 16175194347) (lf 16175194347)) (lf 3473761)) (node (node (lf 101166412513416) (lf 1135024762163740696) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135043605) (lf 1062954525352886292) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 8707709960891962720276) (lf 66528305946681) (lf 66528305946681)) (lf 123158389325840))) (node (node (node (lf 13355835527) (lf 1080971125435793466) (lf 13355835527) (lf 13355835527)) (node (lf 4362543159) (lf 864786794020339758) (lf 4362543159) (lf 4362543159)) (node (lf 53332555800657) (lf 122608163717180) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248952513) (lf 7969840217733447778360) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159251) (lf 102258473926672) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151776) (lf 117661971955796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 129755190755408) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 972888576092667978) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 229400) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998018190) (lf 860285394489851912) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194641) (lf 7969876220142187741192) (lf 7584194641) (lf 7584194641)) (lf 3195245)) (node (node (lf 1941693) (lf 1080959575597105180) (lf 1941693) (lf 1941693)) (node (lf 1098997070629994644) (lf 1004418176765280294) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16846315739) (lf 1062930883168305172) (lf 16846315739) (lf 16846315739)) (lf 119859854393368))) (node (node (node (lf 2885804043) (lf 14228676692) (lf 2885804043) (lf 2885804043)) (node (lf 105565532897448) (lf 1135002771931463726) (lf 105565532897448) (lf 105565532897448)) (node (lf 843843) (lf 122608700588100) (lf 843843) (lf 843843)) (node (lf 3227925) (lf 7748542339243313807416) (lf 3227925) (lf 3227925))) (node (node (lf 84628054252200188107210760) (lf 92367030124560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15369674949) (lf 15033368672) (lf 15369674949) (lf 15369674949)) (node (lf 131957033566376) (lf 122610042765400) (lf 131957033566376) (lf 131957033566376)) (node (lf 3244363) (lf 1062968266563747928) (lf 3244363) (lf 3244363))) (node (node (lf 10847144912192706764806) (lf 864786790262095896) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 102158438020456222074355730) (lf 74773166784520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111830139851395719213236274) (lf 747678908178284564) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3506553)) (node (node (lf 7583686673) (lf 983068) (lf 7583686673) (lf 7583686673)) (node (lf 66526963769431) (lf 860288695843356722) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245805) (lf 7231952430489609371686) (lf 139105067245805) (lf 139105067245805)) (lf 116561319460892)))) (node (node (node (node (lf 155655) (lf 864786796906020910) (lf 155655) (lf 155655)) (node (lf 4094058517) (lf 7822284270745919422504) (lf 4094058517) (lf 4094058517)) (node (lf 1126021967331868874) (lf 1062972119552196658) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105591) (lf 9002857878166480322602) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 1135024764781297750) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026781) (lf 131953878499386) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 1062958370959122502) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 882808886426894396) (lf 3260709) (lf 3260709))) (node (node (lf 10478164998020239958036) (lf 963875879145439248) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12175328519692063694914) (lf 8265123246295321624660) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 6789068426640514777096) (lf 16175177957) (lf 16175177957)) (lf 3539287)) (node (node (lf 57727112241161) (lf 14362001432) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 891794096455729172) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706416615636) (lf 828743701471100948) (lf 134706416615636) (lf 134706416615636)) (lf 107214061027344))) (node (node (node (lf 1006706695) (lf 1080963977066709046) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407757334) (lf 8855419032465845207080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839366271999406669852) (lf 1044957721445335096) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067553) (lf 9002902918560800620594) (lf 8658067553) (lf 8658067553))) (node (node (lf 5704458261) (lf 95660598820880) (lf 5704458261) (lf 5704458261)) (node (lf 516151) (lf 8855392024062220468288) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1099000918181838922) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 972885277826285636) (lf 3506487) (lf 3506487))) (node (node (lf 1269903) (lf 1008923970718318608) (lf 1269903) (lf 1269903)) (node (lf 44535523139655) (lf 1135026961187274842) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 7969759126551875895304) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 127555698237576) (lf 1080987063388209176) (lf 127555698237576) (lf 127555698237576)) (node (lf 134704470319301) (lf 1099000914557960212) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 882786896999645204) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 138549404860432))) (node (node (node (lf 7305658333200028598407) (lf 1135014320964337722) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558553) (lf 123156980039726) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095537184) (lf 891820484734795844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 7969876246530466807864) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 116553869918224) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 14228062292) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 134148203995216) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227973) (lf 9002983996548232970314) (lf 3227973) (lf 3227973))) (node (node (lf 4362346513) (lf 123151744991256) (lf 4362346513) (lf 4362346513)) (node (lf 62127843434513) (lf 882810539452432392) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 9002893888271801679880) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342701)) (node (node (lf 7449468967) (lf 1080963973643681820) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1044957720237375526) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846119099) (lf 9002956945263654748180) (lf 16846119099) (lf 16846119099)) (lf 13087211544))) (node (node (node (lf 3154255887) (lf 14631329882) (lf 3154255887) (lf 3154255887)) (node (lf 12886417576) (lf 113261912113206) (lf 12886417576) (lf 12886417576)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 9002920936257845018680) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 963865983540641808) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 16912449656) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960491) (lf 1062972122102333528) (lf 7449960491) (lf 7449960491)) (node (lf 3539279) (lf 1099008059235991644) (lf 3539279) (lf 3539279))) (node (node (lf 100616656707719) (lf 95665565057048) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361361107) (lf 1044957718224109576) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 7231889370199221420052) (lf 16443662515) (lf 16443662515)) (lf 3375485)) (node (node (lf 7583834129) (lf 981901273039798300) (lf 7583834129) (lf 7583834129)) (node (lf 53332287332377) (lf 1004410480989077554) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664527037) (lf 828753597075750950) (lf 139104664527037) (lf 139104664527037)) (lf 123151745310748)))) (node (node (node (node (lf 1335431) (lf 954870335063883822) (lf 1335431) (lf 1335431)) (node (lf 499769) (lf 113260972589096) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 860290895269298232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 6936804531906789441586) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 1135026965952036954) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 9298239979323086733370) (lf 68723570860061) (lf 68723570860061)) (node (lf 893029) (lf 111063492853834) (lf 893029) (lf 893029)) (node (lf 3309863) (lf 1044938474622943292) (lf 3309863) (lf 3309863))) (node (node (lf 778273) (lf 13825064976) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 9298167936022699835476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 666607517010395144) (lf 16980484325) (lf 16980484325)) (lf 3178845)) (node (node (lf 3825541129) (lf 983064) (lf 3825541129) (lf 3825541129)) (node (lf 64327672078421) (lf 122605479264276) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 7231970434992514236436) (lf 7986667575) (lf 7986667575)) (lf 107215269134352))) (node (node (node (lf 4764852231) (lf 864793393975787578) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 1099000916973879352) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 8560262125584258891826) (lf 8658034753) (lf 8658034753))) (node (node (lf 14228299922) (lf 196624) (lf 14228299922) (lf 14228299922)) (node (lf 1564855) (lf 9298239982621621616704) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 118753631862864) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 9003074065242245660740) (lf 3440955) (lf 3440955))) (node (node (lf 1826967) (lf 1080987063388209168) (lf 1826967) (lf 1826967)) (node (lf 61028197556295) (lf 122606687084582) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 6936804508817045258248) (lf 16040714415) (lf 16040714415)) (lf 3309923)) (node (node (lf 1342130966965346314) (lf 1135039055815114776) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 119311307415701) (lf 1004403883113906214) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 9002902902068126203924) (lf 2056315) (lf 2056315)) (lf 102265520603160))) (node (node (node (lf 9740061023700435124228) (lf 981890282822516800) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362543129) (lf 8265096203806836424750) (lf 4362543129) (lf 4362543129)) (node (lf 123709958062240) (lf 107764957970500) (lf 123709958062240) (lf 123709958062240)) (node (lf 3318163) (lf 7453376419664914595896) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 8053293072) (lf 48930482233365) (lf 48930482233365)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040680) (lf 122609640112210) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162439) (lf 1062968266563715152) (lf 3162439) (lf 3162439))) (node (node (lf 15033958561) (lf 864783491727163416) (lf 15033958561) (lf 15033958561)) (node (lf 1728595) (lf 1004411577682149384) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 972852292477452296) (lf 140753663541480) (lf 140753663541480)) (lf 3539315)) (node (node (lf 1071961176664260774) (lf 954868679756480540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 860285396771553322) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889492573) (lf 9002983966861419020308) (lf 70926889492573) (lf 70926889492573)) (lf 100066497314844))) (node (node (node (lf 5301985295) (lf 1335416) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 909835989198389318) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1062950674377605176) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957988797898440714) (lf 864791188308672528) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12027736546106338197510) (lf 8043744299713359953998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 129749620613212) (lf 16040943787) (lf 16040943787)) (lf 3260753)) (node (node (lf 8486322024707362447522) (lf 1080963973643681816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8043744303020015894674) (lf 1098983321566609416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7231925398996240449556) (lf 2007157) (lf 2007157)) (lf 3506557)) (node (node (lf 102816619585683) (lf 1008926169741606940) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691792317210438565912) (lf 1004413779524010034) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153060609606910140) (lf 882796792604295206) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 13087211548)))) (node (node (node (node (lf 106663500726406) (lf 95668451344430) (lf 106663500726406) (lf 106663500726406)) (node (lf 499733) (lf 123156577386536) (lf 499733) (lf 499733)) (node (lf 68725718605909) (lf 909828284765167672) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 7969822200036403380274) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 123158389522528) (lf 12013756563) (lf 12013756563)) (node (lf 8389107741) (lf 119859653066816) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 972888576562495562) (lf 15906709733) (lf 15906709733)) (node (lf 3326257) (lf 9002983988851651575868) (lf 3326257) (lf 3326257))) (node (node (lf 778263) (lf 15033171984) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 981902374564741206) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 101716168335497) (lf 1008919572671741976) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327403610133) (lf 81370236551188) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 7748479269057321205780) (lf 16577781943) (lf 16577781943)) (lf 116561319460880))) (node (node (node (lf 10134560903) (lf 927848738104918074) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 102266258800686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 909830485197799484) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 9003056040948131495986) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691192343) (lf 8053260304) (lf 3691192343) (lf 3691192343)) (node (lf 106115557171361) (lf 123159127523406) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257831) (lf 14966030416) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 9002956972751445442630) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 1135039055815114768) (lf 1318945) (lf 1318945)) (node (lf 131405532684431) (lf 860268901815189512) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 7969840191345168711688) (lf 62129856946257) (lf 62129856946257)) (lf 3228009)) (node (node (lf 1053944579064422562) (lf 819750793317302300) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 972894631594852500) (lf 1004411579695415334) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980599027) (lf 9002920916466635718676) (lf 16980599027) (lf 16980599027)) (lf 1597464))) (node (node (node (lf 1122438) (lf 105564055994432) (lf 1122438) (lf 1122438)) (node (lf 8120639513) (lf 1008901982096457774) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 1004418178778546244) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 891813887463702584) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846089) (lf 11274616848) (lf 48932092846089) (lf 48932092846089)) (node (lf 1459212463387459588) (lf 131956025983066) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131957033582820) (lf 1062972121699680338) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293511) (lf 972892974407680082) (lf 3293511) (lf 3293511))) (node (node (lf 160535408869380) (lf 981877083783626776) (lf 160535408869380) (lf 160535408869380)) (node (lf 102158438020456222141603906) (lf 945830694914506760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 9003074032256896827400) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 3154452497) (lf 14362001436) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061472918) (lf 1004421475568648234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 9003074038853966594068) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 105564055535644))) (node (node (node (lf 113261375774854) (lf 1008919577168183374) (lf 113261375774854) (lf 113261375774854)) (node (lf 138001394393267) (lf 8855446061760190873654) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 122608834707526) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 9002956965054864048184) (lf 3359007) (lf 3359007))) (node (node (lf 119859250946194) (lf 1080963973643681808) (lf 119859250946194) (lf 119859250946194)) (node (lf 118211393151111) (lf 9298122896727891165262) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 1062977062656868447) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195219)) (node (node (lf 1384489) (lf 102262634922008) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 1004396185324437524) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 9002812830075578630164) (lf 8121131093) (lf 8121131093)) (lf 3441023)) (node (node (lf 837769598262853778) (lf 131949449314332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564376788) (lf 945860937054306354) (lf 14564376788) (lf 14564376788)) (node (lf 1056887) (lf 8707836071577133973542) (lf 1056887) (lf 1056887)) (lf 819747502097350696))))) (node (node (node (node (node (lf 90117) (lf 1008913530189774888) (lf 90117) (lf 90117)) (node (lf 466995) (lf 100066832859176) (lf 466995) (lf 466995)) (node (lf 51133398278171) (lf 1044940128856637490) (lf 51133398278171) (lf 51133398278171)) (node (lf 974943) (lf 7453313361573549899818) (lf 974943) (lf 974943))) (node (node (lf 1204243) (lf 116561319755860) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 1044943978019749958) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1098979471933538360) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 102262634922000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 9298167932724164952142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868452) (lf 1099008066416705644) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359063)) (node (node (lf 3825541159) (lf 105561169854488) (lf 3825541159) (lf 3825541159)) (node (lf 51132995625029) (lf 828743701672427540) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980628) (lf 828743700665794580) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 10938941456))) (node (node (node (lf 4630683653) (lf 981891933365026870) (lf 4630683653) (lf 4630683653)) (node (lf 93694038668630720082395158) (lf 954855488033030184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057693) (lf 972882535221231672) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 882803389674061874) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946361877) (lf 138549404860536) (lf 1946361877) (lf 1946361877)) (node (lf 138551351550138) (lf 7896134310629814681664) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443547845) (lf 1044957722653294666) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 7969939303522319876164) (lf 3408183) (lf 3408183))) (node (node (lf 1564833) (lf 1008922871206674448) (lf 1564833) (lf 1564833)) (node (lf 1941701) (lf 1008926171352268890) (lf 1941701) (lf 1941701)) (node (lf 16175194343) (lf 6936723444023752441864) (lf 16175194343) (lf 16175194343)) (lf 3490145)) (node (node (lf 127555698237606) (lf 1008926169741606936) (lf 127555698237606) (lf 127555698237606)) (node (lf 119311307530437) (lf 1062930883168428052) (lf 119311307530437) (lf 119311307530437)) (node (lf 66527500640313) (lf 9002857866071852417044) (lf 66527500640313) (lf 66527500640313)) (lf 131952334995472))) (node (node (node (lf 11208417415) (lf 102265521111098) (lf 11208417415) (lf 11208417415)) (node (lf 3825655849) (lf 9298023799943902789678) (lf 3825655849) (lf 3825655849)) (node (lf 70925010313305) (lf 1044957721713770556) (lf 70925010313305) (lf 70925010313305)) (node (lf 17248821441) (lf 8707709980683172020280) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429642899) (lf 105557411463184) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 119860995244116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 129749620613200) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 1098989367538090058) (lf 3547567) (lf 3547567))) (node (node (lf 2214797329) (lf 113254932381720) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 801715506838388744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161873) (lf 882780299929878536) (lf 7584161873) (lf 7584161873)) (lf 3244397)) (node (node (lf 15839232170) (lf 95665565057052) (lf 15839232170) (lf 15839232170)) (node (lf 1761367) (lf 972868785353195558) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1098959680724140052) (lf 16846315707) (lf 16846315707)) (lf 123156241842200))) (node (node (node (lf 5033385995) (lf 14362632278) (lf 5033385995) (lf 5033385995)) (node (lf 105565532897448) (lf 102266795671606) (lf 105565532897448) (lf 105565532897448)) (node (lf 942187) (lf 1044942878508122180) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 7969903268128231079992) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107194376) (lf 819750793317302288) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125358554259650) (lf 138553498501216) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925227) (lf 1044953867785855064) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 1098997064119582808) (lf 3260747) (lf 3260747))) (node (node (lf 100617059377319) (lf 11677319192) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 122604674056200) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 9002758786880050085908) (lf 16577896691) (lf 16577896691)) (lf 3539321)) (node (node (lf 4362412049) (lf 16912449564) (lf 4362412049) (lf 4362412049)) (node (lf 53332287348761) (lf 1004403883919212594) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245757) (lf 7453313359374526644262) (lf 139105067245757) (lf 139105067245757)) (lf 117658683621404)))) (node (node (node (node (lf 155659) (lf 878307492130979886) (lf 155659) (lf 155659)) (node (lf 417813) (lf 8265006128515753967656) (lf 417813) (lf 417813)) (node (lf 999919527894007962) (lf 1098983324385181746) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105583) (lf 882798991627550762) (lf 2105583) (lf 2105583))) (node (node (lf 5570453523) (lf 1008926176385433690) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 12483231802) (lf 68723839311931) (lf 68723839311931)) (node (lf 860261) (lf 1062972120894373958) (lf 860261) (lf 860261)) (node (lf 3309861) (lf 882808887232200764) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 1080969471201902608) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 981901275053113428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 6936642379230459625480) (lf 16980517101) (lf 16980517101)) (lf 3178841)) (node (node (lf 466985) (lf 14630469656) (lf 466985) (lf 466985)) (node (lf 46734814781461) (lf 1004411578487455764) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908639444) (lf 8560117993903508357140) (lf 138554908639444) (lf 138554908639444)) (lf 100066497314832))) (node (node (node (lf 1543577607) (lf 107214598504502) (lf 1543577607) (lf 1543577607)) (node (lf 101717107957927) (lf 8855446054063609479208) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441811996) (lf 1062972119954849848) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067521) (lf 9002920932959310135346) (lf 8658067521) (lf 8658067521))) (node (node (lf 5704491029) (lf 100059182202896) (lf 5704491029) (lf 5704491029)) (node (lf 516143) (lf 9298140903429819285568) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 115461539381328) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 8707836088069808390212) (lf 3522871) (lf 3522871))) (node (node (lf 1564827) (lf 1080981565829988368) (lf 1564827) (lf 1564827)) (node (lf 61028331806795) (lf 1080987063925211232) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 7231925392399170682888) (lf 16040943791) (lf 16040943791)) (lf 3195235)) (node (node (lf 1400875) (lf 123153356161048) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 1004396186532397094) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643491687329514818043960) (lf 8707745989688981749780) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 10938974232))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 131953073193006) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 1004411581708681284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 882806688208945208) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 119852807454736) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 138552693194836) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 134155384815696) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 1098989367538188362) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 131948911755288) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192721) (lf 882780300131205128) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 7969903241739952013320) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3285391)) (node (node (lf 96218744414351) (lf 12482723868) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 1062972118746890278) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 972858889547218964) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 138549404860440))) (node (node (node (lf 5301739535) (lf 15033720928) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 945857082321141816) (lf 3490073) (lf 3490073))) (node (node (lf 3959644179) (lf 1080959575597105168) (lf 3959644179) (lf 3959644179)) (node (lf 56630687883271) (lf 8043735292514105196622) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 1099000919121363032) (lf 7181262891) (lf 7181262891)) (lf 3178833)) (node (node (lf 127005875314855) (lf 1135002771930857496) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361377491) (lf 1062954524547579912) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243)) (lf 3391869)) (node (node (lf 1369155863667081232) (lf 1008922871206674460) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 66526426865689) (lf 891817741525762098) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609606975724) (lf 8560118003799113007142) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 123158389325852)))) (node (node (node (node (lf 1597575) (lf 1008901984982138926) (lf 1597575) (lf 1597575)) (node (lf 466965) (lf 116559507521576) (lf 466965) (lf 466965)) (node (lf 53332555817045) (lf 882810542673657912) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 7231952437086679138354) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 1080987066810892384) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 113262583201856) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 111057050402890) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 1062952873400860732) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 14227767312) (lf 221207) (lf 221207)) (node (lf 14698537163) (lf 9298239993616737894484) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 7748299118475156291592) (lf 16980484325) (lf 16980484325)) (lf 3244381)) (node (node (lf 7046897705) (lf 16912449560) (lf 7046897705) (lf 7046897705)) (node (lf 51133264076821) (lf 945837291984273428) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880279) (lf 7305757411287486660628) (lf 16577880279) (lf 16577880279)) (lf 1335312))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 8264961095818015064110) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 882810542942093372) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 8707836078174203740210) (lf 8657969249) (lf 8657969249))) (node (node (lf 14228299922) (lf 116553869885456) (lf 14228299922) (lf 14228299922)) (node (lf 1564847) (lf 116562057658446) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 122610042732624) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 7969903275824812474438) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 123153356161040) (lf 1564815) (lf 1564815)) (node (lf 43435743043599) (lf 122608834625599) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 7969822176946659196936) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691)) (node (node (lf 12550791339) (lf 138546787581976) (lf 12550791339) (lf 12550791339)) (node (lf 134704738771093) (lf 1004406082137194534) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615707) (lf 909808493958610964) (lf 8389615707) (lf 8389615707)) (lf 107214866432024))) (node (node (node (lf 9740061028098481635332) (lf 1008911880586788928) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120705081) (lf 8265105211006091182126) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668512) (lf 107758515519556) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326211) (lf 891813886658396216) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 138546786828304) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 14362280022) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004648) (lf 1044950569250971730) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211591) (lf 1098997064119550032) (lf 3211591) (lf 3211591))) (node (node (lf 1368227) (lf 11274616856) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 1004413776705437704) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663525096) (lf 8707836055084459556872) (lf 140753663525096) (lf 140753663525096)) (lf 3178869)) (node (node (lf 1071961176664260750) (lf 1080969471201902620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571270) (lf 1004400584847409194) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 1062930883168403476) (lf 68727329366109) (lf 68727329366109)) (lf 107214597963804))) (node (node (node (lf 11745222791) (lf 1597560) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 12214796342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1004413780866187334) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 1098979471933440056) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 12214255632) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504384708614) (lf 8265105228598277226574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 129757338239068) (lf 15772246187) (lf 15772246187)) (lf 3293521)) (node (node (lf 8486285992611741450374) (lf 100063611633688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 1098953083654496264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 801722102901522452) (lf 68727597867123) (lf 68727597867123)) (lf 3539325)) (node (node (lf 133603213631667) (lf 1135026961187029020) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709622509781) (lf 105015306485810) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054703804) (lf 9002893904764476096550) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 138549404860444)))) (node (node (node (node (lf 1409359877) (lf 878304194132918326) (lf 1409359877) (lf 1409359877)) (node (lf 958525) (lf 131952670539816) (lf 958525) (lf 958525)) (node (lf 51133398294557) (lf 1004413779926663224) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 9002839868166017318962) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 1135030262339436640) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 123158187999296) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 1004421477716131914) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 8707908141265799938108) (lf 3375413) (lf 3375413))) (node (node (lf 86441664369572614215221262) (lf 16107044880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 8855446079352376918102) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 8707529810309797806088) (lf 7584211023) (lf 7584211023)) (lf 3375457)) (node (node (lf 128105521160359) (lf 981901273039798296) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045637) (lf 122605479362580) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 7969840197942238478356) (lf 16577650871) (lf 16577650871)) (lf 117658683621392))) (node (node (node (lf 11208302727) (lf 981891933633462330) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 837765196256067630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 1004413780195098684) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 9003074055346641010738) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838675991) (lf 138546786795536) (lf 5838675991) (lf 5838675991)) (node (lf 141300197728441) (lf 131955220676686) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 127556167467088) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8707836089169320017990) (lf 3408193) (lf 3408193))) (node (node (lf 2214830105) (lf 138546787581968) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998051014) (lf 666607518017028104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 8560136001704948105224) (lf 62129722695761) (lf 62129722695761)) (lf 3309929)) (node (node (lf 1548459) (lf 864786790262095900) (lf 1548459) (lf 1548459)) (node (lf 1098997070630109332) (lf 1004413778718703654) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980599019) (lf 945837291111841812) (lf 16980599019) (lf 16980599019)) (lf 116561319460888))) (node (node (node (lf 11275411590) (lf 107215269593152) (lf 11275411590) (lf 11275411590)) (node (lf 66524816023577) (lf 9298167915131978907694) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 972885278027612228) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 8707755016679445807160) (lf 3211529) (lf 3211529))) (node (node (lf 84626873552489231146975240) (lf 927833887449874448) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1459221259480481796) (lf 14630715482) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1080992019110461608) (lf 1098993765584724050) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342663) (lf 9002984000946279481426) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 1008898681950502936) (lf 1368103) (lf 1368103)) (node (lf 102157552558725185994768402) (lf 1004418174752014344) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896979) (lf 6567788569145960087572) (lf 7986896979) (lf 7986896979)) (lf 3375481)) (node (node (lf 7583686697) (lf 14630469660) (lf 7583686697) (lf 7583686697)) (node (lf 9076798001593970114710) (lf 122606955757610) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 6936777503711955402790) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1335324))) (node (node (node (lf 1140973577) (lf 1008919579315667022) (lf 1140973577) (lf 1140973577)) (node (lf 7010609527555859234970) (lf 1080963974181027894) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 1004418178912763974) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 8560262128882793775160) (lf 3408159) (lf 3408159))) (node (node (lf 51129237069845) (lf 100063611633680) (lf 51129237069845) (lf 51129237069845)) (node (lf 1035945575865442498) (lf 8265123242996786741326) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1062977070374420584) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227987)) (node (node (lf 335911) (lf 12885426200) (lf 335911) (lf 335911)) (node (lf 51133264076883) (lf 860285395295158292) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389566549) (lf 6936804515414115024916) (lf 8389566549) (lf 8389566549)) (lf 3506559)) (node (node (lf 1089973376620322978) (lf 1135039055815114780) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15034163414) (lf 1004418177570586674) (lf 15034163414) (lf 15034163414)) (node (lf 1056863) (lf 6936777505910978658346) (lf 1056863) (lf 1056863)) (lf 878304193193394216))))) (node (node (node (node (node (lf 155653) (lf 1080956280485314600) (lf 155653) (lf 155653)) (node (lf 3825623061) (lf 102265856147496) (lf 3825623061) (lf 3825623061)) (node (lf 67626206978123) (lf 1044957721042681906) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138689183988937637950) (lf 828755795293700138) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1812111379) (lf 981902379597906006) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1044957722384859206) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 8707908139066776682552) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020239958042) (lf 12885426192) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663051) (lf 9298239990318203011150) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 6124985639985762959368) (lf 139104396091627) (lf 139104396091627)) (lf 3424599)) (node (node (lf 2751782921) (lf 13825064984) (lf 2751782921) (lf 2751782921)) (node (lf 64327672045651) (lf 882786897200971796) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908754148) (lf 7748461254658811691028) (lf 138554908754148) (lf 138554908754148)) (lf 10938974224))) (node (node (node (lf 565253) (lf 1008906383028650038) (lf 565253) (lf 565253)) (node (lf 93696104730989123407855654) (lf 9298113868637915480104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556701) (lf 1004421476508172344) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 8707746006181656166450) (lf 8658067577) (lf 8658067577))) (node (node (lf 46731190542357) (lf 1879244816) (lf 46731190542357) (lf 46731190542357)) (node (lf 532543) (lf 8043708263219759530048) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1062960569982378058) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 945863680062013508) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 1080980466318344208) (lf 1826977) (lf 1826977)) (node (lf 15839346884) (lf 9298167939321234718810) (lf 15839346884) (lf 15839346884)) (node (lf 16175194319) (lf 7969741112153366380552) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 127554691580040) (lf 119854821228568) (lf 127554691580040) (lf 127554691580040)) (node (lf 134704738771155) (lf 1062972117538930708) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943320) (lf 7748515297854340235284) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 131954482479120))) (node (node (node (lf 13355901063) (lf 107214866939962) (lf 13355901063) (lf 13355901063)) (node (lf 3825655833) (lf 116559910174766) (lf 3825655833) (lf 3825655833)) (node (lf 53332555800609) (lf 1099000917242314812) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 9002857885863061717048) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 229392) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 129757338239056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 9002956974950468698186) (lf 3178821) (lf 3178821))) (node (node (lf 4362346521) (lf 116553869918232) (lf 4362346521) (lf 4362346521)) (node (lf 62128917192783) (lf 1004400582565707784) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 8560172030501967134728) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3260781)) (node (node (lf 1433647) (lf 1135002771930857500) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 1004421475300212774) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 7969939277134040809492) (lf 16846250203) (lf 16846250203)) (lf 123158389325848))) (node (node (node (lf 5033517067) (lf 14362894422) (lf 5033517067) (lf 5033517067)) (node (lf 12886417590) (lf 105565330604086) (lf 12886417590) (lf 12886417590)) (node (lf 13060808272824844976194) (lf 1044942872669577284) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3375385) (lf 909828285973217336) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 864786790262095888) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 16107110512) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1044957723592818776) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 8707908156658962727000) (lf 3457359) (lf 3457359))) (node (node (lf 96218610196615) (lf 1008901980485435416) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092925651) (lf 1044940126038065160) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 6567806583544469602324) (lf 16846332147) (lf 16846332147)) (lf 3187075)) (node (node (lf 7583834153) (lf 981897974504865820) (lf 7583834153) (lf 7583834153)) (node (lf 66526426882073) (lf 882810542271004722) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719085) (lf 828753596270444582) (lf 141304224719085) (lf 141304224719085)) (lf 117660831105052)))) (node (node (node (node (lf 9518817189505810874372) (lf 11678277678) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 958515) (lf 8855301938875533361192) (lf 958515) (lf 958515)) (node (lf 1126021967331868826) (lf 1098976173398679602) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105567) (lf 9002893906963499352106) (lf 2105567) (lf 2105567))) (node (node (lf 10134659219) (lf 1080983768276009050) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 138550948364346) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 1098987168514957382) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 9002893916859104002108) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 105561169854480) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 9298140914424935563348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 7231790284410349322248) (lf 16980517101) (lf 16980517101)) (lf 3211609)) (node (node (lf 335881) (lf 15033171992) (lf 335881) (lf 335881)) (node (lf 64327135158293) (lf 1004413777510744084) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 8707691946493453205524) (lf 8121147479) (lf 8121147479)) (lf 102265520603152))) (node (node (node (lf 2617319431) (lf 1135007172595253302) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957911) (lf 1080956277599633448) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1098983324787834936) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1098976173398556722) (lf 8658034801) (lf 8658034801))) (node (node (lf 83418980732527781374738436) (lf 102258473893904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 1008911877701107776) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 115455096930384) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 9002983993249698086980) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 1008926169741606928) (lf 1826971) (lf 1826971)) (node (lf 61028331806791) (lf 9298240000213807661152) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 8560090965708674318344) (lf 16040911055) (lf 16040911055)) (lf 3228003)) (node (node (lf 1342130966965370923) (lf 1135030259721961496) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 134704470319253) (lf 1004400584578973734) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445145505848) (lf 9002893894868871446548) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 13086457880))) (node (node (node (lf 13745036271623) (lf 12885450816) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524279136281) (lf 11677925422) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471083827036192) (lf 909834883244310596) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3252619) (lf 8707746009480191049784) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 123151744991248) (lf 48929945346069) (lf 48929945346069)) (node (lf 1614019) (lf 119861129461846) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 1004421478253002834) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 1098993765584617552) (lf 3293509) (lf 3293509))) (node (node (lf 6510092321) (lf 8053293080) (lf 6510092321) (lf 6510092321)) (node (lf 1513271053890756686) (lf 1004410478170505224) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507124990184) (lf 9002920909869565952008) (lf 132507124990184) (lf 132507124990184)) (lf 3457393)) (node (node (lf 131403384971431) (lf 1135009369000722460) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 1098969576328912934) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 8560262109091584475156) (lf 2072701) (lf 2072701)) (lf 138551552344088))) (node (node (node (lf 5301723147) (lf 15033983072) (lf 5301723147) (lf 5301723147)) (node (lf 94902964506261946789871642) (lf 117659958689846) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 3244315) (lf 972878680488017976) (lf 3244315) (lf 3244315))) (node (node (lf 3959644171) (lf 95665565057040) (lf 3959644171) (lf 3959644171)) (node (lf 12027736550504854511682) (lf 8265096221399022469198) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 127550328922204) (lf 16040960235) (lf 16040960235)) (lf 3211601)) (node (node (lf 127005875364007) (lf 864791188308672536) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092909203) (lf 1062924286098661384) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 6789203541226405904404) (lf 16846315699) (lf 16846315699)) (lf 3416479)) (node (node (lf 1466419) (lf 1080980466318344220) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1004411580500721714) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345131196) (lf 8560136018197622521894) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 131952334995484)))) (node (node (node (node (lf 1335443) (lf 1008913530592428078) (lf 1335443) (lf 1335443)) (node (lf 958521) (lf 117659019165736) (lf 958521) (lf 958521)) (node (lf 68725987057755) (lf 1004410481391730744) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 7305739413381651562546) (lf 2056415) (lf 2056415))) (node (node (lf 12013723795) (lf 1080987068958376032) (lf 12013723795) (lf 12013723795)) (node (lf 8389140541) (lf 116561118134336) (lf 8389140541) (lf 8389140541)) (node (lf 958565) (lf 122609103142986) (lf 958565) (lf 958565)) (node (lf 3162411) (lf 1098981670956695612) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 14362001424) (lf 221199) (lf 221199)) (node (lf 15772278987) (lf 8265123247394833252438) (lf 15772278987) (lf 15772278987)) (node (lf 1941733) (lf 7969660047360073564168) (lf 1941733) (lf 1941733)) (lf 3277149)) (node (node (lf 7046766601) (lf 963883575726948376) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610181) (lf 1004418175557320724) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 7453331363877431509012) (lf 16577880247) (lf 16577880247)) (lf 1597456))) (node (node (node (lf 79187223900077411688054791) (lf 12482797626) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7010591510958326464662) (lf 819750797746552878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 1004410481660166204) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 9002983983354093436978) (lf 8657969217) (lf 8657969217))) (node (node (lf 14228299922) (lf 123151744958480) (lf 14228299922) (lf 14228299922)) (node (lf 1581121) (lf 117661569302606) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 12818546768) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 9002920943954426413126) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 1135030259721961488) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 122610042732607) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 15772016811) (lf 11274616860) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 882796792805621798) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 7969903248337021779988) (lf 8389615675) (lf 8389615675)) (lf 107215269134360))) (node (node (node (lf 9740061028098951421956) (lf 1080969474624847936) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3825541145) (lf 8265123225404600696878) (lf 3825541145) (lf 3825541145)) (node (lf 1153045214564909216) (lf 122608700489796) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 7748524324844804292664) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 783718697226534928) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1044957723190165586) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227975) (lf 134148203970640) (lf 3227975) (lf 3227975))) (node (node (lf 1400995) (lf 927833887449874456) (lf 1400995) (lf 1400995)) (node (lf 63228026216531) (lf 74773166686216) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 1098953083654471688) (lf 1990771) (lf 1990771)) (lf 3228021)) (node (node (lf 1071961176664227982) (lf 105561169854492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191327264458147414166) (lf 1004411579963850794) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 1098959680724238356) (lf 68727329366077) (lf 68727329366077)) (lf 102265520603164))) (node (node (node (lf 13892706439) (lf 16913031292) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 138550679928886) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 108864469598278) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 7969939296925250109496) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 963870381587218448) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 8855401038958056620110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 134155384815708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342673)) (node (node (lf 8486322021408760414342) (lf 12482723864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 747678908379611156) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 7969795161945964691476) (lf 68727597867093) (lf 68727597867093)) (lf 3359103)) (node (node (lf 133602945163411) (lf 1080987063388209180) (lf 133602945163411) (lf 133602945163411)) (node (lf 123159866687700) (lf 97862910869554) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153060609204256956) (lf 9002920926362240368678) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 138551552344092)))) (node (node (node (node (lf 73733) (lf 864791194952532022) (lf 73733) (lf 73733)) (node (lf 958485) (lf 11275272232) (lf 958485) (lf 958485)) (node (lf 68725718605853) (lf 101161445752888) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 7231970451485188653106) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 1135030264486920288) (lf 14161436819) (lf 14161436819)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 122609103241290) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 7969885260326791331908) (lf 3391797) (lf 3391797))) (node (node (lf 1319067) (lf 983056) (lf 1319067) (lf 1319067)) (node (lf 15906463941) (lf 9298167937122211463254) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 9002677715489687502856) (lf 7584210991) (lf 7584210991)) (lf 3408225)) (node (node (lf 128104447402121) (lf 1008922871206674456) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 1044916484390510612) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 846758099980615700) (lf 66528440393833) (lf 66528440393833)) (lf 119857706909712))) (node (node (node (lf 13355786375) (lf 1008913531397734458) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 105564793733166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1004418178241675324) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 7231970454783723536440) (lf 17249050817) (lf 17249050817))) (node (node (lf 3691175955) (lf 95660598853648) (lf 3691175955) (lf 3691175955)) (node (lf 1153027620231151800) (lf 13825409102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 127550328922192) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1098987168514932806) (lf 3440961) (lf 3440961))) (node (node (lf 2214830097) (lf 95660598853656) (lf 2214830097) (lf 2214830097)) (node (lf 999912930287337614) (lf 747672311309844488) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194665) (lf 9002857859474782650376) (lf 7584194665) (lf 7584194665)) (lf 3342697)) (node (node (lf 15906349227) (lf 11677319196) (lf 15906349227) (lf 15906349227)) (node (lf 9002984002601856041108) (lf 91265841102886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599003) (lf 972858889278717972) (lf 16980599003) (lf 16980599003)) (lf 117658683621400))) (node (node (node (lf 11275411590) (lf 1135012670153392192) (lf 11275411590) (lf 11275411590)) (node (lf 66524279021593) (lf 1080959576134516782) (lf 66524279021593) (lf 66524279021593)) (node (lf 876647) (lf 1004421477313478724) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 9002902921859335503928) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107210772) (lf 954855485616750608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953940565910645915652) (lf 138553095848026) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108541542568) (lf 1099000918718709842) (lf 128108541542568) (lf 128108541542568)) (node (lf 3162443) (lf 1098993765584699474) (lf 3162443) (lf 3162443))) (node (node (lf 30239724216359) (lf 1080956277062172696) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438002440724053245970) (lf 972852292678778888) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 6789149498030877360148) (lf 8255332435) (lf 8255332435)) (lf 3424633)) (node (node (lf 4362461201) (lf 15033171996) (lf 4362461201) (lf 4362461201)) (node (lf 1777753) (lf 1044957720505810986) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 9002812839971183280166) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1597468))) (node (node (node (lf 44531361898505) (lf 1080977173353726030) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150620029098) (lf 9298239977124063477814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 1004421477447696454) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 8707836081472738623544) (lf 3440927) (lf 3440927))) (node (node (lf 51129505521685) (lf 1135007169977434128) (lf 51129505521685) (lf 51129505521685)) (node (lf 963883583311200390) (lf 8855419053356566134862) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639371844329750628) (lf 1099005860212703327) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277139)) (node (node (lf 3825541159) (lf 954868679756480536) (lf 3825541159) (lf 3825541159)) (node (lf 48933972369477) (lf 801722103908155412) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187077582389332) (lf 7231952420594004721684) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539327)) (node (node (lf 1089971177395601554) (lf 7084333443002902364200) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15034163412) (lf 1004421476105519154) (lf 15034163412) (lf 15034163412)) (node (lf 1007735) (lf 7231925411090868355114) (lf 1007735) (lf 1007735)) (lf 864783498371137576))))) (node (node (node (node (node (lf 548869) (lf 1134999476013858856) (lf 548869) (lf 548869)) (node (lf 499763) (lf 105564391079976) (lf 499763) (lf 499763)) (node (lf 51133398212635) (lf 1062954527366152242) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 7969822195638356869162) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 1008923975214694486) (lf 3422724115) (lf 3422724115)) (node (lf 4362575931) (lf 123157785346106) (lf 4362575931) (lf 4362575931)) (node (lf 7852597349) (lf 1062958376529264710) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 9003074058645175894072) (lf 3227941) (lf 3227941))) (node (node (lf 10478164998020038606868) (lf 954868679756480528) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 58829979639883) (lf 1135020364117508174) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941739) (lf 6567707497755597504520) (lf 1941739) (lf 1941739)) (lf 3490135)) (node (node (lf 7046766631) (lf 14227767320) (lf 7046766631) (lf 7046766631)) (node (lf 51132995624981) (lf 1004410478975811604) (lf 51132995624981) (lf 51132995624981)) (node (lf 138554908754132) (lf 7969822183543728963604) (lf 138554908754132) (lf 138554908754132)) (lf 92369915805712))) (node (node (node (lf 1105927) (lf 1008913531129298998) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 8043744278822639026216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861204) (lf 1044940129259290680) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067569) (lf 9002893911361545863218) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677893637) (lf 92361661284368) (lf 1677893637) (lf 1677893637)) (node (lf 516155) (lf 8855365002464456196160) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1098989367538212938) (lf 7449944167) (lf 7449944167)) (node (lf 3473719) (lf 8707809066472044118084) (lf 3473719) (lf 3473719))) (node (node (lf 1269911) (lf 1135023662652096528) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 8560036922513145774088) (lf 16175194287) (lf 16175194287)) (lf 3539297)) (node (node (lf 1044936279962468488) (lf 1135026961187029016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311307530389) (lf 1098959680724262932) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445950943288) (lf 7969876226739257507860) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 10939727888))) (node (node (node (lf 13356032135) (lf 1135009371618508858) (lf 13356032135) (lf 13356032135)) (node (lf 8120639543) (lf 117659421818926) (lf 8120639543) (lf 8120639543)) (node (lf 70925010313297) (lf 891820491177246788) (lf 70925010313297) (lf 70925010313297)) (node (lf 3187075) (lf 882806687403638840) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 113254932381712) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 131955623329876) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 134153237332048) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8707836091368343273546) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 119852807454744) (lf 6509830169) (lf 6509830169)) (node (lf 53331750412305) (lf 828737104602660872) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 8707745983091911983112) (lf 132507192107241) (lf 132507192107241)) (lf 3309933)) (node (node (lf 3154468903) (lf 12214255644) (lf 3154468903) (lf 3154468903)) (node (lf 65426915254343) (lf 122606687322150) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250171) (lf 945837291782946836) (lf 16846250171) (lf 16846250171)) (lf 131952334995480))) (node (node (node (lf 1140973575) (lf 14631067738) (lf 1140973575) (lf 1140973575)) (node (lf 12416630952) (lf 864791192066850870) (lf 12416630952) (lf 12416630952)) (node (lf 1892581) (lf 1044957722250641476) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 8707773031077955321912) (lf 3408153) (lf 3408153))) (node (node (lf 3959660571) (lf 11677319184) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 138554572243056) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 1062968266563772504) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 9003074076237361938520) (lf 3490127) (lf 3490127))) (node (node (lf 127005338443943) (lf 1080959575597105176) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211795902611) (lf 1044909887320743944) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 6936741465019331723284) (lf 16443662547) (lf 16443662547)) (lf 3219847)) (node (node (lf 7583637521) (lf 1008919572671741980) (lf 7583637521) (lf 7583637521)) (node (lf 66526963769429) (lf 882803389875388466) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304224719037) (lf 7969822193439333613606) (lf 141304224719037) (lf 141304224719037)) (lf 119859854393372)))) (node (node (node (node (lf 1204359) (lf 13087653934) (lf 1204359) (lf 1204359)) (node (lf 7852154901) (lf 864783495485456424) (lf 7852154901) (lf 7852154901)) (node (lf 1126021967331803290) (lf 1099000916571226162) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 972870983906623530) (lf 2105535) (lf 2105535))) (node (node (lf 10403094675) (lf 119859854639194) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 8855446063959214129210) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 1099000917913403462) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 103360267681852) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 1135012667535654928) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 8855446078252865290324) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974509) (lf 7453151213295266594824) (lf 1974509) (lf 1974509)) (lf 3277145)) (node (node (lf 860201) (lf 16107044888) (lf 860201) (lf 860201)) (node (lf 51133264076869) (lf 81370236452884) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 9002839851673342902292) (lf 8121147447) (lf 8121147447)) (lf 105564055535632))) (node (node (node (lf 4764803079) (lf 1135014320695902262) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669491) (lf 1134999473396580392) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 1098979471933562936) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 9002956961756329164850) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220754) (lf 105557411430416) (lf 1220754) (lf 1220754)) (node (lf 1564859) (lf 1080969471739166784) (lf 1564859) (lf 1564859)) (node (lf 7449927751) (lf 122609640030288) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 1098986069003305028) (lf 3391803) (lf 3391803))) (node (node (lf 1237135) (lf 1135026961187029008) (lf 1237135) (lf 1237135)) (node (lf 44535523106831) (lf 1135039055815180400) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 9002812823478508863496) (lf 16040911023) (lf 16040911023)) (lf 3260771)) (node (node (lf 1342130966160039946) (lf 131949449314328) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 134704738771141) (lf 860288695038050342) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 7969885233938512265236) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 107214597963800))) (node (node (node (lf 22541666230281) (lf 13087801408) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362543145) (lf 138550143057966) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668568) (lf 1004413780731969604) (lf 140752589668568) (lf 140752589668568)) (node (lf 3285391) (lf 9002893914660080746552) (lf 3285391) (lf 3285391))) (node (node (lf 18143619751945) (lf 131948911755280) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 115455097012306) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 1044953867785797712) (lf 3342661) (lf 3342661))) (node (node (lf 15101075617) (lf 138546786828312) (lf 15101075617) (lf 15101075617)) (node (lf 1513262256791076880) (lf 891817738707189768) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753663541484) (lf 972852292208951304) (lf 140753663541484) (lf 140753663541484)) (lf 3482023)) (node (node (lf 855780147877691534) (lf 12885426204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215052822) (lf 1099000915765919782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 8707836061681529323540) (lf 68727732084845) (lf 68727732084845)) (lf 92369915805724))) (node (node (node (lf 5301723143) (lf 16107462768) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665770) (lf 123157516910646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 101161244426296) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 1135002771930857488) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 954876378753957966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 127558314950748) (lf 16040943819) (lf 16040943819)) (lf 3244369)) (node (node (lf 6715398561535624495238) (lf 12214255640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206034056162730178) (lf 1062972116733624328) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 6936777493816350752788) (lf 16309182643) (lf 16309182643)) (lf 3441021)) (node (node (lf 3959873587) (lf 1135023662652096540) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498068) (lf 909832140035276850) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153060609606975676) (lf 9002857875967457067046) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 10939727900)))) (node (node (node (node (lf 1597587) (lf 1080971124630487086) (lf 1597587) (lf 1597587)) (node (lf 7852204053) (lf 119858042454056) (lf 7852204053) (lf 7852204053)) (node (lf 53332555816989) (lf 1004411580903374904) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 828760193340211250) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 123156242038880) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 117660629778496) (lf 68723839311901) (lf 68723839311901)) (node (lf 827461) (lf 1004418179181199434) (lf 827461) (lf 827461)) (node (lf 3326251) (lf 8560262131081817030716) (lf 3326251) (lf 3326251))) (node (node (lf 778267) (lf 14630469648) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 8855419057754612645974) (lf 15772377291) (lf 15772377291)) (node (lf 2072813) (lf 666607517815701512) (lf 2072813) (lf 2072813)) (lf 3293533)) (node (node (lf 7046766601) (lf 981897974504865816) (lf 7046766601) (lf 7046766601)) (node (lf 48933972254741) (lf 1004421474092253204) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 846758099175309332) (lf 16577781975) (lf 16577781975)) (lf 113260637044752))) (node (node (node (lf 9597689991) (lf 13087752250) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 9297978763947629002798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 1004411581171810364) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 1098976173398655026) (lf 8657838145) (lf 8657838145))) (node (node (lf 1736853) (lf 131948911722512) (lf 1736853) (lf 1736853)) (node (lf 96718788228421268288241696) (lf 119860592590926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 6376095824) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1098987168514834502) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 131949449314320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 127558314950719) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 9002839845076273135624) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)) (node (node (lf 15772115115) (lf 954855485616750620) (lf 15772115115) (lf 15772115115)) (node (lf 1098997070630109380) (lf 1004410480183771174) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8255135803) (lf 909808494763917332) (lf 8255135803) (lf 8255135803)) (lf 1335320))) (node (node (node (lf 11275411590) (lf 1080971125838446656) (lf 11275411590) (lf 11275411590)) (node (lf 8120639529) (lf 8855446057362144362542) (lf 8120639529) (lf 8120639529)) (node (lf 843877) (lf 945863680263340100) (lf 843877) (lf 843877)) (node (lf 3457287) (lf 7969885253729721565240) (lf 3457287) (lf 3457287))) (node (node (lf 48930482233353) (lf 864783491727163408) (lf 48930482233353) (lf 48930482233353)) (node (lf 1459221260487139394) (lf 123159932829786) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789388457) (lf 1062964968028889170) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260743) (lf 1099008059235991632) (lf 3260743) (lf 3260743))) (node (node (lf 1466531) (lf 963862685005709336) (lf 1466531) (lf 1466531)) (node (lf 50033618214931) (lf 122604673957896) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 9003056017858387312648) (lf 7852679251) (lf 7852679251)) (lf 3277173)) (node (node (lf 4362461225) (lf 13825064988) (lf 4362461225) (lf 4362461225)) (node (lf 9076798002144061571222) (lf 93464864358442) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 9003056024455457079316) (lf 68726792364093) (lf 68726792364093)) (lf 107214866432028))) (node (node (node (lf 13892968591) (lf 954876383787122766) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 8265105215404137693238) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 108858027147334) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 945857082992246840) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 1008906378532012048) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 963883578008715342) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1062977068226936936) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 8486322024707295297670) (lf 1080966172666970136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599349) (lf 8707664924895688933396) (lf 8389599349) (lf 8389599349)) (lf 3383707)) (node (node (lf 133603213598867) (lf 1135030259721961500) (lf 133603213598867) (lf 133603213598867)) (node (lf 123159866687700) (lf 122607492530226) (lf 123159866687700) (lf 123159866687700)) (node (lf 1056891) (lf 972868784883367974) (lf 1056891) (lf 1056891)) (lf 783718705078321192)))) (node (node (node (node (lf 4630585349) (lf 12215148598) (lf 4630585349) (lf 4630585349)) (node (lf 11363716799950966112276) (lf 138549740404776) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057749) (lf 122607895183416) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 846774591849726002) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 131952335061104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 12885884992) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 1044946177043005514) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 9002920942854914785348) (lf 3424565) (lf 3424565))) (node (node (lf 1319063) (lf 16912449552) (lf 1319063) (lf 1319063)) (node (lf 1663173) (lf 1135024762164019286) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 6567788562548890320904) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 128105521160329) (lf 1080980466318344216) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327672045589) (lf 1044957719029415956) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 8560136008302017871892) (lf 66528306077785) (lf 66528306077785)) (lf 123156241842192))) (node (node (node (lf 11208351879) (lf 1080966176089964602) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 8855301942174068244526) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1004421476776607804) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 846777890384609336) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838921751) (lf 100059182235664) (lf 5838921751) (lf 5838921751)) (node (lf 9445602264933595545760) (lf 138552290541646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 127558314950736) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 9003074066341757288518) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 105557411463192) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998050958) (lf 1004393985495842824) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084186193) (lf 7748515291257270468616) (lf 70926084186193) (lf 70926084186193)) (lf 3178861)) (node (node (lf 1941675) (lf 1008901980485435420) (lf 1941675) (lf 1941675)) (node (lf 1098995421161226388) (lf 122606687223846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 81370035126292) (lf 16980598971) (lf 16980598971)) (lf 117660831105048))) (node (node (node (lf 1376393) (lf 13825761358) (lf 1376393) (lf 1376393)) (node (lf 106115288719529) (lf 9298239972726016966702) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 107758515617860) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 909828285167910968) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252196339615170568) (lf 1080956277062172688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953940565910645915652) (lf 131956428636256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957033582760) (lf 118753631895640) (lf 131957033582760) (lf 131957033582760)) (node (lf 3195211) (lf 9003074072938827055186) (lf 3195211) (lf 3195211))) (node (node (lf 10847144907794660253702) (lf 837765192095219736) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 102158438020455122562727954) (lf 1004421473286946824) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 6936723450620822208532) (lf 7718199347) (lf 7718199347)) (lf 3449251)) (node (node (lf 7583834159) (lf 16107044892) (lf 7583834159) (lf 7583834159)) (node (lf 48934106603545) (lf 1099000916034355242) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792886373586534460) (lf 6936804525309719674918) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 113260637044764))) (node (node (node (lf 2214731785) (lf 963886881576763476) (lf 2214731785) (lf 2214731785)) (node (lf 9224227824150620029082) (lf 105565599039546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 108858027245638) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 9002983986652628320312) (lf 3490079) (lf 3490079))) (node (node (lf 10478020867438799962132) (lf 12482723856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1035941177349128326) (lf 981897976518230094) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868458) (lf 1099005867393450088) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293523)) (node (node (lf 2751782921) (lf 1008911876090232856) (lf 2751782921) (lf 2751782921)) (node (lf 64327403610195) (lf 1004400583371014164) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576213) (lf 7305739396888977145876) (lf 139104664576213) (lf 139104664576213)) (lf 10939293724)) (node (node (lf 1089973376418857106) (lf 95668786282536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 105015306584114) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 9002812842170206535722) (lf 1007711) (lf 1007711)) (lf 11275624488))))))
set_option maxRecDepth 524288 in
private def p22878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb24185430f85920c3a184c2c906110d7e165835e889310bc2244eed872e3bb26e2c14d1b893e961578fa49e0310e478042c3829e0b0a7c9c1551f253e261578f889ea7130c7a94f6382963d8a0d8c4eb03613d5e2b78f5681df0a9c0774695858e1a521b4c43906d13c161598f049de7127477941d1856607421a1c43d0685102621c840886370b4418d458b82ae162a19ec43d06790cee21e833a868310f41a04237856208da11dc2b1047508f6158823c85070abc141427d855e09f213dc2af04f505d60a9817482e3054c0b8417782a605da0fcc15703f107f60ab81fc86ef0b4c1bb437185a60dc20b7c15302dd0c06167830087b710ec1ed43d988760f621ebc43b07ad08d6158823484730ac411c420182ae08020fdc15703f507fe0ab81fe837305540dc42ff859e0bfa17dc2cf05f50bf616782fc86eb0b4c1ba43d388760f4a1eac43b07a90af615682bc857f0ab415f441188721042206c4390819102e21c840a881f10e42074451886e1142227c437089d114e21b845286070b3c181436f85a60dba78ac43b1e2938660ab8e189e330ac478c4fb7893616127dac0dd1f671c7c334c75f0cd1074e0b78175097a074a7d8c093016919ee33d811a9f5f008c16e4fad88e61612383c7250e0d1a963af86a49f57149c2a54303808e130c1814ea380e6006216ec2c505b93716217863708910e361c6837f07320e546d2438d9b8a0e341c48da69b8b37141d08ea286e70b4c1b94fa981ce040a7d3c1410e4e040c33bc6c30ced3e962df827c889b10bc2264fa3897213727d0c5230a4212027cfc71f0ebb1d7c3ae4f9d885e050421084489f3712e426d4f999baa3abc1c58edc9f2f182430885ea86e715bc04e83729f2b2644027891c9f270b44279848084ff0abc13f40578076015a34bc6b70d2d3e4621d843707ed0dbe21c843b06dd3e3e26084bd0c453e360d9827c948307845204f8b85a6024c1b94f898b7e09fa720c6391c813e1e16983728cbb1c6432e4f85859e12dc17f4f8382a612e40b84281855e0a027c0c2af0b7e0a027bfc6250aee176a0eac2b303a93df624484d28a5f0744295c52f0a56120216cc2c505b13dee1f283e315c10b0e32182c29ef3122416e4f7787ca3dd65268a9f03ba24727b9c2af0aca15a41414f71855e15942b4827c836301940d842df891e0b7a366c7190d993dbe24f85e90b09198e35b86628b9711c423985ca92db130c4b64f6d8c86114a7b5c63d0be13da6321814f05813d9e31e82c09ecb18ac15b4f63885e18cc1a5844a9ec30b1424782da9ebf3bf43414f5d859e10f421d830288ab190c22a4f5b83b607944724455886e053c22a4f59892a12447584f57813a0dda113c2a9044d193632686c69eab007c16d4f53845625b20fac01912e607d411c4101885e112c0808f518e3a3d3e3b686709e9b0fb47814f4b8b7616e42404f4989de14ca0b9c15302e525b60a9896c9e5f0ab41614f278b7a17c219fc43d00ee0cfa1b4c5c106d2103278ec6bf0e471c9439145b7854217b2077c5b701de09c2720c5210c4538662b7809d03f91d0e2328f2f0a011a56258803305e5196e0bf865182b20144342864d8ece196a323c5270a9d06b6235846f09063c7473d8499093639f473f86511e92086c7208f27041a3d2c70c86c50d9207fc323864d04d609d434a87431c0e139c0d681db09f9194634586510d9a3d2e78e8e7b093a392424d82c5004a39fc241821d041a361c70c8091016a0de416f4f499e3a39ec24e8e49004a120c0ac4f1d9e3a39fc10e820d1b0e38647a3c091015d3d162df86229e8718e42f54f4182b213fc79fcf1f0d0d3cf62de85ea9e771c0c3bb86649e7306540ac4f378ba6140279ac64d0e8613f2799c6d10d893cc62328f2f8e7e1d943944f2d8a7a13f2795c53b1e53139427e4f27843a08346c380911c313c9627384fc8bab175427f4f2385b61404790c6c91e3f1d643a14f1d8906128c72482c5004a3c7434586510d9a0b6a78ec4a31c9200942418f1b831e056278cc59b019208e278bc49702b13c562cd80c907ad3c4e0a0811b089219e43bb871a9e2302ec2c68f0f81c216b4786c66b0e4a1d82785c3b3016d3c26292854e9e0f048408f81d50c2e08ea782c52703a93c0e15480b90b1e08a42d686a10eee1d6a780c5bd0819140e21b845489ff140c22c84fe8aa71e44057454d8a9a182c2a94eff89ca14023c8c08f011a04da19fc531067d17d615981d28be717cc30385f4861b055c3c84007800e000c1864693887a0cfa32ac6550d251b6638c86d88dbb1d9436e46d18c8e1b4277ec7650d293bee36986de8dfb000c27381ae8c9f193c37e4ef9800e000439bc4ab05e1192632487368da71924369430d89ca0c3277bc6e10eb21bea77ac6dd0eca1cfa0e7c2b3039d3bce1d882e28d1f1d9434742e3859a0b8a742c093074e02d2533c0c3018e00624b9c0c501820062160c2ad058125b6023817490af10e4189833e902f1ab43bb87688b1702440fe45878b1611ac2c3480b9016205c12c824712d9205e4058a67048a260a405c253048209444b947a58a8615047424791812215a40fe47898f12215c3c881e110151e263c4881703ba1e9274dc5410a863a6a778c25104a61f223c4c1df03d21e22777c03f008604da476c1df03d223b2776c37d071e371a775c14d056d) (q (ReplayFast.packedGroup 6 0x246283cc34b068a244283bc91b15760d1c56f5075804a3f4616b8fd102b10db623982ff06d941ce0aa815303a10db61b683da8ad715b42b550718b1e07bc12382248bbb16d42ee506f8bea07540da8167090141b630483d8a04f10542d9862902823f8414c90268dcb052c03586e5089941ae016801f00a6193416c506981ee172420650298c5240a2833c63b08a5419607390638b6a09c2830c29f1f01417e14f85f0a0bb166411e4f13884604123a5c6a50d611c8678985de8a8b1c7c390875d0e9616b43008544812f025c00c4b1f87da0f8c58f505b883a106c5885043a0862b9282cc3dd07da0f841e989888453093405c858f0451415e4c690559ef62b3a824d0491321414e06483da929f10544a74f238b663c8a828c14701c1413e8268ad307da2622826c3e107c6264204dc58d0b51025e04d8097026d412e1f48ac8a0930f9c4c35047828a0a543158251056d411648e8ae506922af2821c3451579260e2988077068102fe05f89829fff3ffc16d5041923a0d1c55e503f876a1622270c5690b11137e26f846709c1164605f859102361aa41134f0786c60f5a06dc42f07c602ec783844c80f7039c153813d01fe19cc33786690ca601ec06d503d837e0a0281dc49f0b0940e60168160a03f14c480f5037825e08f281ac0a30276040a819c5b30bb91b9619a86e50e4140c60f780eea05f07bc1385025817e4092816c09103f140ae06483d8a0531124813cf130bb5409621982a70b2207bc11386ab0c093c8e3148f22a0473a8c0ea502185a60b44205501f80ee07524c1c591044d1d464c18751153d407602c901b801e02ba80ac313202940662bd80ab1ba93db67b680fe8dd319b4374501783ea120280ac6070c16404e207900d82521a4a7eec25f1e5e1824305900a9ec719dc08247518ea22b824eac6690cad260e806898313aa27e4468900303c2270a4c1c91d201a2b947ee84231ec61c747a7814113053f762118f630e3a05047a78fdca02319dc2ed4671884619c2806c9e1123a2b94211862906964032807c129081d260e8078982a013058c0e881cf0c2e40227eec1e105363f744b4900f81460422806c6711515402e0b181d5201304bc11d500786c63c52802c4c3008e0c02801c29b1fb940060d98f5580ee3d527ffc4d30c921b1a7e0c5bd1f813ece286854e9f3b05041f480a51f663e727fec3b505c53fee04880b29ff3190c0a784529fef19d435f4ff58c7e39027f9c6390a1a191a7eecfdf03660b0408e81211fb91dce309877283e307c400c427381ce0a441394fb39f66038a7f8c63b0b7e17c27f7c5930c4515ae2b586229fdb19041604feb8c921a127f4c6bf1fcf1c8c2264fe5807a01627f1c1b30ee604a47c04fe1884618a42254fdf8366181c305828102521dca7eec7731fb7184c14042738b6a09ca7ecc4a305c53f5e39986ba9fab19243a04fd38b7a3f127e8c68d0d9d3f3e15b8f6501c13f362e484109f97143c2a64f8d8a363e322e1c5c301e607dc1414773836617d233dcf4f0cf519de33b87729e473c8c2254fc9897205ca7e3c0bb01c13f161b184089f87146c19a4fc18626103a280cf3f0a013efe18980f70b92103a7dec0a502053eee28885810bd53ee678e844a9f1b01ac19a4f79893613727b6cf4f0ccd3d9633586be9eb7149c2fa4f558a6217d27a6c49d096e137279bc64f0d953c8e2ee8f138e661c72161c2ad05853c4616d86cd0cf13c1e329871a9e07046c3974eeb8a1e3c22720c50f0c8d1df629381d08ef71ad4393409d813a15bc0ff4779801e02d20fac2b103e91dde2178f128eeb0b1479141d382a6074a297c2b30a5d04060a081008cb7007432d476d87ca3c423b5c24d1e051d9e2468f368ecb09347a6475f803e3de22ddc5bb1c811d661598f8c8eaf079c7ad4751886e3db23a7c2a51ec90b7e16282de8e9b0b147aa47378c82153a392c1231e0d1c6616387368dcf122c78d431185920c42225c42f08950bb616382ec85e70b1c1794229855208a2112c2a90449088e154822284df0a9c13746c3854a3baa15bc2a5056d0b6e16282da85af0b1416b435d85960d72177c2c705dd0bc616382f085eb0b1c17a435985960d621b0c2cb06c10d6e165835a866b10d419a466d8d8619b2360c6c30d811ad636186b48d571b0c355411b8e4a046a33ac7250ce91ade39286e68cd71c94335400d8d6e003234cc6b70d311a3635b868c8cbf1adc32f47178e321c5a379c7190de51bfe38c86fe806b1d3c01a474b8e9e1d32372c74f0dc91a7e3af869e8e0b1d7c38247338eda1daa357c76d0d5d1a763b6869c8e571ddc39546538eee194a381c7770e051ab63bb86ac8d431ddc35047318e961d5a38ac74b0e291c3e3a5870e81e31d6407847138eb21c4a377c7590ddd1b863ac86e08e1b1d9c38646ed8ece1bb233fc7650cfd19163b286448def1d9437b46058efa1812397c77b0c091cb63bc86048e571dd430245618ea21582232c72f08c91ca639684648d031cac232467f8e52119233ec73308c919e63988464823719fc08d466d8d02046a32bc67d0235194e33c811a81e319b407840358cae00d2006c6530019192e325800c8c8b19140064671828210bc225871d0eda19c407381030ed616d42ed871b0eee1ab4107827084db0a9c1364271854e09c2139c2a704e50f3e21983ce8617) (ReplayFast.packedGroup 6 0x1b4037864485d333bc21b843905d2251a1e6cfd70bb10ba63078b9f05d2087467f42e98c1e2e7c010899d133608fc6778d07166e10dc2168439087a15c42f48cfb04161244602894319aa0b2c0448387128a3fac64283c5079a33941d78c6705ba1b143678663015a03f407d83f71346265c4d282e90c5e16bc322876100da046a1fbc60f173e082c602894319aa33bc1fb89ac928b10dc21c89449fd733bc3078b9f041630144a18cd5087226646518efb87fe262a4a1c43b087232ea1fbccef1286183c5cf820b180a26742f48cfb09220084683843b08720b447ab8cd506a60d541fb8c43990a266621d8439087a0bec238831a87ef0b2c21b843b087210f41e282e719ca0fdc1d78c6705ba1b1433f84e30635250e21b843d1286105c4cc4c29801e02447ae8c0508e22d0418d89ad87fe328a307c99b133a02dc30a860d0c1e145c2f5460f85420de42f483b519f609a463384910c1d269e11e8264933b267430a860d0bde266c68381310876049430c843d1e1602dc67283ad19aa0f146428303015e024411e82c104c926766218219173d266e77d8cff042a30a24a3c9471336268c21189a69337105c20e89ac928b266c4ce841712893d161fd8ce49df7341c61481310876186421e821304062e7c6028f0b016e0c3467283ad04760c0c66a83c519093be61f8870d8e1a1b1a58bc437087610e421e8b15162e0d145784d078876262267bc43708760fb482a4cc781260dda1b8c43b08720dc2660c56706dd0dc6049837099770b4c7ab4cb5886e10ec1fd4cab807a0bf264fc489031e41d24f4c9ef129f10544f4494982a6068a4a3c947129e2522648c6391e89321e019815e98eb1abc1384c71841a08746834c638c261022628c35d00120bca623c59f07dd304e2de8408980f1a0c0ac4bf3890a300c5f5cfeb02b12f461158174975f16fc2f64ba1895a40e25c0c59b20a52dae79b82dc96cb05ec0ac4b4f804a0b625a4c631056e1d9c2d44b418116157c1af4b39a1421cba3b3c6c10ec51976347815e8c1f00940bc8fd08563139c3b3420198262ce45d78b490c1e122c5e88201003a0564341868b0d0a1b4432e864916e108065a7860f09162e045d78b6500422d0459c8baf05620acc6038b6b174200ec100847302ed2d963078bd109160564342864916c92f4659c8baf21362faa5b8c4ab005e1344028834905e12d3e59c8baf18262dc48558b4f17e6139c5e84bf38c1e2ce45d7909b1faa2faa5e8d0af17a12dc659c8baf21362dc45f5d0af17d52fbe79f84fc96e32ce43078baf169e3f5427290af17dd2d3e5d78b39169342bc5f94b398c1e122c59c8b49063e2d3c16384ab1826056434186870d0a3c7c3248b711806324465a84e51dfe19fc2e9855f198e32ac616c4a3184f0ea41714b719672183c2458c1302b21a143248b4f16920c8c5b84b4f96920c7c1918b390c1e122c5d7909b190e31d4638853b09ca13f43a4868d02b205e40ca9081169d304e0c7860e980712ac5fcc53b09a12dc66608b6589562dea5a4cb390c1e122c5d7909b16ca311c2558b71169242040bc81590d0a19246288b7b8a8613425b8c60f175e426c62384ab0916065401781590d061a2c34286d10cba1924178805109a20d246284b659672183c2458f1b0c1e122c8484b39803a0094101820d16ca2ce45a4908716e12d965d782b1056600ec5fc817718262dec616846708e640fa307cb81175e183c5fc8c270406300a307cb81175e327c3078cf716830c8c5a0460f97022d9464f860f18c6320e3a686cf0d1a320a307c2d50c1d327e5c0908309220c8c67b4c83803a06340ac49218652001c77d8ef88c1f2e04631860f063e327a307c61f175e426c09983050686183c5c084f70a96320c5b28cbb0a820ca40408920a16b00ec02c4fd5890a12ac29d84d11faa13f25f0c1e103d228f24b0c1e103d225825c0d0b5175e0ac41598f8303362dee8578b7b1702082c5f04b7b84262dea59cc021003a2ce2844c49b211142d65d782b1056612e480d81768eeb174c3ba4b7b840642bc5bd50b3803e0b743268050a16300940bc8497211f42440ac46798db219e2601d0af1805420e245849718c531ae352865684030abc1588091040130ce05d809b18233c3406e4c0b805e014a5f2c4790b092d0615782ad215e2d045f290b1040e31ac61985e905452ffe2b38093075a3e1a5a0d0831682081c10181c1211e30425fcc19921012d068578c0b18062fe40bc819521022d025fcc02502b2127c34586cd05ba0de42c4856717f20e0c5ff5083804a42bc84d820d042a2f845f58c03210605e40ac868b0d0a1b3432482dd0af23df2858c20d17c942be15782b1056607ec0fc8473001e05da856c68b0d9a1d32855c2af056642a627981b8a14f3fac2684fe79fce1aa2852c3ed1629428e1f18b22a14310d4038811a849722ac12588aea13f167c4c8509d8dfe1a2a84dc2b105664266261804702ed425e25582eca12b159c2c144fb9e3e13ea849c56709361622848c68b0d9a0b6a847c2b1055a09927bec4ab1ef93e2e1e88f8aa11b157c045835ca117128c844c3af05c5421e2518ffc975f0ac4156826510162eba842c49d05c5420e15882ad04c1420615882b3007605ba83fc2950e9d41f615385b50e5541ee147829514fd41e635086b8a0ef41dc83c8ab90692))) (q (ReplayFast.packedGroup 6 0x11041f18c55177e2d5c0c0906a98530ffc2ae83c5088231e22aeccb30aba31f2605c09100312dfe1c18b7e97372e442ac8437087210f41d98ac315ae2adc1c1841f18aa2b741a2850b15b12e462ac849f1ff92dfe1bd8c5c96f70ecc7c84b41875a0dc22acc0310ba2122c2ac8ba506462e1c01282db0d8e19245c887758916063c5bd45598062122c5bf8b41175215645c6831f170e2e6c01287748ab32d04018848b0ab22e42602c02505b515665bf85d11752156416487291e3e14ec27c85d317352d065bf8b4097bb10e421e831a96ff13942738b8d128e2de25a0c03116fe2e5466083a906f22e1c2458b4105ad2dfe27b80310c3a183421c806f170e2e6c18f8b8d07fe15245c8853b15b101be245802500de0b6a2acc43b0872155c2ac8b9519762dfa5d5c43d19b232bc64b8c7b0a760ca455d4b9f84a22da606e8f65056d2d063648f1f1e592cde5ea830317552c4e2e9857c95fb15e45894705887610f425684ab0e09196e016865a935b0ca41fb472f89163ce2383c48b02b11c16645830317951ba61068b7e8ba310ec21e84ad09562ddc1818b8a8abb10e421e8329156d0dbe1d1836e8ab710dc21d8ae1209a2b4a231c3b11f21111621d843d095a12ac5dd830318e5110e33280e0880f1ba419a440588c6117462843c9887610f425684ab078f2edc1818c4a866706042694331886e10ec2168439087a2af45708adb15a60ccc19884450886101c20283c9078e3c0a29fc43b087a2f141818c7c8a73065460544af8332015a249c43b087210f41698f57065a111e1818429841a2fb2196c20d17590cae21d843d179e0c0c64742eb887610e466342e9887610f425684ab178e0c0c64042e787fe2d0216fc56905b302440ff406f8d9e1a3478d406d84560c32018ccbf0926319c018806f0e0a33941d98b9f004633bc1bc82d90d8a1bdc36e83a519aa0224195806d19460ffc194835f08c60c22036c49318ce00c4037870519ca0ecc5cf802319de0de416c832b0d8e1bb436286f70d9e0ba416f80bb074a335404482c5166e10b44a38bdd065a01b422f82eb05ce0d7c006840300c219b40a38143069d01b6196849318ce10e4190861d0c1a152403780310e0a33941d28cd505be0ecc5cf802319de0de416c86cb0e2a1b1417480bb01120b1459b8437085a10f44d6844708522bec09d80fb00da19b2223c439087a2b641a28ab6865b124c6338439064233ec247894717ba139c30e860d0a9201bc018870519ca0e9466a82df07662e7c0118cef06f20b6419583cb0d8e1bb436587150d8a1bdc04482c5166e10b421e84af135a19fc2ae853f088e0cb4302853915f914fe21b842d0872109c59085d10a721812257c3cb08be12bc173835f08021814223853f06990cae03780310e0a339467783a519aa321419583ff1332328a195cc850d961c5436286f70dba0ba416f80bb0926319c018806f0e0a33941d98b9f004633bc1d28cd501120b141bc8b37085a0d7c231855d0ab60f3c38487071332328c184830f00da0cac031872f0cda111c09d8428935b0b7c03780310e0a339467783a519aa124c63382c507fe0d54651894706422f7467d84e7091e19fa16fc49318ce00c4037870519ca0ecc5cf8023074a335404483790c3a18344d68ca3064233ec65f854905be1b1436886f706ba117c6218b1705d92c662d2875d0e592c5e21b843b159e0d1456849ad8926319c018806f0e0a33941d98b9f004633bc1d28cd501120de41ff835b0c9e1b2c16c470599de01bc1bc8031087210f44d686c50dee1c1458b83ad19aa0f146428c29015d2c5e1ee849300de10ec21c8b9f07720b4c7ab820b180926b62498c6700de0de45a74705887610dc65f870388822b3a249c06f00620ba430e860d07520ebc1da8cef19aa33945cf80d516d227bc64283c5063e0c8c6518549197e0ffc58b406f806201bc7ec8c6680df00c46608cd500de0e0c677432d865a111c30243f7806612c4178406f85d210dc21d83f515822b141f18ce4806333fc30a860d087200c4633806f19ca33bc1fb83a319aa0c7c1918ca319f617ac1ff85d315b90fde1fb806f8062319c67f86150c1a10dc21d8493064601ba249c2e9086e3dea037ccef197e33ec2f584410ba62c72018ccff00620de40374031804a33fc10e803088573e7c2d6403196322e7c67f89ad0aae0d44382849305ba1b2c38a86c50dee0b5416282e9166e10b412c857719de0ffc2018ca3128e2f747a2842b027602dc1db83dd00620d741abc083015d00c605d858d06ae037433287030ca60f3c03080310c893d16174843708760fb47a24b1999fe26b42ab870509260b7436587310afa33bc1ff85d319460c8467d49ad99fe10ec21c8cd505a63d5c1068c048e0b33fc21d8439135a33541698f57180a2c6481f820f173d195e3828656a07f0e9c1b84b1985d210dc21d843919ca40fc8518b18a07f10dc21d843907ca42924d6ccff09260b7436286f70aae0d6481f8f91135940fe1a882d51fd732d41db4fd784ba1db27aec03d1eb901be1d0838900de2e7a655c66301592c4627283ff06110dbe1b7846b05c52c2e1d48cc093df10ec21e8caa935b10dc21c8b0919ca0f84585499d87560dc24cdc437087227bc58684171621251e21c843d128b13cc18d460f8ad207fa1fbcf9119c901be1b88cd480db) (q (ReplayFast.packedGroup 6 0x300a066c0cd196a2f12066c0cd03622eda131c0d5131a41344c440cd80560f7401484c709120094131855905e62f041b883ad019a156a179c2c708760f141be886310ca0b7436286d10dee1014179867f004e157c6058bac84c72f1c21b843b0872098c5668acf082e2762131c02b087610e41e28bc105a63d5c1058bac8003000416e41b183620c7c5dd41b180562cc45e3826303622f3a131c59f066106c618f8bbb087610e42518bc7184e06c45e040cd979e167c5e2406d8c1a049401d819904562f44131847303f60b041158621026a0f22030c621026a087410c8213041601845e78c451862303c01d819904562f44239844480c3082c109806121162edc60a8be9033208ac13340618416084c10c806d019a2edc61a8c1517d206642b48060819b00ac1058213087603345f1894318420f144c48cf715a5033625180cd05c50c0e0d99060819b00ac1058219087610e421e83a9060603345d98c41187a00ec0cc8bd1078a11c418d8c3b031e0ffc51340cd8ad20ea401580cd1782066403040cd878a03340308bc7086e10ec3818bbe80c3187409a803b00c1033630e8135033207545988bc7086e10ec2168439087a26245238ab5159a2b3c06680d100e2147c1ff84030882101a181cc0117f60f14065831f17e1032e21d8439019506c61e280cb87fe2b32036c20b0426086430e8135184a2f1461f8bfd033200ec2b48061845605bc0fd82750be901561bc8f9106f20154660806119ea0e646704061873e0e4c675405580aa0e4c1c38ccc80ab33441c08ce08057015419584c7041a08745bf802a80ab0f1c5a882cb00c22cfc00e84c700da156402a80cb076a0d743af86cf0d1a1cba065c4c70c3a18340368061167e065402a8b570a9610ec21e80cb0606322c29e8ac68197131c30e860d0a9606945e5853d144101b665a8061167e06541098b91078e2d44165848b005210dc21d8439087a131c29f80d5041600ac10c856900da0c0c0d2895912aa256c4ab83e106aa134c39a867f09c60c1c1bf406d80da018459f801d1772032c115847103f62f74135827518e62f543738f5f03610f1e21d8439098e0b4c7ab802b09260cac5a0820b0ab10dfe5ee8bba86bb10ec21e83c680ab131c2ac843b087a0de41b88b5100aa0c0c1ae8c4b070632021aec4c70ab20de41b88b51087a10ec02a83031fb20cac1c28c8080ab131c2ac837906e22d441ae832b06fe01521aec4c70ab20de41b88b5106ba2edc1c18bc686bb0de47ec406d887610f4621406193de31e44f78061186e131c5dc835d00da08642ac406d840e0844015806d172101864f785430c1a131c30e855117720d7403084710872063c223855916822f745a88c8118e60ffc514816b03320c345c882030055111e4f78bb9007601842398621026a082c109802b172208ac0cc844583f60f2613a81d286bb27bc195821d1772018423984c70ab2083410a802b172208ac2c5406186ba00ac6338b911eba2ee401484c70916064c03082150ab20cac04883c9189602d401283b30a7e168c7ff43c989460ed4270435d86ba080c5c8435d9eba12bc5dc4029894a12b42558029167e3d745dc835d0056080c2578b9086bb131c25284ad095600a459f8f5d0792156422b8c67172208540c98c8506560de41da835c879312b42558029167e12945dc80618416084c0158c51172100a60ca84ad0956018401580291852115c263820b041a1564195908706bb41d41e44061805212ac2568061172203645d842e9801e07f2030c029095612b403080d505d2427c19542e980c215a410c84ad095612945cd80cb8c3a04d45dc8c37045607f40fd800f04ea17d40bb4061895612b425284c70ab2111c030832b061a08ac6274061803a1c140148c2908ae117c2cf81590d121cc458982e8805312ac25684c700520cac0308559041a3d1c0154061895612b4014821d065500ae21d843d182d00a625584ad0a7e118c1e4801f166612a422b845f08c210ec216843d16f6174432b8379074a0b741748b510d8a022437b835d06be0ffc2018445128e00ac06780cb079e1c2433680290c8a018459b402b895a12ac29f8657074a2d44174845f06f22dec2e8808908c60f2400f845705ba1b1437b835f08060d74367865f0cc62ccc2548437085a02b420b802b099226aa32bc4ab095a01567c8853e80570154029813d005600a432b83ce990b12ac263855904063fec5f64463898e118c2528b9b095612b410e832b075e128c2c4856904162fb2231c4630ab12cce21d843d16660c0c5984c6793de2ee4628c19900762f42627cb9b1771310e61b8303176530a625584ad188630a41954c4387220ba2614c379095612b46608b5106f60ba260bcbed06062eb25d8c5a313212d4621d843d17820c0c63d4b3f887610f45a88303167d2e6e21d843d05f52e4621d843d182e0c0c5d8444796fe2d5c01884ad09560cac1968031095610ec21e844696ff3d1c2ac4b578ab200c45ab832318c200945a08cd105d2122c5bd8ce106fa0b7436386490eea32e25abc031091615645c8832116fe2d5c627802507060b743638649064211143ba8c9496ff07045a08615025a30f41038bfb207a0b7a5abc3ff172200c42458437087610e421e8b9b16fe2b5c5668ab718520c0c17e89ef004e2d5c62e8cb316be0d1c0ca90b296af) (ReplayFast.packedGroup 6 0x562622c4b1190d310e6ad820d1ac5310604c8bbe987f04fc14b874e987b03a47b19032985331c468e820b1a5d041e2ef8107021604222efc5770c4e19cc33a875d0ee23dfc2ef85fd185130ee010815881c70d8c83440df81c6043406f4c378226040a61ac1ed043d30ce1f984549857108c3738f51021130a629e85a6984f18a43384955927224944aa88ce983f0bfc60bc073039d2b065e080471581057e25880330d22057a605ca710492263a53dca7b04b2091c4554a7b91f6091445c497194f60964123897094f729ec12289ae980b010c0ba4185830a34d40c38d20830b065c0c28dea980705147e74c019ff20fea5fcc03907b52f7e4a980a313692f765dc8ade97a329245268963176e28c25e5cae5131e2b7c1f68ae7153a2b7c4ef842316992f2607b82829783011c0b94b0f931e2bf657283ed15bd267e1f688b68ea33fe483b464b828a0cd615b87670b5903c62bc80a907d63742053c0a713520f9c4cf40a787da0fac58740858aee2bf2031c751165d01362bb862500d610d40a185a90ec21d6c33586b7023641f439580dd01c20cd404280630b66028c053804d01e2192a5dfc27703fd2eee3af9048977329c45dbc14707da163c05c862f089a1c7c5d9c6690d4a1d742ae80dd041e16a21a9c99113c22b6c5698ac901460d4a5d8cecf0a7a3b425d5c6250aee16a25d0c62f028e0fb422646d98d6e1d82348c6910db21a525cdc3dd08a92e461f28fc6968305345a04b7b810242ca5b8c6c1056d2dbe7da844c96af03745a8c11301fd2d366e28f1d05152d0631b8fe9051510ae215844c967f163c2d64b33803e2cca59bc03d1f092cce028864d8c9a1d32598cf9f08992c5e58b825304a226ba58bcaaf04b22602589c03d05fd2b062988538945312b426842e984560ba45e84a278c26182c2f8448989123ffa4f4c3e518652766839801893a314ac83745918866164206dc14701b507d623e81f4931312145fc497d891e42b24adc4151e45256624b90748dcb0d1c372495782823c4a4aac425203119c6147867088c30504230406d882e01b249fc4891f5d21961578c908f7f121460147bd890a3caa3b2c41720b51d7e1f6904a8e6318bc3b2472f892e3012322c19d0c891c4e3208f2e82d303140b444638b36118a384c01d0e5d06260c48ba08e0b0a448324703874e3e2a373c1411fc11b0e162875e851718dc36140cd819a2f22144c6e70516211c14487f285170a2c14b87d48dcf20c442e82910fb11a26244874c8caf166c815464589363e8a2e8c4b3096a188a2aec58f044d156e56b8917068e2ada2a4c36b08190db600780c306d913be277831a8a7f067c02f453989760bfa269c61f0c2e10ec06383d9095f010409b416982d208ea254c4a90416087471644a99b8608346b944938ad607fa231d05301920e941ec4461882e112222fc7bd0f7e1202223c13f0292051445244458e261bea203c4070156028c4be4407927e02a44e8435386a6106c6e3440583de087a1e4c52909010dfe18982e5a02a114c08e8121081e098e30986928363182c30985ea80db03a403641938282040a036c14102090186654894717bd015621b843915ae276c2118adc80570154585802b00c20c7c30e860d087610f426383230a9201b465c8cd1193a33cc29d8329078a2bd2036c06d0c3a1834263854905ca10ec21e8bab078a0ffc55a8b17192901b621d843900da0f14566406d8c3a18342638549086e10e466c8caf0a7611045904061996a0154670831f19362c2c66683ff00560b9418f855d1935015665a802b058e00a42638061091201542ac8b571682064c0368ce9199a2ff4012855f1e22138c2728bdd193501b60c984c700aa15645a08cb516ae0184131802b019a01b42578489004a0b6c36286cf0dee197c0d8853916b62d14195c3c52119098e244802b019a10dc21d8cf700da12bc131873b0d9a009416e83e907be2b3a131c48900523df4267853d065506c61be838f19a1064e26380550ab22d0465a802b16ae0184066830d045601b6244806d19d230940128193196606c47b0406d8c3a183421b843b087a131c2a4806d0b462b4c5709043078a32ba036c61d0c1a131c2a4843b184230ac60f83c50a762b4202ac06106fe01b413180550912008c16e86c70c9200ac17283c9128610dc30c840484c7018402a848900460b7436386490052082c3ba8bf680db32d41e380cd04c632d4109806d1849101682c898c8793063c7be40878112021c5fd43778ace0dda1bfc0cd04c600ec0308055196a00ac244802305ba1b1c324837f19ee01740bc8f7c86ff122401182dd0d8e19241bf854319650e063ae85a886ff00a40c784d084c7018402a8cb50912008c16e86c70c921b3c32f86c5014210dc21d826307020dfc1dc8ac107c62b121c0c43b08720b4c7ab8381078f082c5fe4381887210ec1698f57060f0354183437f8da2008c2448cb500562d7c0cb8b711965098e65a806100aa122401182dd0d9e198c21b8439130e262c4c68263086e263421d8989209a3382131c0a1087610e420b83b9015a159c041837680c332d421b843b18ba0dfc030826316990186030837f996a317401584c70ab22d0462c83c518c210dc21d8acf088231521aec5690b090cc64f489ea865706545b7430784162d12179c67f09c62f720d8c6c70c92)))) (q (q (ReplayFast.packedGroup 6 0x94454f4c8794ce3ce25dfc61f0c3a185c11e8137190e2efa872c28d14fd438e13281a2a1c33ed45734b059fc22c12643c61f0c3a025464350ab8146277a830c9f5165a413453c4bcba1562f2a5a6d06103be2d3452784231379437e1f6886a98e3051c63850dd8c620ada86bcae913c2335454f4e9387da0f9458d4e919d2614f474850c78ad207f2855d0ab21ad27e659589af13f23ed45974d77841a35da19ac631066933fe0738cfe9c63184c0dd827f21a9196e75584970cb537366e6820b1c61194600e86508c9718c43254ee59aa6431c6a04df9808642425d8cbb10a861504772465b9aa6196c6fc50db835206b47c549a78336269a86cc61f0c3a154a86bcab10532274a719d0c3131938c6718853d1c65435627881b8a17742ec8558299154125f66a78ea11d9e3b444be870881a7034c6de50d38cae413a868c49b1f15433e24e8f8aa183413c8608a9a897712ec17d50bba176273a866c0a31fed14e60238538a197413457150c99da23a84863c491189d415e30b8f5f07b23d5c29c8047134e0682827d04f20ad405e06e8a6d817602e45364ef182d207d242dc80b0f6a05a480b45af9eba16ba3dacef110b609643da49cd850e0a4c14a89cca18b0fec79cc61707b63ce41698fa0a187264483a8992a183263457089dd159e18c485cc0bb16d114ce29990b3217142fe4768a9ea1432a6c8508adea17b18c431a8ae4a177277c0ef89bca17312f40d250b789323e2a859c61f0c26187430585d11f1611a42994a778b1e29da830c9cf15423f8454d428b85161af40d8875d20c142be14989e2a15b123c5994ff7827e0a4c8218ff701fd42ae85181df214b0a4c14a89c4a1470a4c14a89faa123187c309861d0c164242850c1df1491427e02082fea13707bc05f50919f1e05da841c1ff047942065dd9056a0eb3f844a0506f87da3f82835c3b90782159c2c2475f8ebe2b82832c3ed10d941862b885aa986f096c61b4f898c26182c14e85ed1fda15a408e8f88902f205c2ee4c3787d630da82dc50b205615342b89059098e16aa82cc5230a4a185c1f583e50f2a1e4c4898f6512294156479904d1189414e7b28a46a09b028c09d86250aee05ca436c5230a4a185c1ee83eb20ae3d7c4368ac510d63dee1b28fa08e971d2c13641038b66107407481029c1f15dc3178e0e9183230445f85b50b1e3dea070c04b01c1406605c858f028e15dc5db808118e13dee5d9872c99ff108c67f89569e570fac12c8f7a982330442d649018276406234ec0b912023cac46088c90aba15e405486a30d3a1012795c90103de2302480c13b0172163c0518f7b01ba240433281ef1e553ce679c83daa097159c2bf83fd1ebd2ece05c858f1765412630b81691e32032429c8f5707b5410e09f8293056d40fe0a981a0a07b052c1a3844c9b8b02e420281ef1b8a1a6a819c11f08a530de0528145052e10943a786bd0d7e19a433a8c369ecb3d947d04103820619de33b8f7e82e702e42c78efc818b08e411b80c502e540ae309860b1fcd3ed631480a308463ed280cc0a318213f76309861703e63f7411e4fff8c260d8c5c0840909763d261898f489e733ce41ec4ffd8a163f3a7f4c28d00f53f9e28585ea9e37109478d4fe18c4a05047d74fdd824e0a0a7e7c6130c1615fc2f54cf587da051c05c862d176e028c2a18cf501b93f1e0a98157046d3e7e7cf85aa9f73184c30585ee9f5f0a647d74fb58276112438f871d0cd23d3c61bcc3701b93ebe21185771c1f383c2244fa78966136a7c5c4b309b10f2629683c89ecb0fcc7b24f878d7a1a7c10f4dcf9b1a14f46c54dcd9b9e14f46e64b69828a2da27bec57713d13dee05485791df92d061208b4096d3028c1498b689edb07cc11e4f6586ca3d7e1eb83d3018e0bfa7aec2d3059e0f4a7abc15705a615bc240472584be3f740b187249e8b063c73d4f3b8922056279cc36507f916be53383d88b5716bc2fc85aa9e5b01e409b4f2b8d421572512c5790aee2892707c71f0e3a1d7439985a90bfa3dfa565cae90af22b2a6fbcdf7038e383a4dbc0a9136d03c652280f114993c8e52d8a61176e28da78ec5b301d23c6e2ed86770205300e05d8c029e271a941134f1187f63c441fe4d27831e05ec6934f1186c62e025b8c28516e13c362c081b09dfb30442d44c2b814630aa6f5c3ed0c5e11326e2c6a11b89371e00780789b8b1ab411181c704dd1426284854c8203028c12c83ed0c5e04045b74d73819208f20a7c14f20cd30ae14c8c2a8e4318bc2bb84230dce0a6439049ed814602a44f64d5b828e113438e8f4f01462d445b74d359f4e112a67fcf51089133ee190833c9947039c65146678aee1894333866b0e661d842ec85fd0b5133d63358761167d33be1068d2c99cb29a44eb8a81197f039c65f4ce19e76038266ac423052e2d32080c11302013346093823c998f02e42ae40f5881e102407a8f86998318dc7dc828a845318bc1144cbf8172028c65143cf8b1a0f3a114c147045132a6319844c994704ec7b680dc992306940b1826503512d061498b40845308a41f68fe693ab039c4ea80dc990f026409b4c859e1a03822e7c5cf0e5531e61fe836307f50bd625882f498e30fb431780e11e1a16a2633c0c90475197632e868298b3003c02c4c5184420992627c025211d1bf627384fd0e7e1d2477e868d0dfa) (q (ReplayFast.packedGroup 6 0x70c259861701e20b3c49c49c392aa042426b854700f2066c1fc89c3038628d451d8a271f4128ee305861702ae40cc4d34a359f9e0ef24e1c5471386289e16882cd06492556084807902a20ff41fd89550376289a40cc85903ba2062513c5250a42135c0cd84b30c2e099449c80c9213e289c5df4955821201e42a381c313860b3c4aa480f901e077442749c389ae03c24aac52107f6135c25986171271018e15a823f050a0a6c15082b900c524e613280c917023d5c4d348e98f46077c3c7410992723fe4084406392c2018c0f089c3146a32fc51d4109898e01e485b90d11272162c1ee823f14ba04222efc13b01462d5a203c1ef0e0904261ee823f09a622a447483f311ca06c405b895503be230c4838407121e04ec21282990bbe042249cc4b309b242dc868807907ba08fc49c858b04be16dc5d88b2b12e241840f08bb9937e28cc8268a5a9657430c595834b13be3f845734b2b97a207845dc4a5994b207845954bb195ca2ab60f08a4c92730f7411f893914bb097c2db8a52916b24d445a88f7209a2332529c65b0ebd16de309860b0b6d24e685084d307ba08fc309860b11520ff47dd88e511de230c7f0890e91df23bc0ef8cd5119d202642a81e1101123be47781df127129160ee897a9367212c54a8f65152d26ae2928617101e20348298a4492f311544d740798c16113c03c49678b1623b2278c13f09e124ae09f858f09e1239647288eb117a18d4484c0a316d2044c7fb49018b1e0a5c19a48e989a608fc47489090b1a02ec480890b119e18c45b4490183be18b446189010b5923a647288eb117a23a431a90b891db2414476891a80f301e4481c547216d238e47588bd19ea238a398c8fb11a2240c05c80a3051a328a03cc4b30c2e01e4398892b09ae14948278f5f1eba29044c6494d929a26ac4bc89b32082309a495c0790ebd242648481df12552596259896709ae22c42928617209e3d747af8a4112fe07744b24a4197761edc7bd49af953e267e0ee8a4c92d329640ee8aac92cf134c4b3858b97c2162a4b3c967133e24c24b3c90511db077c47344d389a623b455781dd14b923b64768a4089a7134c49b4961935e25a40f088b89153259c4b088af03be22a24fcc90b2086233a47ac58d11e9259e4c088b703ba259a398c079033e08fc0bc875f09ae025c17182cd0e623ff4719497192ca26a40f088b48ebf22c44c781e112c51cc63db8fa089e30a4c19a409792e222c203cc4b30c2e13c47ae8079012e135c2928f5f20ca0be41b288711f41134e476890c85f32eec3af83eb158901e630b84f11eba067c259860b012e135c29085251ebe3d5c17c825f13f20b0414d82a109a60bfc03c8c8721b211fc2c28731185202043c944d38c2e3d74008800f09a63e841b580f885f312cc0cf84d70a42149413280c920ad025e27882f904be025c4fcc617023a047c15c83d703863864718461f83860b0408e8e3085f313c40a880978c2e3d74259861f0c3a42cc26c846f14ce16bc1eb82f90672025a42dc58f066913c60cf80d285bf0fb41f28a5283e7027416f83b881e30994305861f0c3a184c2e8861702aa13c486a848103e638c409389a681a703c428780d28a670a3c4e540d381e215344fc828501e2135c2908523209e0fec30b85330342216c1508a7b01a62ec40408d33042634525d8c91d118a246448f82591f6929ee0a98617015e005c0078fa103ea424242dc1a102a6413c1fd8a7b10b62c5a299c9f903760a1407884d70a4a413c1fd8179047e066c5d882a10536097c67285330cb602041a38d291a4a071c5244bb1847e06ec1428525209e0fec53d90c112e20b341718a271f421f6c42f884b10e20d1c3188d5a969b3cbc08f823a81a7353c0698e6c944f3ff41de49f981e2135c29284bb209e0fec0bc86130c16070c0aa90d513f23fb415e811d023e048411f819b04be09fc0248b4d12e20b345138fa0969b1e5482a8fa11f12247a4fcc1c321aa055407884d7209e0fec0bc861714f625c41668fa113f23ce458bcd33010239b253dd04f123a231448a8919120a02ec317825916d1289e0fb801893f3066c13289731ed925f652481dd123125c6772808121911cc66de821d1da5196e82a891e8a6737dc5e844ed8a861cc21dec2a31fba0992078d04f01e213b485b85330352069480283bd2122097c28b8b16877b00fc67d40f1a09e0fec07890cf1762246c5258ae515be277c0ee8a9d04b23f8457383538542289a078d04f07f605e40788bb112fa246c0408ee481e303c482783fb0c16185c7c590b321a211ac5a6829b0cb608fc4b88f2f0342047c090900504720cf404e82d9077a0c4c12c83528cb70a8414290db0336097c53d865b0a8227e448d8adf15ce4064538465b9aa6020432d4b4da1a2413c309860b0bd62c5a078d04f07f6182c0788bb1169a0af411f8ae515be277c7f08a2715cd2d3682783fb1762246c2c5ca4b03ba2a72078d04f07f6184c3058f8b21a211ac2f681c3162e0b0415e825f023a08fc718858b1c320ef407890e720aa078457289df209a29c258bd0a1162e435c85d8b4d179529ee15a828517b925c653d897103c228c41268a4ca17f233c49c904d11f12c5e58b8259217d2f7615c825f17a2439c5ee81e120ab415448e4bdd97ba018a873c91f03c22b9a52ac92d1642078452a4f3984b2) (ReplayFast.packedGroup 6 0x68c01d909081ff08fc06488a907da1e2431786130c1603fc124824b0b5a202409c808106960d1c7ce8aa9154e145c7dd8fcf079104e61f6862f0c26182c09c8d5a849707a40ee890913810926064823f1152051c1f6862f11ca24140fac1df13f2233c35f80a316d20a4c33a8b5083d7051c1f6862f0c26182c6f5871f0e3a1c9c3348f4f0d8227e412488c30bbe04e614285170be103fe11f88a9028e0fb431780ff021207a40ee89c11f5e297a084c62f0b5a3ebc29c40ff847e22a40a383ed0c5e239447788c31f5e243a069c1a9216a068a064c0131f962ec448e4097854201e628b8f6a802701e406482c3012e263430580c900f20b0c15e81eb01fe025c57084d7054206ec43680d304b22ee40098e07162e071c0ce8de6812f03fc26b860b00f20324797811f057a0704161813903ea0cd41de824712de135c0bc86171f8e05a4125805907f6025c1668108877b182c064807905863cbc08f80ff09ae07d419a82bd0542430a19ac61707ba413c3dc8a4107ad07d609c80ff0a4a135c0f580c90c1601e415e829b050a0b0c83280d304b2004c67283471cd904e607f85250c1601e406482bd05420a6c161894d0272091453980d381fe01e406482c30c2e05a4125805901a504e607f8525208201e406482c30c160af4150829b129a135c7978139037638144f080a31856360c5308a7b038e379207fc1eb0c1601e40648f2f023e047409c82bd05420a6c14282c30966185c0fa897114b2096419a8a57151e27d459680e7014615dc2da80ff1b8a19cc53c869f186a08e219ac61303c226fc52d80a3020629547a4840e83eb07ac305807901923cbc09c82bd05420a6c1428335077a09640fa43bd8c5e0ef44a589771362039c21185b50cee255a1dec1e1069624f44af867112d507d626383ed03ea0ef2042c0b713da02142c38d8e877b43844ef41f587da18bc0f0834b1952356c38f81f513890cd65d881eb80f2032416189190c16032403c82c3057a0a847978139077a1494278829b050a185c19a842b03d605a4125805901a641d445d41eb8c16032403c82bd050a0a6c1508f2f02720b0c1de852509e20cd421582b502f214d40f586990e9207040dd80131c0e39f42488f2489e322e449988d11276410461543bd8c1601e40648f2f023e0af4150829b05860ef2215c62f04b2229445d8cff11590ef62598617219e434426c891d077a09643af43bd923211ac19a81ad14a60ff411c82d9013a0efa19ac3ed116103c630b8347154e03c41e4428b8c5e16341f0842a8493410c0ef88bc83eb1d742bb85aa8193092430b8079019205a426b81f50c2e3f1c40781088493162c0fac0790c2e03240b488ed09ae185c7e3879502133e84078cfc703e9038612c897a81bb03744868259115d0376128825311710326259896709ae03241ee80dd04920384078897b0a4a185c7bb83eb101e26ca078c3dd12f103860ee899f0a42258a06ec0dd123a416445840dd9162419448e40c992ce149426b85470c26182c06480dd089e114c2f5811d21120c942778f010ace0e942c440dd81ba03244b385250a8e202c26386d9077a184c305814903ba0a2c14285f081bb03244b384d70a8e202c26380e101e2243447888af118602e409d80a301ba19ac3b0905a81e3131c0788631088e184c30581b10ae216ac2f88b710ec503c6309860b20be196a070c80b120a14944d3828511ed03260788079101603244d784c701c225ea078c80b019226bc26383348193202c278869d12ce03c427884d7098e24e42238109019113c6405890d117223ec49d80b90c562da446840f192ce149440584c701e21b6427883bd94ca0ef454d44f183ba13c236cc9670a4a202c03c89692082004c73640f192ce149440584c701e2255434ec8c311e222bc826890e8b6f1b642d245ad93a607844dd45399562078452140e182862994550858f017218942d680e10ed514867bb83eb1355032645780c910b622aa084c1450212416448f88f312022312070c15b0ec2068433580e086a7125c62742f580660bd2125c4b309ae1484292904880270fec25984d70a4a092c0d08b1300b2004c0088c86849714940a985391bf24312124c52509ae12cc30b896505f2413c8328f5d1ebe20647bd40c98192092c084c25b049a23c2064c90d1172092447d4079847e01e408484d70192097c2db8ff90a4a151c1ee83530d3a249c4e38a751fc229ba493ce33124e2edc80c8347157d249e86589dc8d3b29cc2928abd13c226445748ae1027a028c05c8629068e2dba2dbc3dd047e131c2db8f69050a0a6c150865b18020fcc49385ab0ec21d6c33a866b0d5a1a7445585df117d1a7634e88a5115a101c45d469d8d3a177c31288d2924f15dc2bc89268cb71cc445c45b78a8e0f7425983fb0a4a185c3ca88b10f263e8432d904b0b6d0ef63178b3f15261d84391903c866b077485283bc85170cd4145858f146513c64de84f10b1e28cc66a8a3691ef03c44aa828b11ee24ac46649a78a4a03c448286130c1617c44aac939123e231409f8cd5066a163c47b4939852a247a078c90d11a223ec499904116810326084807912aa270c1f980f1037603221dec14903ba0cd42c78a308193149429084d70a8e066c259861704ca24e406482cf05fe269c00884e11f4206c41de40f19386042429084d70a8e))) (q (ReplayFast.packedGroup 6 0x1b1436888d10932335c01388d5043a2e8a46ac46f08da024c00c4027886a10cc013803d05de3222468c21d173a120c012838919a633b44688e8519c5234639786cb0e2a1c3c2188433085e0e541f78577084d0e261c482dd1e6e159621884330aae0d621a7c435085e0d3c2b282d6888b10c42198557070a2344222835891a310c421785d3070a109a37ac5d3084d006e00d8c2f11be084c5d3401b91a231b400d86eb0dba0c8c68086ef063e329a377c43508621394184401b803623bc67e401b91be2e9c46a8b73003610d421786ef02f2066c5e68081005a197e1a780510cbe1bd2377c8d516e610d421788f90daa1bbc040834e91f32344636849d086621b426e8bcd096e1a5464648d591f21bac36888d511fa33f40cf805c91fb23e437586d111aa1bcc39d88d118da237c5d388fb191a0c8c680853b090a23f4268817900b923f62568bcd03323d4c1058c0c91f710d4219909691f323bc29f8cfc91ef3cdc472c431086602241ad47118dba1c4246fc8df1a0223441918c6c91bf234463688e519fa127446f8ca705c610d421884e506121b8c327843306f20eac66d835786ae0d6a478c53b069923964688c6d11be329c47286eb11df10d421788ed8a860d32472c43508621b7418484e506463402471c435085e2ae2470c63f089d237e468831f18d9235e01782ee91ab10d42198027007a0bbc64648d1892e10d4217872f11561b1c376834f03ce313a455c435085e22aa463c63d05790c3e272830e9187125c5b2414d829a3302460c143009e3f5a261c047098522fe7778176917b08741068d708987130c17f48bb8b2e0f6245cc2d306ce3a8a45ac47108d213722b5c56b03f522b6565857b0aee2b22455c72f0aca0d32454cf85096e427c0238f048acb1bbc36445638aca158c311486d83363e8a42dcc25184604da1e7c0bb07ca0f3a40cc63302960d2c226437588e211e41ba800f05fd077e0ef8a0111be077450648178ba21362409ca251025077e40b81e903be235240bc9fd03c2235a25dd00503aa14c425d4815a0e60064751803b03a9204e511857b145d203e50788e103d228b202dc01100b503fe07f8a1e86ef0f041bb83b8901311cc2c4410d896e1362085c473213d00de02d8037007a0d0207fca15143a236407f8a0680830c040208692820f0434085810685b31af435c86a50d5a0b6411347a58c26181c2a547a18c26181c2a7478989aa135c7a5477b805600c23b5c19b09bd16b627b85ac810b050c0424767849a331a1b6c59306d91d8e2cd8c668e7b130c5e04731807a2fe225ec4bd15811cb656f8ad9082e277a36cc12708191b06376874109fd1ad631689e88d3b12f40b84699940e287412d89528cef13942738e028ce7063469346718ce234ec0c08d228ce305fc0ca8dec8cb734cc0bf8de68c0b287450c83ed12a516b62478f5887eb0f441fa419381d2105c0c942f997760be44c6458b8b1a29da29cc3d9209d14862c7822489e30c4c19e44d387fa0d9c1fd442b83660a7c0e1440f8dce1dec13943bd87ba029a083c1070ab90cd6153858f048e07bc30286ab0d6a0b7e2ae82d9822609c2124c5770492411a125c347152509263b385aa83eb1d9c5d5404d84b20f942c680bb009907ae12c906e82e702745c041618066058204dc0bb190a026a0b4c4251f7904e61f990068213028c05c824d03de039c7f48cc70bfe041e63a86a28207205c13940dd83c22922064c6630e79029e2d7904e80f30a6408140138192004a031cf0d1f9e3e82009c61312ce025c4b38ff900c6259c03c801312e1018e4b3807900c6029c7fc80dc81ff15dc312814904a641fc3b3809a81e308646e140a792ce184c04b4085828a04ec4614013828601e4031861700260f7404281e1112622544fa8b2d014e3a4c051829914ce040c7838b20810b0fac1ee881305be20544df8a5b14a2299c05182991e0e040c52a401380f2018c12c8143002603c44fa8b2d01460a643128577209a27a40818a7916362c8412f8fff010903c6305861703c2204c5dc8815137e097c4b980a3057a3bc411c81c105360b646e740dd8c2e25c4498879f0f42233449a862d0276028c14c810304b215dc4f48a5501ba24a421289231ffe0d8c53388b507ba0f5a06ec299020d018e269896101ba29641618f6904be2e6c03140dd92660b0c7b4823f04be0a6c5cd873081a735ec1058e1080f301e4064c0131f9501e600980d301ba01e411f825f0ebe032430980f101020d2c1a380ff1392406404b89fa81ff0fb431780a301be19a438f8461012e052c31783ed1f5e028c2178b0514fa2c9c05c8fbf1fd22a42078c3ed029618bc5db80f103c227247d7809714f903c65db83ed029618bc21f89b91f5e025c791407981ba0324458825f047e18bc1f6814711c60aac03c80f1217e233c47c82a11f72028c2b8817281e3184c28c8345012e051c1f6862f085e03c446388bf11a6163c5d988c10e5a16cc7df88ca81e3051c1f6862f1f5e33d447e4079828e0fb412f823f0c5e184c6f5871f0e3a19a47a78bb7117e3ebc2ef88fd050a01e206ec0c9002622a43c480ff01ba09644a4814707da18bc309860b0c2e092c2d68109049205a409c8081069603c47ce8fbb1551037607f88a9028e03241f6862f0026037447281f51186242c7d7890f03d6145c3d242498352) (q (ReplayFast.packedGroup 6 0xbe42c183fd0946127c24d8c5b05ca339a188c617004e04bc19c83db07b20dfc63c40278622215c188802709e20f4419b840a82d310948088168824710c40914311804e0f742188adb0247262c12c8122824f126c2c1412388622b6c00d85710c06044408c85fb1dfa02944ed4027804e113c386402790ae009c1898126804f006c09185670c2e3d74294852d004e1202093c01b0946126c09382e5189a0d3c63242e585ca1bbc1888ca085cb1b74362872e824f006c24d849f194a1bac67c41238c2e0fd41eb8337024d009e217837f10d5006e0918027089e1b1c09182e5004e1bc4304844506d6006c21a831915651b1e09182e5004e1bc430486c7088b111478346f1886a10cc55a836b804e0dfc172431991a20e5446f4027886a10bc0138ab885ef170417b826309010bde1b585931ebd098e18b8408804f0b940918027085e098c169841106d621ac1e486f105ee1704240831920251bc61e4833b06820c6409788bb09011046219842f159d098e172831308160b92093c127025e098c20843f587aa0f4c097861706810b962178703086610c456683f502460b941eb8445823e11421fac1230c12113a172c70d0246009c1fa8445089e1144304860b023e0b4c21a843108662b3455b886706ca0f6434982f705c911163868123003610c4227863b0de10fd6091812108a10b9618a84808247048c218842f05ca2b5a185c33b067a185c09783da85cb0c2c22284eb02461d14172837907e91d161858445081513ae19d833d0c26403a205c4090816184c806430b886a10bc091801b05ca0c2c275448781ee3f32185c123088a16f463c840885cb048c2228435086610bc172874d06162bcc5768fd316050c2e22281230e9a31e418586930252102a185c74d024631e42228c6285cb048c00d8431085e0b942bb8b2285cb048c00d8435085e0b942bb8b0085cb1114172830b0d260cec09483d108150c2e22282e50c263f14091842f15890b96219842f159e048e091859f088a0b941c481238036121c013830b088a0fcc09188ed0e8a23bc21a88d491df1a4c19d812105ee114c31f84d891db006c013830b07e6121c3a28f8b0966149c00984dc824710b483387450242048c47686c10d2523b621a8431156d235646a8abc8b8317042e28480890f0c2c1ee83f31ff2121a379c5250d25121e5648987152a096c37980811225111621984350e9a0c4c55a874d0626009c00d8435085a121c22288ed07e6048c577857b160d23b621a842f0e9a0c4c55c4445890e1d34189830b004e006c6768445086a1d1457744878e9a0c4c1858027003610d42438ced088a1d14559444586160d8c2228cd2890f009c168874d062e10bc21a831311da21e4243801b085a15dc58188ef0af22bb2477c5bd06c63c04093812b07b612dc26c902b0c72188a476c74d062610d41f98ab3085a009c091801b086a23562ba8abe8247419c31d85bd02463f9c40b474d87ba006c218859f0e1a1d3446a8579134923567fc830b08622b6c54c825b13b602943018111023217ec608474d87e62352222c30b003611141908cf88e8b33b41cd82e318c91c36218842f15ad1c0e2188ad68de7180c08881190bf63c3a378cac315ba15d456d46c18a4a3e2a2b2c435086210bc57d83f315d513ae2bd8b02890f12d42c98480890718e42a7434f8a76120a185c34f090e0c2c29d801b086a10bc36086f106f20e8c667856509d61be2378c4870d8f009c17146c1804e1c3400d830b0a76174c37a87150e8a13fa243c30b0622317c00d830b0622111462b87030ade08345f3434f80360c2c188853b004e10d4217834f069a1bc438786c106f20b8c46f86c0869f337c00d830b0622316c29d84870ba613e418f8c98862323b437686c70e5d0c2e00d874d061631a4188839b19e10c462438c69069e339c16b86c50da21bdc47d8565191223bc66b430b8e9a0c2c19086f286170c8400d83110616006a468c8d118b5237e1c88c5e8e9b0c8c18f86eb19491c361bc82e28dbf10d42198af68617121c21a842f06161d3416d430b886a10c4217800306161c3436f44eb8dda0d32188c1c1043630e2032c4350862019427583108e2318ec22744f989ca1bbc77a84f889431bbc38886f4890710d421786ef069a1bb436f4027804e120c250849d0a9a150c21a8431085e2aec56f837f15b11b06219842f188d120e013849d094233e4241801b063e33b465085d30dde1b7439f8efe804f009c00d88df18ca12646348c5f0ba610d421785410d820d3246fc0270036317c379846b0e060c8463446f3989a1bae21a8431085e150c1a686eb0de61b7439d830908ba1dd2381c435085e14ec222834d18ae1bac37886d10e2a23ec37a8c49073e0e445c2870318b5009e46f802691df0f442cf832506260e22476c435085e23c246fc435085e1cbc3a6c6c70e1b1bb4476459f886210cc5664389886a10cc55a434f886610bc1ca859f05ae1c341f740278036009c46f8499069e120c3a68b6d004a3d821a7c6cb0e2a0d3c5b68b6107361bd21a7c6c50da211ac24184350866007c1c4834f072a0e6c1d08cdf199e2e6438188d718fd0d3e241834e91bf120c5b38ced07360d3e040834e804f009c00d48d588622b0a468c39b19bd22ae2a0834c8deb10c421786f4804f009c2a088aa804f120c01283890e5e) (ReplayFast.packedGroup 6 0x21a2036c795109e0af47fc87dd00da0b3416881010672101c225c5170649101e3a2889c8673213c3ee806d1ff20af408086df0e9e400c16682d1064a070428b8e8f051a2122082c017059a0b4c37741018dbe1d3c80186fd020a040215ec74d0376184a082c46d08ea19042878338820304f408081050ff6079c42041019e9e1c74373880303ce2252036cff90e4a04f480186df0e9e101c2258839103601ac03688490dd6040420b883a80db10bc373871d0e4e3d3c03682850e9a1ecc41d80e9057901b64ab806d0e1904063d981011089112e36f874f0e4a04f4613828d0d42105c036866f1e9e1ab438e9031089618bc41546a1885e1a84381882e8d431bac0d788230f8208fc5db888e880f1c9409e9003107a209c350889d0de2041433786ad080d1a8600b82d105a61bac15080af11161f14051828d0d411d3e16682d1064a143c3a78895069221ea3a7c347069621f2309c2d105a6408420481290c2617d23a6c2d105a64084204811d0c0f181c16041038522040a3a2c41711211c3641d80e520411c0e3fa87cd0172028c1228fe88de3400c37846fd8dfa1074211888a8dfb1fac20a87e68de31c9437887d70fa600343f846f1884620f4413800d113115ee055857b1e351bbe05783b88dd70b441698c128dbf14c416782d100ee0d0a364c52506751b1e1f688828d570b3c16980b901761a9e4108b8110fd1a866ca8d9d07fe366234dc60f013a026478046978c8209a2207c541081d076e0ed88e68d03281c0ee89fe8cfb07844ff466d936a309c50246618282105c69a465d87da02e412690508c071ff43c381dd0fed14a629482c08b37166c0f381e5115d17fe6e8820d1ae917f60f289068bf727b4055894a8b3f167c4ae41038c52108c08145a788d22f922cfc8b703c626022cdc8a712a207a44ae4589901e16240f381e51219162649b81e3155d15964928a2103c62aa22b0c1e703d228222aece9b1d21152e31e8bae8a9336b41c88da889e3192451444a78eae13c4253452982420752278c1d903ae242a253c8eb03c628fa24fc6390aa1004e2938012888b14340e14411813a3c621e7c3e5017633841e7440d8b3635ca205c47308d61362202c20d043608746b74207840e082c10c8e20840f368c1038d7887ef02e46358766820b039c148810487eb107461e417382e63c621e6cecf033e39b21c0c49102f6071c2a086fc86d70a84160435f88763fba19cc4dd1f550cd6239846b09b90c4631f82e58a1e153a16fc0e704d90b660b18268857b0aa405c866c84e309a411d426f8bfa09c2112c641057906be15088c6801b0a3c0064133917a389c1058dac8233195c39e8762822f0f1434a411592422fca075c0eb086e10f483b8cb8822710ec21e834e81d703ac63083230c3a18342a740eb81d62d8c088c497190503ae24b8025022203ac84741119972125c0128111193a251c1908bdb19e60b6c3648f1f0a823c92088ccb9087a2cdc6408497004a0ca416d8c4f0d8a05e436883f700ae2f1a083c329078a2ad2076c19d00ad03ae0c78030819318743068550817b155c1af40358cba0562006c24703de163c2da86250aee0b6408881070d361d6c3b4874f080a2eac2d385db0bb200841c98485017a1ac438280ef04e209bc08a8113022e03ac07684e70aba0cd435386ab0a6e129c0648195030200340568f350cc100361ee83ed07ca046400686d70da6193c01a868082331fa422a884c801b0034380867d006b0d6c2b0400d8d2e00340d780350a3e0bb2064c021214e056205ec5770b6a18940f7824702221da42ec84f70bb6163c3ad85a7090a131c34d840517560f7401082d9020e1d3c11086a5044a1d9c2ae8181095a046405e83350a3214dc06482df05ca25fc09989a885cb056c263845521c50b7e16f845512a103261c98423015a032426842df9456282c099c6410a95041e12381ef020d044635086ad05bd03d639e80770985009e21181412051006e21985fb0232044421884350c06006c2b8802701ea0c440998af10aca265c57f89e50672096c7fc8aa4826710d401380f51ff22a4c099836b05c904ce07a838106d6009c00d8603086a04442fd863b0b7a419c08e85490b12127c2f88abd04a604ca1c0c36b07f20c421b5c31101ea009c21a843307e62ad21a7c4b705f50c46013843508622adc07a8455004e10d4388836b070204741a7831106c62acc55f8a93157a30dc4c2438188a203d21b5c027086a275a188c0f50e221154013801b0ae217fc21a81110bf610cc5518af9132a0a5c22786df0c7e096c1888af4869f1034303844e867302941f58efc866f3d8c2ed40f591c6009e07a9015004d0c462a083cd21b903d6013843101ea0c4419b86431316096c54c4337885e10c407a831104b2268a188c431085e0c4456b431989361362188c0270c8610c408b85fb1532276c866898a81eb10c456d402781ea1c3418880f5004e10bc189840b06c62b12188c41101eb03d422783f3004e10c41bf8ac281eb0dfc2cf4027804e03d41bc83f9089d04ce2b8828521ba113c35e83dd0701048e189832481eb0de400d8587004e006c218842f08662c542de8379062603d42b3840a804f10c40998adb026610c42178ad7004e048428183dd0266048a172c587003504ce1888313004e04a47e0837f026610b400d856306f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3402687d1081a1f8a034c3e70f2601a443782ab02ae054c073860305a6309c45187cb0c5e042406d83ea8c071e4c1f381dd109508de1f382370f46180c450824303b20b0c353880504be20fc44f800d10511a9e14d80528c0708dc257c0530542090a11bc23706220f9c0e28053054212a6254860303ae1e3a188c013062112a61f381c503b2180a11bc46f08fe16140ab82370951011602284ae8d23056c7c784b90ef519e603a801887eb16d41fa459387a6195c2c981fc85e319e41784671890216ec26c464b8d2205820fac25303ea41fa00bc01720450bde00b82f68b83005c2e04647802e2052315c0170f11018e00b806283e3005c0f843c9802e0f22309c01713b1181e00b89d08a57005c29545fd802e3e82297c0170a5d176600b8f4a8b53005c4b9459f802e299a00cc0170031120600b8480844f1af435c86a50d5a089a2cdc5d309fd0c2e0ab815318850a5e14b830a85cf0e0c1734591853e3f8a2bdc025118515d60128f168acb1904323456180362e3a28cc01b18a5136e00d8b54894f006c65e4487803632da23ec01b177911ee00d8bf488eb006c60e446d80362f5a230c01b1985117e00d8c928897006c656444580363322212c01b18ed101e00d8cb087d3005c0e283e71d450dae0a08d3482130a340844339883a3c72166c25919e90afe12d864a848f091c826428985323ed213ec13b185509be154859084c309645db424387ce090c0ee81e110a9090e47483e6846f005405740e583ba0f9a02dc63b1e4d014e137805b00a608d400a80e50fe60a4c05787cb01460982072c23f052a090c11b81550386083461f86bb0e6618ac27b80e50bb109861f3815302aa359c0e38d5e84870a541f3847f08de054c0aa858504861fba072c15702aa16c42da827d0a1e1e340f4883e80a70394029885d07ce11fc237815302aa21642c282438aee37bc0e38e08846f0f9c0ab815302aa37ec0e38dda846b054c16681a081cb014c42e82990fb1016e07280530512054c02d87ff0ce20576237847709b90396072880707ce014c0eb885c81cb014c072815d052a1f620aec05301ca057414b83e703b21e3a0aec7fd052e1f3a072c05307ce039411b815d0469039607283e7103a075c3fc423782a603940298235048609846ef423581ee1ff440087cf0c5604fc1b540e582ae054c0aa827d04f61844668405381ca0fa411a805310521e2c103c1e107cd039611b846f08fe161407283e703c200543d38577015e081a072c0530f460f9c034815702aa014c3e3889f0286003441f80f704f622343f680e50862107414c8338846f0fa411a87a9105a101c02988a0846b055c0a9825f046e08d4304811f057d101e3e588a3049a3da444d834b176d0fae444840d10590fa61f5805b00a60fa21fac0e70af50fae02983e70f0e078440243e988de11dc26d83e880a7055402943e982a619ca1f3c80d07bf41cc0a981550efa004423781531f160e3602c8673034a1ffa1b5c155038613dc1fa433382ae055414f8fa48617107437542d385420554222426f82aa145c0e1422784de089a168c27b023a181c13e420782ae081a080cdef02fe34f207bc0f702010b3e1f68e0e859b004402c426b95c6277420e8ad683bf12b424583328237106c2128421164904060ab81550b920a0a059c4a703bd02962b285610bfa2372036c59b0b3d014e28781c2804f007c029401787be21d400b806d0832009c080401780da21cc2ba806d08fa11b42258583002e0b3416980b31f3101b62258860804f21cc22580270fc211f423683df0b0609ac0528017059e0b4c05a838d080e2e041fc402787be21d42258027084a2182013c44b004e1eec013845f10e618942da80e7054e112c09d86ab00da204408d887705a201a43cc42d1814a0b3c16882d30eee22041bf830b06760fa428c8f02823710d41b5406d88961aac09d88730dbe01b443b83e7086a1afc381811a804f0a4443985750c4a16d42ed87710cea1dbc3ae80e7014a40d401383eb0b51117e439844b059e0b4c2c6858f0d4d112e22f83df859a0b4422542bd8c5e11820c9cd65041a35aa013c0a505a20b4c11f87b5004e1f2416188990fe218a40a382990846028c224871d1e9e064c1ef8486804f08fc052857704b20b0c3e287ad0532009c2da85b30579117e23e846d0b0a184a1f5c47d08da11ec23a82cf05a616342c7845f17021eba1f4c433086222121f3c25b187d0af616882d305790f7e1488fa886d7147c59c40a5802e0b3416983dd014a0dac37786fc86d70f9c052c3dd059e0b4c05283d5023e3d743048503002e0b343e2889907d61bbc36341059e261ac2058c63d06d502961ee8017059a0b4c37781050fca11ec23a846d08fa117c00b82cd05a621fc05880a51dda36a41bd8da4820b0f7408283de87cf0fa41f343df8f720f7c43046c78d8e220235bc6b71f851c0e035879887cf0f9c3e446fd8d8e1eea243c845090e223a378c18d02f6347a375c5b30c56176a173c025092e2dac1734361886610c41b046a1843608646e8466f803a19ba33dc4e50cdf12445f781588c9b3ccc16e40538c9a014a0b0c4b102c10e3616682d3071a3ab46e8838b1db5184e00b80af059a0b4c1df44078fae1fd400687d2880b1014103433981720aa433d9034857b1f0424387b282030b441698837090e) (q (ReplayFast.packedGroup 6 0xc741858bf3195d032663e8249063a33a45f98cb2815b0b2c03080cd00e2021c2b482bf05c2055c30e84c70c32131424084e30042122c01581810052341c1aa867f180d021e58582bf075e00840158379086e10ec21c8087015a082c5fe8bfb01920aac5f68acd159e1a5420b8cab0db5032621c89991df62fc2056cb0b057e0ebc05689ef060e0f1a056c02b078e33dc0ef873504161b445fd811717d901c606680a100c200ac11f82bf087610e421e8cb501960ee41bb89430106003c17e80c90042122c0c082bf06f20b5c36286cf04160f1c368868f0cc62fb467b80ad0066058462287190d2a03ec07e807104dd033603082bf098e15641da83b30056060421b843b046d032e0ef873b0d9a1cbc15f80a10772082c0e340c984162fa202ac437087209ac02a8417082a278a030c06101960ac406482bf06f210dc21e9077196a14fc66583b71286033211bd04f066501862878060819b12541068be9175a2fdc5a286f100662dea065c2b100c20afc21d8439063a032c11b8cbb0199032e15f899d07620cb46598caf192a0f14065432d886e10ec19683291936325c22083c5159d0cb621b8439087a2ae455b844104910bae5ad83ff16a50ac60308323086e10ec15883fb191e0afc1db894308510ac608980c880c3032421d843d00c20ac41a78c8e85630184175860d0c2a17ac06482bf06f21254196836f02262e2c645899d0762174c63d8c7d0aae0dc42be87530eaa1b7437b8f1f056231cc1ff80bd861e002c05e42b1928e0ac45ea436f887610f41a78c4a865b0afc16a8061019208347f5843b087a250c1a78bec80c30bac1c68061196a0b1c15f83b7046a0d444a1855506de12c4196436f892a0afc1bc836f05ae08345f4436f892a1b1433f820d06161394273836f128e2f4a030c2eb071a0b1c15f8379179e340c63784b10b5a0b5c3628cb5046a155433f84e509ce01821c6c60d0c2a17ac15f843708760f345d2899d0762336467483c507d60e321e6c2bf058e183430a85eb087212441f183b107462ea45bb8b950ba612c42ab8add172a0ffc5c68947079a2de21f1c60d0c2a17ac21b843b07c62ea4675899d071a33741e283eb87d6105456743eb887610e456643e3858e10e42e9838d178a2e5c258899d199a155c56e8249128e2f641e6c4e70e850e3621b843b071a2c7458f89a0871b10dc57183e313250dc621d837107c22b521b8c43715c50bae05082eb128608da175c0a105d50dbe21d843917e232ec64b430b887610e46048cbb19b10bae15f80cd886e10ec1fd83ba8193032406682eb061600c40c38437087a41dc1a98c54861700c430a860d086e10e406483230bd60c2c662853d0ba62cb4593841713f50c2e21b843d20ed0bae0648437087a41dc66542d391a6232c20a88cc857f3e44169830b0ef600c40c382eb057e0cce1a98c5c86173e44169849b09c210dc21d80b721020f1c5cb42eb9fb20b4e306861505d60b4c2f542eb86160bac4cd430b886e10e408d830b082610644fb430b887210dc08d89f3083e27c2169c43708720c2c169833306de046c210850b16410dbe21c89da8667104c20c841b13ee142c4fa42d3861610dc21c82d30836108456b42d386160b4c21b8333068a2772199c437087210f44f3841313c90b4e1998caf06e2332c1cf82d286670e14665430b85d6145c4cd42eb886e10e4175894f13d50bae21b84390846107458442d385a62ea41c2839b172a0dbc5c342d387222e5a15fc43b086e4202103c145040d0aae5fd83c517d9090e1218cea8493326c1ff8ccc848708345fe4237846e1ba45d44237843a082c607423587820bac1db41c792862fa20aec2590491054e31c8fb281ef08746bb40e5879a353a061c59301860f5206dc49b06b901a633a8956802301a407b85250022036c0ae855081b7004407b864107ce071425440118022207c11a826510e21edc06d87db00a6042414d883281b7036c1f38157002a055405787850146064c0e3830a802303940a98157081a014c142801100b20694263884b0f6e21c4431858d07ca0afa072c01104be039210bc21d1ad9081e05d8b9e81ef03dc3c9414d87ca300a07bc0f700a60f9c12181e103b220a4402889f04be0a843e382c311421fb40f5889281ef014c1f3824303c2227c150829b1142003441f40e580b240fa06dc069002211bc0a9847701b613641c640db8a4a014c23f846f1ede120c2c2406980d21e4c06d80e51ff2212a072c85f068e21aa06dc0e50f2501a61f380db03c201a206dc78500d2036c07b87970f1a10d40a687a90c4e0f9c28e82070eb6085c3c5800d0f4d085e0ab8153081a1e6c3c187a707ca163412c8baa840f055c0a986ad20fa1c140f7878b081a1e6c2c687a6829b14d425740f7840e01a206dc0690a6a014c14d824280d308dc437806901b621ac029814b042e039407b82d30536211c2118053050a210c3d88259059d03de0298285106203dc199885110ba03a4314814c842f014c1f387d5053607743ec414da04e087433040db80d208dc3c2879f0f1a03dc3ce841701d2014c142829b06661e3c3d48637029a409c10b866080d321bc11b83e70556055c0a9879303ba036c03488790f02214c28f82d3112e1f0c44d800d009a2094206888681b70f9c155815702a61f7c3bf87d90a3e0b4c3f987ef0f56) (ReplayFast.packedGroup 6 0x2f41918e7083bf041c02f819d033e2cdc84281df04de0c7c732426f84de0b2618f8d8084df0ec41d582bf059209bc18f8e6085930c7c72842bf863e398a137c323063e399c6f181170a821b5478f859a83bf0b24083805f033a067c59b9085092a077c13785571cb237a41948323006612c474084e505e109be6c483ab1ced077e083805f033a067c59b908503be090c15583ab1caa09bc73a41d588820752155cd871afe09be220832903ab075455c42439de60e8c6c241df80be041c0ce819f210a0de459b81df1de635746bf84b1064602f46c641df80be041c0ce819f210a0de459b832307fe077c1258de7057e39f20efc4951cae396c22085410ba63ca421387170e8d041e02f908504860ec41da83ab05ce0c8c1378215166e0b5c75e8ee31dba041c0ef82aa85af05e41758eb91db60b5c76f42eb87fe0bac2a084911e521cfc3a480038dba1a34187800302b10bae75f824b1dcd09be19182e7210a090c1da805f02f22cdc10a8ed7076a3adc1da83b106f20bac00180051daa09bc1ff830f0dc6193c1ad83c51da509be1da826e85d712440ac868306f23b541378ed3078a0ffc00540558caa01544c242e7842a421412183b5166e0bac173831f1d950bae18f8eb485cf421412183ab076a0b9c18f8ec485cf421412183b507620b9c18f8ec885cf421412183b505ce0c7c76142e7a10a090c1da805f033a05e41bc8441078a0c7c6fa81170c961b5c387824507e10afe25880bc84970ca41834243a10a092c1d783a3048608546e44243966e421402f819d04960ebc15f831f06460b9c1758dd51ba635846db854104850bae16282eb042a3762175c541042a36e41948f291dea2c42165cf3f0b350b1624884951bb10afe12582c52109092e02f8179210a0de415f82f3049636f46dd83c5064636fc6dd8dc109220c7c6d983ff00161a0c0ac8003000a0c3c77b835a80171b7437b830f00160d6a125c05f033e067417982bf06460bac16581d520ee004c2a7830b0c82094c125430b95720ca418f8db4860f041c22081df15710bce15f805f166e36bc175c19d033e0bac0eac2c308a2113c090860b0c7e07544b342eb966e0aaa15fcb37185a0afc173c2151b610afe61682bf042a374215fd085185a0d4402f8323063e0afc16585a11baa36e46ec82d788820ca42a08abb06222ae2165d04520822b84009863f0a9d0b161d782151b850afe10a826e856315042cd42ab80b2413c01c83d484eb05ec6f3426f9d9a0eac6e141d791ce24140eb88d884c708746cb42438962090a127c8d9068e2842125c24b1209092648f8abf068e2b8a121c4e5059212342ab8f311e5102f624684e505920ffc2ab872908ca1b8432780bc846f17fc10e820b1c6908d6211841513b500de24e80370a4a3e9a0efc451089e047c83641cd86c6098a0e4c2750139010e021803f019101160e690d4805300a402241c7805219c209bc0290ad504d60148f2c826300a4249412d8052205a092c0290ac5044e01488be81fb00a42e840fb80522192075c0290b75033e0148f8e819b00a43c840cb8052188a064c029026d01c6014855280c315040564029805203aa02ac24d02c100ee01d819d1f9100c679f8f2880570df44ac402980560afc09a8131086e10ec092812d00aa01c401483af019100a60158071057e0de4030803100aa1dec0c08029091600847e88c14805301c401586190262018402a877b02b608ec018848b00520afc1bc843b0ab20ed45ff830d182a30845f182c505ae0b9c2af86c505e6306a038c02b0c3204c403080550ef6056c11d8031030200a415f82130ab20ed41d9830d00e2168c1018be9004a122202ac055042601540308559042a080c7a38c0e80ab01840158c3100aa15647a3820d17c5015615f802b00aa028406583bf12862f8a02ac6150c1a0c8c02a40cb805608141078c3080c332d40158131024a1834797861900c208ec09a8131086e10ec092812d209e202c42d40c9a09e216a038c20317f90186038819d00c101c60388fa2815b063433740878d320954127897a80e3126c04340618c3a183421b843b087a01842a79077209e32ca030c499097210dc21d8439087a1364827850b16be32cc040855b1232105448f402b886e10ec01580ad209e02840308071196a2dfc12140558bd60152043c2bf08d6021a056c061033601c465a82bf1f460cd4043c49d046900ae65a8061057e00ac018808700c20afc170886c805732d4030815b057e10dc21d802b0776413c4a18242810f0f0424d886c80e3056c31086150c1a1a443bd819b1ef1018665a80c9010e02b403880310226018411f82bf086e10ec21c8c5d18fa2d7c1da8b0b172e0c7c196824913162b6c0678acd05162b5a064c087015a01c4018811300c215c430e8135086e10ec2168439033e32d45e28c5d166a31f45858ccd03aa05ec50a8a1d142e27fc1e5840103922c643178a18815b10dc21d904f05aa32d415f8379178a317424b82d7004a1b3c3468b64810f10dc21d904e80e3018403880cd0872021c05680a313b502b658582bf075e00840158181086e10ec056904f019102b64f7899904920354175408780c201c458582bf075e10dc21d80ad010e26648278248815b10e44c5408780c203340388087057e07b458583af004200ac0c080ad18f6032c1968cae8197))) (q (ReplayFast.packedGroup 6 0x614008854f00c603fa0c2c2c302310386070825308a104660d082550a1e153408c81bb08260c1a0b0cf0909dd04660c287a1023205e420a821b02c104661408119020e061400883fd07f6167c0678011203e3c1445488b907b50616140822507a6069c0c282a108110f4e32082250502153c0838f09023212cc5a683fb05360db40d084131ef2093c1e9430786a639346f08e010702391a179cf2105b50a0628783dd0342031a100c94106e2309c4ba40c7818e15320ebc57f0b021202067c1d7019d031e47080c682fb384c1068e4e823305f46998de7005a04620b0ce3f1bbe34c471e83071c8504667248e7d05e639b2067c68111b1031e12a833502c2056c7d184b9040206b417c904f018e046429380cf06ce06cc0ff8f1912da041c1ec4161882618140d68d331cfa379c26e801d005a12440ac84a5096e1a0c01a8e570d1e05841108281035e11fa140c28103ba281a1ecc65707b10b2e24882cb02b10106020834e8aab236450381e91435154e4ac8e3c87a70f4c70b424f849e28620c5c18b04d5154607e848082fb05f432d40cf8bea3d54097803f213e033a2a4c4991f4503160628f828983263c266899087b330141ec43d3841a39ca19cc0431f9105c620e892c82333c544b683d307aa130460240c7823205bc39e8171018e22ea12bc98d009e246212ac2550672287212ac25504ae264221bc43703fd107e30b90368803046c20f84008437086c5508299139d15161058e1c8327064c105821d1bfd0e5683482a284ef0e54197421b852a42ba078c21b01e108b6116827701910a0e2f180fc81e703cc14143c18c2e0f0229cc4671f5910de04a84368a5f0c941a0831a8a3f18ec2c3433984b2254a157d0c70ad2026404a82af03f502160428338861f092c0f3830e8a17062c1a941918c7a064227dc29b215113d62458bea89db0d4c75040cf887205d43048611019d138619d898321a90ce6051833889a7163c05c8c708963062c7a244af87920d020a6c63102990fd67a28352829b096c0a64399851e0fd2199c3990665005e839801687bf0f7c30344a987be14ba13cc56d04f10f2e31683ca839b17140e6443b86923e320b4c13b02d10ef621d83bc892b18b42a243f785520fda249c15703e112261d290948907086410d8d8e879b06ec0dc801903ef03cc0fb4395871e0e52197c3cd065e15221e6cea91d5a0e7c6d343c580220f321cac395078909d613a841a83af075c0ec81e3147911fe5018a1d143e26d41238952876f04ec1db447781ce40d2237c9cd08dd08e611c8fc70b5111be83d8aa088cb25ec05189ce8503395c699802f050111461288990887b003c7c242819cfa0a04699443b90e2437c3db443987ba14e2140c4910ca107de02981f7050110de04c80c8885310a44f043bf9c320efa1b6c1f906da07ea1b4c36915c507de0db81f704fd10b62cf83d6879b17f41e644299396278c00689c688432ba44f08c271515106e1a98e4886bf0d7c06544158c7217c2209c17b031a062c690427984f207ea135c18d1a6506462de80ca82fb06440be8d24846b09ac11a89e3082e2b72208ca1f1432108c4da4409936a254c50f8289143104960928582855f0abc0644401882627ca1f7c3af0b0d0fae31c85ec87c7271c4f0826112810cde19b8918879b13d424043cb8c5e189459643c78936178c09643c5865e37521e0c6110781027e269809e878313d419643b98b922f221dbc0a300f10b3e0a382ce876b2a842bb8a9e86d32a1c1b48a6e8743104478a4393810219720bac3dd21a5033e0678174871b08c406540c39c32030a1b8cae306e22ba21afc35f0b2e12021bbc98d14de091c4ee43719326098453a436f9c4a082c6d54369801a2b821aac993068f25d4006896e866f231448f88b103d62472141c5c30506171c240433387420e7c754432f872e0e641c98eae865b16642ca8480865718b43178ade863b13b4114430f93da17ec4c3430d8c5617c2185c4fb0e710c1e01682f3810242b2175c00f0c8d0b9e0408910806f00dc00d42d985b2099216bce45043a35ea0fbc1f70901098e1318e948557179409240e181c22a7a137c091003103a607485b3066d092e12580a901562292125c8b30146232211dcd871b0a36246bf824b1b01034630781fb018203420efc5d90bd507562fe854e822f17042044039802216a411d8039020f182430b854e8073034401c80588037006c109810681a308ec25a84d8803714fc00d808982f2017a00dc01b043a041a00dc0ed063e006a010c9451f2641a41b490a909b204a4782401b820e42141bc8b37003639cc84483a91ca6397c7378e6d1cd600841ff83c501120d6c380868d06463cec738401b8036041c8428379166e077c7348e511bc6306473290890752398c7308441078a075404481170c960cbc36b864f0e1e0d6c19583ef07e2100c06883f683bf041c59b908506460b5c19482ab04de0ebc1d18e8703be39e2137c32903aa09bc6168e7e85570aac74042d79cb60aae01085410cf509be19481d51cea39f40efcb110a821b74248873f1e51041e59b908500be067c0ce810703be09bc18f82d71b0236246c7908905550b5e1d883b5075639fc72e8e791cd2092c741426f9b060ed473941df820e017c0ce819f210a0de459b81df063e397c6c18de51ca60eac2588e6f1cd6) (q (ReplayFast.packedGroup 6 0x125c0408b32804f12dc00880f5006634bc0138e2d181a127477982e31c6a0eac7178e370882119c1a7840d05ee1364470898d1232156c5708a6f01ae01f420183f688cf38d47168e37088200cc69780f51bba00b40bf801d064e020432f40338066389c179c49d00361b047f2801118b20a22019c0f505e63772013cd79004e34bc29f8466804f00cc6bc80f51bba05fc0168495004e389a24ac03306f24212013c4970152009a019c0f51bba05ec01989591c4d00ce0198fe51c5a34bc18f8e2b064638ec241c4e500c100ce07a8ddd02f625647138033092210e2019ce2d1c5203d46ee817b12b2389c0198d7908a234bc01b819f08cf084c70d445181021942226c32716210bce0bd835281eb42d407a8e39031e0bcc71385750d161b343448d2e85e70bcc21cc3231c750bce07a8e39031e10e41798e291c5a2fcc490840085e710e4716831f1c5603d471c818f0f7a1cfc1798748887303d471c818f0916313c71344218a9a246a179c6dd0d1a001e2618707064e001a07ac439031a03d4714802f084238ec19182f28843063424886510603020471640f5808e108425c830101ea066c78c81bb025903d639e80f5097a06ec2fa4421884210e60768d2e8843108471d83230222389a210ce21092203b47168d2f1c6e150400e818d0bae3d0220ac1111a5d0a0e247828288030c7c715436d813a2e041b641738ec61cf40b943eb97420fb47cf43e38f420faa1edcfa300be018a1e6c37707f10ba6235846705d10aae31c849b0bc214142a382ab0aa1049624d80cb0c5604921e5c9591c9508be065822f026d0f1e4b18a4511610efe15482a514c90e3680f853107190dc61b8829308290e264da89e1099a277a123c24714250c2e242853b06161efa07bc0f71c76082c6ec4385892e3d621bfc46710110dde13183da813315a404c4371a1ca273a1b3c36714310d0e1a18a1886d333bc6ab436795c2133456f435f9aae087468c4343942e105c4da43418a6e173a19ec58f11e90c361b3842c8187195c06142cf82c6407a0fbc1f70371065e69c81971d2d065668581951b3d04ae095830c84ef096416740f387ba09da00ac01501e50bc621f83ca83230ab40c8429d853a152a137c15704dd008624d802082ab05541e640d18ad20342163c2c705e10cc62f383c681d3107407440bd870a02f2186c11d00e1026e1f2809a83fb0cc4200830c813307f40fd80991f010c1e0b1876285af084424182d684c7182413142118426084410a8da285a31a8416842d986760cf4305816e85a30b446cd427d8d260cf42968300837b0c8c01f416582ca184a01fc03f00be06f428b84f71ff209f20dec03f037e06f44b342d1843a3a62144c6790681091e56384cd159106f602f80590332305a096c0af2131042e0cd8f9a815f3d5405740df897601cc03b82fc815f042c2618467183d00fe01f82d107ba145c057849909ee08fc1238285037a1dac26f84d9120605e40e8853912ce0ab4321829b04be04b409b84290b62172c1bf830707e60e2416c80df027a0a245728a7315a62a2c526862708a10c1e05b835302650b46057803f048e06f422a82d0848f02bc7b48967007e1264481886d037e07420e0cd49041a34aa0b7c12108a502be01f8517068607040df84df02f2097c123830706f202bc0b7835e868706fc168c1e50336240c0e88966815f02bc168430789be161c456817905f20ff4183433fa1521382196c517093214e426c42d99162231405188b11236247c48e88c5122a04ec3138f7c807f0b647fc803e8513199c1a380a3202d037e09e899314ea2a3455f80a314da0aa406f403f838200fa100ca1f0cda28620bac37108520da410081eb0841037e03589d4807f0c840df85070a2a145c16c84f7047e09f41df80df20ee1064144833f0ce61cf40ba803e81bf0efc029823f04ce0cb42d483370a3a037c3398513087109f611f825f048e0cdc1b8834306ee2b844c8827d13c10dde1bb8fe107c50a2622688c5123e0a2445843bf89822462123c23f04be0cdc12382f9209e2c3c1a5836913ba263457083bf15c5091e2268a6f13ba2634570824715c511361a58ae715ca3f844ef40df82960f2c204844d0e3e1254334804f01be079c85544c19432079c56f4495931e254c260849513210d0e1b882f9209e0d0c1b489dd131a2b841dfc0e3027a028c03c8ad68687052c1f18721053210844ad80e315b50b461688343077d147650f8a1d14321c844da451382161cf2228c51d2049111e22390dc85b30b640d286730aa90b6616c896683cb1554228891b03ca2412254ca95158e07a4489447f83d229c2057c0af1e8e023c13d445183ce078c54e410b9eaa130c254810b039d0d0e7b8903a82df05bc29989e282df0a641468a8c807f1cf40b7869d007e0d0a20cc8d914360d2c50c43cb879618a43198b2e882b0a1c4e543d380a6144c2ec85ee86bf2564744423d8b5208f2186c9f7083227c2183c3531d590bce1a98e2684c7184430b861b06bd03c6078826285070bcc27e42818c5e2cc40d3c62f0b4906161418f78805300a400c40c78c72031a031c50f00c6153208cc2c301c1018e2878062818f004418640638342046420980c700c60fe43b1863f0a9e12cc0638f7907ba06c423f416182c2153a07fc62b1e85018e0d081190c7e23841f983dd0826) (ReplayFast.packedGroup 6 0x2e647fd847a81db06fc36286d10dee09e414488fb11ca03b20dfc431086606fc15542dd88b60b720dfc6f90da609e414481bf11f603b607680b591f60a240328301094e19145ba83b301690c0613c8b3b05fb3c2c03241bf8df21b4c144827900ca06fc17e8b67167a126c4368213168d0bf60df86f90da60a2403282f588fa191425340ed96ba2f0c0768ce28013002422d864d05dd0bc61c588e485d7425422542e5870e2392170c0650567421c28c42ad851209e45da80ed16950aae1ac835b08b6001416e408b8abe022c1b041bf837e24fa011c01f00462cea032c44500ca118424382ab055a146437a87150d962d3a156c487055601942308445063e128422f42ab80ca118422285d3091a0e6c1c8839f0a32101c2b08ef3094e0c7c22f853d09f10a2621a843305e906fe79988fa80cb11140df8321064611b422f8519090e01941cd86dd0d8a2d3a13ec32108bd09e621a843311ad09c60178450842f04f4074420d80260b920efc03d051106c62c3816f915a01520b5c28d08ed0276248850102b101b6036863b2116113a036c09d06f201b417140a582de12ba04ec517014a02740a7880b0c7617ac2f9827904ca04c609880550416009a098c20d042d029605b83b10e21027604e863b00da00440ef84b9029e17ac2dc8f9708a6047c090827107be033a04ec63b0bd61e940a785bf00da00440ef81b11f2e12a40528f47013a04c41dd800f07e605ac26282fd08a6048418f827c82d705b406740a5802208e411e816b04d101b617080b70a22128c0a7849d0a1206c417080cf00da0bac02c406d99220aac052806d01520152155cc910b1215e405240d7855a035a135c2ad055504961568124845f0ab4117422d855a08b212dc2ad07190616156818480530ab40144211855a0ce20fec2ad086d076e156833080870ab402141c7855a071a09bc2ad026d04d6156813482630ab40984113855a044a07ec2ad01f903ae15680ea80e30ab403840cd855a0332065c2ad0195032615680c8832b3c1c1b186d8824f0cd4093411b83fa1d9408d8b0d08462c220c3c41911b2079450e8a1b143e0d9c178842f07121044373871b0e3a1ccc0c38a05054e16d414885dd0bb616741a04187a00619f20c1c39d069d060612a89b5143a236450d8a1512a62f7c09e86b482cb096c86e410b851a177a00bc165002d01be135841a80c305e408581e703b5015e0bc805f0ce500fe01f8da100ae367c6cb818100de365427280ed00c2342a037c06f063e36420c0cd5f00de36446cb803f1b4212440bd85410302342c00e81590d0e3c7c18f8f291b29060602b8d9f00de36446cb803f1b421504248801b05660c9c18f8d7b1b3a365479482110e7e30b436e8b111b31015e6cb80571a161c242638057032a00fc6d08d0b0a761a14324898908ba19ba02bc057007e36840378d911b3a0c7c6ca84e51b2e060402a85d30616060a0c0cd9700de36448458d9b063e365401f8da10602060a02bc1790302015c6af41839fca364a037c18300de367a0c1c183022203b468541839abe00fc6d0848f0306367c0c3853d0af613c434241838222342c29f8d5f1af6060c1a9434f8736015201fc3230a1e00fc6bd850b1b210d3629280410d910d1620e85b30d761ccc7bf427b8a3e114a07ac1b304f604a407a42b3833e00da156c2b3055a033a062c4b901890cee6c88d9d1b320e0c4ac41a9930e013c0d44333865e0ccc079839d1dc50c06242834c858b0d145d040c78a1e031a14cc2b5019d09de31d8f3c83bb18fc78441d9825214ba042c2990109034624d80d0830b179c0c2418f87a617ca020c4b70081033e0c78967019e004c0a98aa1031e3dd40ec8a9b078e07ac4e741d9819e0c444b3418f819e259c0c780cf12ce004c7ba81d903ba247c14a82c504ee0f1a162c423118907760a9896683b3259c0ee81d902a6293a0ecc1dd04a607641f683c683b33f844de418f862225f208ac3d707aa12fc17f410b9236292c0ec8a1a80ab01540c6818f069d01561d58dc30216363c08a849d0702137c26c8f8b02f212dc25c8d63063e36c46e18db9067626b419486db00aa2af2085c1150602347424e83810216137c6b18179005a114419182c4822b0f8468e8fe507c234746eb83231bb2370c18f805f02f236e408a8db0869b14ec19487bd069a1d021f0c3e10102370a1f0cdd70646376429e891b07030e0468e818d0a1e0b1400e81590d0e3c7c6ec853507c23ca46dc43e187c20c7c6d643e18702044468e43ab86a636b21c0c301070236b4191854c87030d4c180818f1bad0d3625586d30c921bb417684cf07c20d321a7cd1d1bae0c0602f83011b5a067c2858d8e8603370c01b819d033e358c1918dd9070235ac16bc1bb05ad0bde300828083a7167c1bb40d79eb6074c06b817682e3108c0b8412b825204aa05acc59016906a605189b681eb1dcc3ac40d789aa06a203ed0b100bd014625b83188067137c7d18062804f00cc0128e27087200cc0138e39091603d46ee84ad030238b429d84d10e723c7c0128e27004e38e471687bd080100ce07a8ddd004e38e425681811c5a13d43ba40278066009c714403381ea37740198d2f005a05fc00e8e2d00fa389c06b80510cb21b444d6840081af00cc1808d2e80fb00cc20a402781ea37740198d2f005a05fc71680271c4e)))) (q (q (ReplayFast.packedGroup 6 0xd4706868f1e3e071481c804709f63142045c5350116350c7528df1016a1a2c37f908d1e8e388a045c2cb003a3d1c0e040838116143c005807f070a00f40bc853501061a1c78f81bb008f13fc0238eaf0baa3a2a045c50f001601fc1c2803d02f214d404587490d1a020a045cf2509fe38342e98e0a80ff01fc2c383b3001614d40bc84d7007a022c0dd849101061a1c78f8f2509fe35a42e6835d041637f2045c00b007a135c26a8179002214d406384890b0e0ecc24880830d0e3c7c27f84fd09c612042b4808b011a388c1048e8a811b175c2a2408b8676175c6d4408382b230ec00e8d0c80ff18e4106407781b6020c06340478ba6175c746400b863e4224287800b1de600f40238dd3043a3ba2023c0470a6a02b42728ecb043a36da023cd17043a3552018c4d70022049431c90948017002c10e808a801701dc2878011011615c407f8031008e3bcc26b84d50a6a131c8428379063e045c040807f041a36ec6e08db30c8218fc2e9859b07fe2aac592873f1652094c145800a8117421418f83af0062011c287808b01023b5a045c3af0062011c29a8081015a139476140319de600f426b850f02f2004429a908901fe0b8c18f83a30116023402a8d4d092200c461d408d811a0874689408d8ba614d4106859b0c7e1cfc36e821d1a22343c22682488117346c10e8d58808f143c0089085075e03fc03b84d709aa011a03bc3a32109011e008831f041a045c31f804385a605c44978417126900f62878107002a06740cf84d7002200e418883fd07f600f41d383650bfa1cdc4058e190261006600484d710da067400c811907f6038411287131e8e06ec090901b1e32035a00cc0091de6135c436850f09aa05e400c822500860de41d985530be6086a021c3fd07f23fec78c87791fea05da00cc1bb00123a147a38ef309ae21b4287817900220c441fe83fb06f20ecc78c859f079603fc0968377039a08d2004d01b0086401426b886d033a143c26a817911c2413c004831f005d0026008801902f214d40048177008e035c0908713101639f469986770cdd011e0e581bb008e0332004c0110032023c0468163001218241e08f09037604d4023c22502a1010e26b8043023e048402380110032024c08a842d01161bca023c50f0022011c08385ae8087135c43684d502560044021859f04de00640648f190126044c03b8114805f0d4c6a08eab1d3a1244017845109d90086320820c802b030428780150386135405983a50c8a422c008849b0f420c942798021203e14940aa81f703bd00560dd80c10a1e135405983a52116126c00981530e6e005201ec73100b100561ae8011002a00642c285a705460e5401e81d91ee5005600a82a28183422c29f849b07b502ce059837f1ef102ce2c3850f07fa077459b810709aa004424d81c701d6159c13d811f0799020e2f480828117098c18a811481070a7c2b481ff054206ec0fd80c1001e31040ab808b09460c7c03683c100560f2404181510269022e0dd82a1064a179c34d81610d36022c06584ef1eaa02ca065c56903f600ac11981d10165022e2b481fb0d36179c2f180cf2012096c277822e810707141f3852a8003000483e407b800201ea032c0010ca50176000872a8057179c2f180ca804731640ff400984de08e2002c0f3065e0ccc0c18dca8007139424880ad09fa34fc39f874907fe000a000c0650002001400490890a3100162438001004612dc0328f7902f2126c26c820d12b218e41bc838305d500060008425011600ac0028065080e129c02e85610106112c1d283d106e6082c23d405d800a0bf4203402b800a0194218842f011600ac02e8b5d1e162d8459d839d169e1b1436586f70e2a0bc42138b590b9a0e942c3405d800a019402e8023080e112c1d283d107f101760008425000a019401e840700ba3c2c0cc856108fa0bc484e857a805711d4015800516ba0194109820316762d0c1d98ffa81170194004908b0a31020e1c588f70d85002620380058046020c015808b16ce12dc032849b000a00241cb81bf09b9022e0028009072e03540c44083800a00241cb8c9e80573f9401140098a320014243843506460c7c004846108be2c4477b82e4800b158400282e0804700042124005800a158403283ad1f61001600080ed17123f940768b9300022e240328005173a126c25b84dd02f200aa002c0ed1676008c5c9837d02fe001406c8b82800b019421884330d861b1434786f706b6022c0418b7d218e0884115800481db03b45a786c50dee10c42198357089506fe0bc8958831310cc2178ef9169d05fe219842f06fa0fc421884330e161c3c37b86cb05ba0d62076c37d071e333a05ac01d02fe056200fc3a521250006000851901da136c00f80b481db062436886c501d90626032828911f60bd2076c0010e5e146205ac2790daa1b4437086c5086a10c416d8459091e0c2413e846080030004004c06509460b8c1d4844a80030024203800121160192000c0010a310026004837b090d002600486fb0dc21be43698001086a02d41918461090e0c7c588845e816b23ec1568c648013000403288e505661582002c18916e9000621a8431086602d41be800106b60d640028008800310d421986f90c9e1b4c36582ed05de115c00040b581da0e0c66f80ed07060e2c1bc81bf01161be436980b4837f) (q (ReplayFast.packedGroup 6 0xf426f8539096612d407d8ff3037100560158015093600cc093818500cf01fc0e1402b802a126c1d784df006600a601580048037006c03382a1033609a200dc029093a11ac035801b02f2026c0b181fb06a605f204dc0670542033a00dc4df005212642358ff3020e006c7e4406b80ce0a840704067893217ca014c499053e17ca000c0e7054e09740278625027a163405d83e5172223041e7809b0052199426484cb0ae6019c03586ad00020b1c274827280ef039c128813f052602e40f78227056e17dc2fc810500ed030662c8c90817b40040ba408382ce407a03fc50f037901f614f87588093000c19640198a3618cc37240058a1e000c0028f6904d100160e180c1007a06e43d0807d000a000c19a8fb70182012439e805f01e209a43208f09049e006410c80828093001400183351f6e012443682e908090126060800300921a5c134807f0a9d01260e180c1007a06e400180bd0c820b0402f8267023e04840248492800b000c19a850d002200141f140c1817a149c00186410aca152429440bd800609a201cc5e3007102d60e7841f03a102ce0a384491ea205aa009c131042a004a015c02d0a7212d4259802a815b076c0374077851a01da054c24d09a5024e0a28164804f014c0f8401380aa009c102813080133da41618a1d012600241508013143e061c2bb83f30301024e11f82a108aa024a004c05f09be0024150801301660de405680a91e8e0d7a054c3ef12b23512004c0a912a6287405a88d90286002205ac419047e28641f585770542287a004ca1b143a18b411f82a10026287c5ef83f30aee27a400440b384ce137c02b822b00be02b6696836904163c2c68c40a987ba08fc15080a91282264c7ca8fe11ff22632054c2a1009e3fe419b401380be0a8405680a90166092c00981a8816702dc0d840ad816e161c1238389015605ba054c0b70b0e137c6ab8d19061e204a053cae7123e078452740938c0a1022047c29b054210a201dd04f07f600ea046c5270a4a371a045cc91019d022629c802c8107040410e803e80ff182c30f407d82563d1c13f407781ce40ba037c40b1f6d005600a84de80cb00fc10980d2808f247457281e9153d00ee023803b06463922023c0471c9200ee01d83f4808f39f40238d331cda00ec73d84b1063e398c2728fd51fca395a01dc0471a6600ec1798e488077011c69981ad00ca00ec0ce802f1f35019616a8274808f011c736831f0646398c2418e7c808f012c0374043881607ea020c49d006900f62388469006900e607e8034806f08b40fe403193060cfa017c02f0006017c7208641010e01bc0178e41000619040438e6d00be3d344c18e57057e34cc04080030652062c46d402f9c82000c0178f4d0c7e182400880a6805f000c02f806300623904304863f097200bc4b680df03660e82018c0031c82182431f805f00c612e4057802f87b2413a003cd83005e35f4164802f1afa001c24e82e3005e35f40188007093a090c01b8039065204346bf4039805e35f40188d85075201546c483231b1a00e43768741056100e60178d7d1b12001c01882431b0e110419188ab1b1900c66c4802f1afa001c018805521120ffc1a8849d006e04346c48d8708820c1411d82d909d62b5a01bcd891b0e1104003802f1afa000c47080371a12095c50c4031805e35f4003849d06463634018803589b2000c26e4031805e35f42528030800f00bc0038d7c805f00bc03e8d08805f0b540174031863e362405e8d80800f00c468480891b160c8c18f8d8d090a360c2a18d8109ca1ef47ea873f0e921d046bf86dd0d1a192451480071ab900c66c58d830a8602041918420805f04446be402d8632000c7bc402980ca110a00dc0c5001e07fa00cc18d02f63412009c0a901562502005c50f00061532004ca15009e2452002cfb7093618e413581d480070084002901d000a000c004850f0022068408382651e8e08f2002c005005a0834320850f020e1e8418884d709aa000c008800b209e0c3400c836506c612041de831f078a05440db80f90051002e002802d041a18e4188801309ae1354001850f02f2041c29a831f005e006c01882fb006a12440058f2909ca1d24337868d1876345201aced11d8e3aec6a9832905cd00c600d831f020e1e840088535003206541d4836509020f142718031008600d476880811aa500d63378c2903920b42018cee10cde3542017c0110d260d341868678805b083431c800509ae000c835400589ae0b8c016820d0c72143c18882f9000605e400283250626046c4ac8ea8800b135c171802d041a18e42878311064a0c4c08d84d705c6143c083831105f2004c0018dcb1d5200141c580311db100b626a802d05f60834320831105f2135c001850f02f20b8c017853f033a00e44058274805b143c083831105f2004c26b84d5000600447af803105c600b424085af06ea0c5c192402d8ade08da00cc0110859002e760834d0082006c75982711a95000e0bc83530006143c0058019005a01dc1b7402d8016143c00180191b56087475840198a1e002c001803d1a8e0074188817907fa0fec7858379074e0f0c1c28ea702b21a0c37b908d1e8e3892001c00b007a143c0bc8535062201fc1c280830032018c1fe83fb06f20e9c1e1808b1d5e35246f98003003a19bc01680b51d3e117427386830d0e) (ReplayFast.packedGroup 6 0xe6181829f0b7e047409480f51fbe0abc2f74031856a011c0198253006100ce15a81e50532058c0149009060e06840d98915009623fc143814d004d004605082b5101600cc01c81e90b6223cc46282b5008e163c0f490bd05320a9482186b900ba004428d88ff2002244201cd0bd056a011c0508299101600cc0f488f3007207b4048902d07d206cc0e7801d02b6410c83c8520807323cc46282b5008e0a6409f801111fe006403e891700f2247a019c2b501420a6448d8a71007200cc015802d0022007201cc91b001e277a019c285050e03d4544401181ce090485e8ff6801f07b40f48c0b14e242f415a80470532004470c8293208600ac35e802d03f607e435280e7213611cc23c846b001e02540198ad105fe0dda015c2b5003a42f415a8047053206cc05781e503d2052412990430d7a1aec352873300564024538803915ce16442df829f0c1601f404c85ee8073163c129857703ea0a5c1ee8ad9003207b406180bf15a100ae85e82b5008e094c82186bd0d3e07a414c807f08562b9c2bb821715b200640f6802b043d00a603f823f123600fc06781e5120a058c31a8029008e009c47f842b123e24e400e84470aee00e40518f86807f005c46c84df00ae01840b6900311fe00fc14688c4807f005c46c8061200623fc48d891d0c5a137c458823f008600fc0a7891f118a15dc2da813b014605a44f489131866245201fc91d1162005c46c805f12320fb4462833701460a8431e803f031e3c2c0cb4029923608fc15a82990c6a0a1c0f28163059e2444023802701261afc35c87230d5a0b1448c80390052010e07388c4807305140f6840d122a0f942c68207041e2d22014c07f04da03bc83181ab122e247c0e8802921a209da01ac01700fe002c067842b047e00c6018801c8067407c7aa815b03561d2c2904031804e008e011802d007a02e423f8a64805b29fc0f48a88804723cc482807711fd004e0098199033e00b2009c0170016033c01881a30816145c21583710026076c06880648027145c2158023002500c600b800b003a033c0b1880b0056001a016c029034a407400b80cf0016145c2158371037600fc00e802b8146009a014c017019e073c0398021802e016404540178042005c3a88029005600e414d8f68805700b40158017006a010c09d803115162a2453188ff106a2a040a7862d0b1e00cc28d82a901723cac0268a8318662a12018c04302760b0c11f814f006200f453680b914e629c453a862d073230cc5354043811e3da201ac02d005600a401a402d80521c9412f82c3005900e6801802c805700a43af8725200600aa014c017087e41dc0148725200600e44c7899112de25d41a381ef132606bc150894100fe0a342ae80431c3d00e601490030e4a005c21f90770072012453983ed04b22e8438f871d0cd23d3c08589c68093005c21f907700521c94801803901720914130891d13c200f6051828d00f500e6545826114c5005e00b802920020b3c0158ff9006b24645378a8715c204244ee403394ea0424546402b931a26440a78354802f00a47aa81ab203e056c80082cf002e25bc4ba81ef132241c435189410d5e0a3416f40178052407c0ad9001059e00ac00b88f3063a247200bc029059e400480f815b005610fc7aa81b5010614c4008834b006601fc0cd80bd01620a8431e811d023e04dc00b8035016e075c2f94035880a027c0eb82f91b9900ce0d781748057246c5388a89017209140f782230d5219ac5728393045100a63af8033014e06bc0a7802b00fe097c016803915ca246c5388035021215c414e8028807300e447982cd123900e60f0834b149a098451840338ebe1734019802d1ed20b0c0158285053608fc12f80a3005200c403d80b9146207845384035923629c41308081015100ce3af843f0b9a00ac0f58bb1066d00c6479891d11fe003448f402d95be037448c402b918a277c0f089bc80532a2447f81e11471009e4bd898f03d222c200fc2a308de00fa00ec9df118a07a44e7401983660ee2001c49b006a14e400c84b70006014c23984af00ea04bc090886d00fe3d9c132905d0386009c01840198052006424d803506fe0de429c85cd096e12d403f823f002a131c26f907702f20ef476880e5003a256404e8ea109ca0c7c76040198006126c01a853906fe21b403f80150c7611547f8850304ca047c82e806d03e5000e056849b000609a415d80390111005600a8049000642241928019007a00ac18d801f03b6016a015c0150006004400c840b00a2126c052863b00dd007e00a800300dd006626383dd002a000c0248051211200b424d8f8b096a0ff400c801f00562b7c55c891903c2020c524402b8ae200ac48888c50066069c3b0872302460af448b40338b1e16344798463122900ae2b8802b1576277c019858f0b1a29c42318ad08067069c3b0872302460af456c402b829615c440c81e106961c7c140875d0b1e16342d5823f0056020c8058a688057291c2318a30803f2af4572891d01062ab200cc01f002a000c028803d211201241ee849b0ae2131c1938325060a0c6c788802b15ca247400c8ae080570c9c83b832b006600ac0a582f70dc900ce195801115be246401985b7087500ce0e9858a805700cc140802b0282233a019c01103a60cf2015c62f0b4a0a043b0810f0d6d00568448015005a))) (q (ReplayFast.packedGroup 5 0x4cc07b84e7004a0a0a004c001000e190472040078002002c13480011f96033c000802f0016001c3be801500be018c77982d6800f0004067852700160034004849f000e00ba006c0010016021c02f80cf001a131c017801507ba003c0088a07153e25ec02785771a6d00460f18a1d02ba254a007c905123a0574458400d9f960002004c0010016287c55081e3123d001e293849f1f46005400d4001800e00240078a65008e163c000862d077e24140678027028602e479584a900262a84008800d069229fc8008a928027002400780271016033c01c802300390046316884d120a2a841da800d14fe4004549851b009a2a5c0718a99010a273a007c009019e07940b18007120a00740078a7f004e00441b8846501c201ec05d8a97081a3d1c00f80131921004620584c700120074003800f120a04f400080470c5a07940678163004e00441838a970342012c070876c802300240038a7f03ca033c1678163120a08fc01e80bb152e10341b6843d03fd003e00480cf03ca058c00381b3039e074405a900900e601fc215826f076a119401090d100a900260008017001e236450e8009083218b40f089ff2006286450289b501ce0a34100809717be16f41a1836a801f005c0078267001e00040f38028801f00040f38061200623fc16181af1232247c462800f0356103c081400f918a06bc48f82c31232400c47f8f5520ee309a000c007153a005c50d806120062a24007801115ce2b943128a1b1236277c006813d14e20e64563898f000207ac1db8ad115be04e456c4011835e0a84033400f800e2a7400b8a1b00c2400c54484df00ae2b940d58045001e0044573814f13be0cac56f898f15fa099c059823103221cb2008c007153a005c50d806120062a241478007153a005c50d806120062a240d5801900221aca00cc27313bd00460038a9d002e286c0309003151219d44ef80e712ae3fe456f400f858606bc56f8ae713be0a44073827300d21aca003c2b503ca0a64003800f02c600440d9802b039e074414281291fb5004615a8007005a011c12990bd003a009c07390cc801f001c0f48149056a011c12981e502f20a640e28a71002200b414381ef001a437457386bd0d7200d435286ad003a41c484d82df001e057c0d580af1c29004600381e9053200ac01c90a2800f0ad40238253217a0a6401980310072247c14a80070032007448b83452085001e15a8047053200cc0188039123e15dc14a81b3217a3864003807f0386007409f80e9072a245a003c2b5008e00cc70c829903ca094c0188039123e23cc2c78011000e00fc00e813f015607d425483dd077500fe03780c1218d) (q (ReplayFast.packedGroup 2 0x142098255007605cc7c1400584023bac127400380023f2c000800500060024003800100160a6c45a81b8800701fc000800b000e14d40e182b9001e01c42a687370006148c1338335008200dc006400f80023f2c0978129000e0004005807f03860ae414d800904221cdc083808d066a420c133400d8326) (ReplayFast.packedGroup 0 0x24000800b000e017c3208003044a0b0c0d7829b1f96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22878 : (runProg 6 (evenMask 217) (s22878,get4 s22878 0) p22878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h24 h26 h36 h70 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u66 := (R u102 (R u86 (R u70 Z292 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s22878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4234,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1287,Z5219,Z1287,Z1287⟩,⟨Z2301,(R Z6436 u110 110),Z2301,Z2301⟩,⟨(R u63 Z3241 63),Z7424,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4660,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1497,(R (R Z5664 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R Z6588 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7683 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R Z693 u6 6),(R Z4842 u72 72),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1815 u100 100),(R Z5833 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6711,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3706⟩,⟨⟨(R u18 Z974 18),(R Z5009 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2140,Z6122,Z2140,Z2140⟩,⟨Z3008,Z7110,Z3008,Z3008⟩,Z3959⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4444,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1341,Z5295,Z1341,Z1341⟩,⟨Z2361,Z6472,Z2361,Z2361⟩,⟨(R u127 Z3262 127),Z7587,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z459,Z4726,Z459,Z459⟩,⟨(R u86 Z1541 86),(R (R Z5716 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2573 113),Z6619,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,(R Z7749 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R Z4880 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5863,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z2834 127),Z6767,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5046 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2156,Z6162,Z2156,Z2156⟩,⟨Z3087,Z7126,Z3087,Z3087⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4504,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1395 26),(R Z5462 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2465,(R Z6520 u110 110),Z2465,Z2465⟩,⟨(R u127 Z3299 127),Z7638,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4756 u72 72) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1656 u88 88),(R (R Z5768 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),(R Z6646 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,(R Z7798 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2028 u104 104),Z5978,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u24 Z2875 24),Z6843,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3811⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),(R Z5099 u78 78),(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨(R Z2188 u110 110),Z6272,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3162 127),(R Z7156 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4564 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5508 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2516 49),(R Z6556 u110 110),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3415,Z7661,Z3415,Z3415⟩⟩,⟨⟨Z590,(R (R Z4782 u72 72) u124 124),Z590,Z590⟩,⟨(R u102 Z1755 102),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6676 u110 110),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3665,(R Z7844 u110 110),Z3665,Z3665⟩⟩,⟨⟨(R Z941 u17 17),(R Z4955 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2109,(R Z6015 u110 110),Z2109,Z2109⟩,⟨Z2935,(R Z7064 u110 110),Z2935,Z2935⟩,Z3863⟩,⟨⟨(R u24 Z1192 24),(R (R (R (R Z5155 u36 36) u78 78) u100 100) u124 124),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨Z3208,Z7333,Z3208,Z3208⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4326,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z1294 26),Z5261,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2342 u110 110),Z6444,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3249 127),Z7443,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4690,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1503,(R (R Z5669 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6595,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7690 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z697 u6 6),(R Z4853 u72 72),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1892 u38 38),Z5843,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z6736,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3724⟩,⟨⟨Z980,(R (R (R Z5015 u36 36) u76 76) u100 100),Z980,Z980⟩,⟨Z2144,Z6135,Z2144,Z2144⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7114 u110 110),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4458,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1366,Z5304,Z1366,Z1366⟩,⟨(R Z2370 u38 38),Z6484,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3267 63),Z7604,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4736 u72 72) u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5735,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6628,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,(R Z7759 u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z748 79),(R Z4890 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1978,(R Z5868 u124 124),Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6788,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z5051 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2170,Z6168,Z2170,Z2170⟩,⟨Z3094,(R Z7133 u110 110),Z3094,Z3094⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z139,Z4512,Z139,Z139⟩,⟨Z1400,(R (R Z5469 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2477,Z6535,Z2477,Z2477⟩,⟨Z3320,Z7647,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4761 u72 72) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,(R Z6651 u104 104),Z2656,Z2656⟩,⟨Z3635,Z7811,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4917 u76 76) u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2040,Z5990,Z2040,Z2040⟩,⟨(R Z2906 u104 104),Z6847,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3817⟩,⟨⟨(R u24 Z1136 24),(R Z5124 u78 78),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u127 Z3166 127),Z7162,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z4572 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5609 u36 36) u100 100),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z7666,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z622 15),(R Z4807 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2713 49),Z6684,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3688,(R Z7851 u110 110),Z3688,Z3688⟩⟩,⟨⟨Z951,(R (R Z4964 u76 76) u124 124),Z951,Z951⟩,⟨Z2115,Z6020,Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z7072,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩,⟨⟨(R u24 Z1202 24),(R Z5173 u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2255,Z6412,Z2255,Z2255⟩,⟨Z3221,(R Z7339 u110 110),Z3221,Z3221⟩,(R Z4175 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4344,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5269 u36 36) u100 100),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2347,Z6450,Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7567,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z5706,Z1510,Z1510⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6602 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3505,(R Z7715 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4860 u36 36) u72 72) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,Z5849,Z1897,Z1897⟩,⟨(R u102 Z2796 102),(R Z6741 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3742⟩,⟨⟨(R u18 Z984 18),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2148,(R Z6144 u104 104),Z2148,Z2148⟩,⟨(R u63 Z3037 63),Z7118,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4470,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1376,(R (R Z5433 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6492,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7624,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100),(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5751,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6635 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,Z7768,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z753 79),(R Z4898 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1989,Z5890,Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6818,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z5055 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2177,Z6248,Z2177,Z2177⟩,⟨Z3124,Z7144,Z3124,Z3124⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4534,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1406 26),Z5490,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6542 u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3326,Z7652,Z3326,Z3326⟩⟩,⟨⟨Z578,(R (R (R Z4766 u72 72) u78 78) u124 124),Z578,Z578⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5776 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6660 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3642,(R Z7825 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),(R Z4926 u76 76),(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6874 u110 110),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3841⟩,⟨⟨(R Z1177 u88 88),(R Z5141 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨Z3191,Z7166,Z3191,Z3191⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,(R (R Z5614 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6570,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7671 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z643,(R Z4827 u72 72),Z643,Z643⟩,⟨(R Z1788 u36 36),Z5823,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6695 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3692⟩,⟨⟨Z965,(R Z4988 u76 76),Z965,Z965⟩,⟨Z2131,Z6026,Z2131,Z2131⟩,⟨Z2965,Z7097,Z2965,Z2965⟩,Z3878⟩,⟨⟨Z1273,(R Z5183 u78 78),Z1273,Z1273⟩,⟨(R Z2264 u36 36),Z6420,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3227 u110 110),(R Z7358 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩,(R (R Z4184 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4362 u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5273 u36 36) u100 100),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2354,Z6461,Z2354,Z2354⟩,⟨(R u127 Z3258 127),Z7573,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4716 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1519 26),(R (R Z5712 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2568 113),Z6611,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3551,Z7726,Z3551,Z3551⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4864 u36 36) u72 72) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R Z5855 u124 124),Z1911,Z1911⟩,⟨Z2806,Z6745,Z2806,Z2806⟩,Z3756⟩,⟨⟨Z1004,(R Z5032 u76 76),Z1004,Z1004⟩,⟨Z2152,(R Z6155 u110 110),Z2152,Z2152⟩,⟨(R u127 Z3062 127),Z7122,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4484,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1390,(R (R Z5444 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6503,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7631,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1644,(R (R Z5764 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u113 Z2624 113),(R (R Z6640 u104 104) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,Z7786,Z3614,Z3614⟩⟩,⟨⟨Z758,(R Z4902 u72 72),Z758,Z758⟩,⟨Z2022,Z5958,Z2022,Z2022⟩,⟨Z2862,Z6834,Z2862,Z2862⟩,Z3795⟩,⟨⟨(R Z1075 u69 69),(R Z5089 u78 78),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2184 u110 110),Z6260,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3151 127),Z7151,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R Z4546 u124 124),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1410 26),(R Z5504 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2510 49),Z6548,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z7656 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z585,(R (R (R Z4774 u36 36) u72 72) u100 100),Z585,Z585⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5780 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6668,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3649,(R Z7833 u110 110),Z3649,Z3649⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4932 u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2104,Z6007,Z2104,Z2104⟩,⟨(R u49 Z2921 49),Z6883,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R u24 Z1188 24),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2240,Z6332,Z2240,Z2240⟩,⟨Z3199,Z7172,Z3199,Z3199⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4634,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1480,Z5647,Z1480,Z1480⟩,⟨(R u113 Z2534 113),(R Z6576 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7677,Z3460,Z3460⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4835 u72 72),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1809,Z5827,Z1809,Z1809⟩,⟨(R Z2774 u38 38),Z6703,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3699⟩,⟨⟨Z970,(R (R Z5000 u76 76) u124 124),Z970,Z970⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨(R u26 Z2981 26),Z7106,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3883⟩,⟨⟨(R Z1282 u90 90),(R (R Z5190 u78 78) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6426,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3233 63),Z7390,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4240,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5237 u36 36) u100 100),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2302,Z6438,Z2302,Z2302⟩,⟨(R u63 Z3242 63),Z7426,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z406,(R Z4668 u124 124),Z406,Z406⟩,⟨Z1499,(R (R Z5665 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2541,Z6590,Z2541,Z2541⟩,⟨Z3488,(R Z7684 u110 110),Z3488,Z3488⟩⟩,⟨⟨Z694,(R (R Z4847 u72 72) u124 124),Z694,Z694⟩,⟨Z1817,Z5834,Z1817,Z1817⟩,⟨(R (R Z2779 u22 22) u38 38),Z6712,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3716⟩,⟨⟨(R u24 Z975 24),(R (R Z5010 u76 76) u124 124),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2141,Z6123,Z2141,Z2141⟩,⟨(R Z3012 u124 124),(R Z7111 u104 104),(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,(R Z5296 u124 124),Z1362,Z1362⟩,⟨Z2364,Z6474,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7593 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4730 u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5726,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2575 113),Z6620,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3574,Z7754,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z745 79),(R Z4885 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5864 u124 124),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u127 Z2837 127),Z6768,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5047 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2164,Z6163,Z2164,Z2164⟩,⟨Z3091,Z7127,Z3091,Z3091⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4506 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1396 26),Z5463,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2466,Z6524,Z2466,Z2466⟩,⟨(R u127 Z3300 127),Z7641,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4757 u72 72) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1657 u88 88),(R (R Z5769 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6647 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z7802 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4913 u76 76) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,Z5979,Z2029,Z2029⟩,⟨(R u24 Z2878 24),(R Z6844 u110 110),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3813⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5100 u78 78) u124 124),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2189,Z6275,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z7157 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4566 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5588 u36 36) u100 100),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2518 49),Z6558,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,Z7662,Z3420,Z3420⟩⟩,⟨⟨Z591,(R Z4800 u72 72),Z591,Z591⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5785 u36 36) u100 100),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2700,Z6679,Z2700,Z2700⟩,⟨Z3666,(R Z7845 u110 110),Z3666,Z3666⟩⟩,⟨⟨Z948,(R (R (R Z4956 u36 36) u76 76) u100 100),Z948,Z948⟩,⟨Z2110,(R Z6016 u110 110),Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z7067,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩,⟨⟨(R u24 Z1199 24),(R (R (R Z5156 u36 36) u78 78) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2249,Z6404,Z2249,Z2249⟩,⟨Z3210,Z7335,Z3210,Z3210⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4328,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5264,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R Z2343 u110 110),Z6446,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3250 127),(R Z7449 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1504,Z1504⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6596,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3495,(R Z7693 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R Z4856 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R Z5845 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),Z6737,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3725⟩,⟨⟨(R u24 (R u18 Z981 18) 24),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R (R Z3017 u90 90) u124 124),Z7115,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4464 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1369,Z5307,Z1369,Z1369⟩,⟨(R Z2374 u38 38),Z6488,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3268 63),Z7611,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4738 u72 72) u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5746,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6630 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,Z7761,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z749 79),(R Z4891 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1980,(R Z5869 u124 124),Z1980,Z1980⟩,⟨(R u127 Z2847 127),Z6808,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩,⟨⟨Z1023,(R (R Z5052 u76 76) u124 124),Z1023,Z1023⟩,⟨Z2171,Z6236,Z2171,Z2171⟩,⟨Z3095,Z7135,Z3095,Z3095⟩,(R (R Z4050 u76 76) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4514 u36 36) u100 100),Z141,Z141⟩,⟨Z1401,(R (R Z5470 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2478,Z6536,Z2478,Z2478⟩,⟨Z3321,(R Z7648 u110 110),Z3321,Z3321⟩⟩,⟨⟨Z567,(R (R Z4763 u72 72) u78 78),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5773 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,(R Z6652 u104 104),Z2662,Z2662⟩,⟨Z3637,(R Z7814 u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4918 u76 76) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2050,Z5991,Z2050,Z2050⟩,⟨(R Z2907 u88 88),Z6858,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3823⟩,⟨⟨Z1167,(R (R (R Z5128 u36 36) u78 78) u100 100),Z1167,Z1167⟩,⟨Z2203,Z6288,Z2203,Z2203⟩,⟨Z3175,(R Z7163 u110 110),Z3175,Z3175⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z4574 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R (R Z5610 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,(R Z7667 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z630 15),(R Z4810 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1785,Z5818,Z1785,Z1785⟩,⟨(R u49 Z2719 49),Z6688,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3689⟩,⟨⟨Z952,(R Z4965 u76 76),Z952,Z952⟩,⟨Z2121,Z6022,Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z7081,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩,⟨⟨(R u24 (R Z1208 u22 22) 24),(R Z5174 u78 78),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2258,Z6414,Z2258,Z2258⟩,⟨(R Z3224 u110 110),Z7340,(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4354,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5270 u36 36) u100 100),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2349,Z6454,Z2349,Z2349⟩,⟨(R u127 Z3254 127),Z7568,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4710,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1512 26),(R (R Z5709 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2549 49),(R Z6603 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,(R Z7716 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4861 u36 36) u72 72) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),Z5851,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2797 86),Z6742,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3745⟩,⟨⟨(R u18 Z985 18),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2149,Z6147,Z2149,Z2149⟩,⟨(R u127 Z3056 127),Z7119,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4010 u36 36) u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4474 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,Z5439,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6494,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7625,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R (R Z4744 u72 72) u76 76),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5761 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6636 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3595,Z7771,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4899 u72 72) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1990,Z5918,Z1990,Z1990⟩,⟨Z2855,Z6824,Z2855,Z2855⟩,Z3774⟩,⟨⟨(R u86 Z1051 86),(R (R Z5056 u76 76) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2178,Z6252,Z2178,Z2178⟩,⟨(R u63 Z3127 63),(R Z7145 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4538,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u26 Z1407 26),Z5495,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6543 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3327,(R Z7653 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z579,(R (R Z4767 u72 72) u78 78),Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u36 36),Z6663,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3644,(R Z7826 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,Z6000,Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u104 104),Z6876,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3842⟩,⟨⟨(R Z1179 u88 88),(R Z5145 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2236,Z6300,Z2236,Z2236⟩,⟨Z3194,(R Z7168 u110 110),Z3194,Z3194⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6572,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R Z7672 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4828 u36 36) u72 72) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u36 36),Z5824,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6696 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3694⟩,⟨⟨Z966,(R (R Z4989 u76 76) u124 124),Z966,Z966⟩,⟨Z2133,Z6027,Z2133,Z2133⟩,⟨Z2966,(R Z7100 u104 104),Z2966,Z2966⟩,Z3879⟩,⟨⟨Z1274,(R Z5186 u78 78),Z1274,Z1274⟩,⟨Z2269,(R Z6422 u104 104),Z2269,Z2269⟩,⟨(R Z3228 u110 110),Z7361,(R Z3228 u110 110),(R Z3228 u110 110)⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5274 u36 36) u100 100),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2355,Z6464,Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z7577,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4718,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1528 86),(R (R Z5713 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2569 113),Z6612,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3563,Z7730,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4865 u36 36) u72 72) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1923 u69 69),Z5857,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z2814 63),Z6746,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩,⟨⟨Z1005,(R Z5037 u76 76),Z1005,Z1005⟩,⟨Z2153,(R Z6156 u110 110),Z2153,Z2153⟩,⟨(R u127 Z3063 127),Z7123,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,(R Z5452 u124 124),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6504,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7632,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4750 u72 72) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1645,(R (R Z5765 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u113 Z2632 113),(R Z6642 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z7789,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4903 u72 72) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2024 u104 104),Z5959,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,Z6836,Z2871,Z2871⟩,Z3799⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),(R Z5091 u78 78),(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨(R Z2185 u110 110),Z6264,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3152 127),(R Z7152 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),(R Z4548 u124 124),(R (R (R Z190 u66 66) u72 72) u100 100),(R (R (R Z190 u66 66) u72 72) u100 100)⟩,⟨Z1413,Z5505,Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z6551,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7658,Z3352,Z3352⟩⟩,⟨⟨Z586,(R Z4776 u72 72),Z586,Z586⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5781 u36 36) u100 100) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2695 u124 124),Z6671,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3651,Z7836,Z3651,Z3651⟩⟩,⟨⟨Z917,(R Z4933 u76 76),Z917,Z917⟩,⟨Z2105,Z6008,Z2105,Z2105⟩,⟨(R u49 Z2926 49),Z7055,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3858⟩,⟨⟨(R u24 Z1189 24),(R (R (R Z5152 u36 36) u78 78) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2241,(R Z6336 u110 110),Z2241,Z2241⟩,⟨Z3200,Z7321,Z3200,Z3200⟩,(R (R (R Z4150 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u24 Z359 24),Z4636,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1494,(R Z5650 u124 124),Z1494,Z1494⟩,⟨(R u113 Z2535 113),Z6580,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,Z7679,Z3462,Z3462⟩⟩,⟨⟨Z678,(R (R Z4836 u72 72) u124 124),Z678,Z678⟩,⟨(R Z1812 u100 100),Z5828,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2775 u22 22),Z6704,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3701⟩,⟨⟨(R u24 (R u18 Z971 18) 24),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u24 (R u18 Z971 18) 24),(R u24 (R u18 Z971 18) 24)⟩,⟨Z2137,Z6118,Z2137,Z2137⟩,⟨(R u26 Z2984 26),Z7107,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3885⟩,⟨⟨(R Z1283 u90 90),(R Z5191 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6428,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3235 63),Z7412,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4242,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z1291 26),(R (R Z5248 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2303,Z6440,Z2303,Z2303⟩,⟨(R u63 Z3247 63),(R Z7427 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4676,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1500,(R (R Z5666 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z6592,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7685,Z3489,Z3489⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z4849 u36 36) u72 72) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1871,Z5836,Z1871,Z1871⟩,⟨Z2781,Z6732,Z2781,Z2781⟩,Z3719⟩,⟨⟨(R u24 Z976 24),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2142,Z6131,Z2142,Z2142⟩,⟨(R (R Z3013 u90 90) u124 124),Z7112,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4454,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1363,Z5297,Z1363,Z1363⟩,⟨Z2367,Z6476,Z2367,Z2367⟩,⟨(R u63 Z3265 63),Z7595,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z472,(R (R (R Z4733 u72 72) u76 76) u78 78),Z472,Z472⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5727,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6623,Z2594,Z2594⟩,⟨Z3575,(R Z7755 u110 110),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R Z4886 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5865,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2840 127),Z6774,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z5049 u76 76) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2165,Z6164,Z2165,Z2165⟩,⟨Z3092,Z7131,Z3092,Z3092⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4508 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1397 26),(R (R Z5466 u36 36) u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2467,Z6532,Z2467,Z2467⟩,⟨Z3317,Z7642,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z4758 u36 36) u72 72) u78 78) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5770 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z6648 u104 104),Z2645,Z2645⟩,⟨Z3632,Z7807,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4914 u76 76) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,⟨Z2880,Z6845,Z2880,Z2880⟩,Z3814⟩,⟨⟨Z1129,(R Z5101 u78 78),Z1129,Z1129⟩,⟨Z2191,Z6276,Z2191,Z2191⟩,⟨(R u127 Z3164 127),Z7158,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4568 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5598 u36 36) u100 100),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6559,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3432,(R Z7663 u110 110),Z3432,Z3432⟩⟩,⟨⟨Z618,(R Z4802 u72 72),Z618,Z618⟩,⟨Z1765,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6680,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,Z7846,Z3684,Z3684⟩⟩,⟨⟨Z949,(R Z4962 u76 76),Z949,Z949⟩,⟨Z2112,Z6018,Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z7069,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩,⟨⟨(R u24 Z1200 24),(R Z5167 u78 78),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2252,Z6410,Z2252,Z2252⟩,⟨Z3214,(R Z7336 u104 104),Z3214,Z3214⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4330 u36 36) u100 100),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5265,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2344 u110 110),Z6447,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3251 127),Z7452,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4698,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1506 26),(R (R Z5671 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2546 49),Z6599,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,Z7696,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4857 u72 72) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z5846,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2794 86),Z6738,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3726⟩,⟨⟨(R u24 (R u18 Z982 18) 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨Z2146,Z6140,Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z7116,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4466,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1370,(R Z5310 u124 124),Z1370,Z1370⟩,⟨Z2401,Z6490,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7617 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z481,(R (R Z4739 u72 72) u76 76),Z481,Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5748 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6631 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,Z7762,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),(R Z4894 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1983,Z5870,Z1983,Z1983⟩,⟨(R u127 Z2849 127),Z6815,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3769⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R Z5053 u76 76),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2172,Z6244,Z2172,Z2172⟩,⟨Z3096,Z7136,Z3096,Z3096⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z4515 u36 36) u100 100),Z146,Z146⟩,⟨Z1404,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1404,Z1404⟩,⟨Z2479,Z6539,Z2479,Z2479⟩,⟨Z3322,Z7650,Z3322,Z3322⟩⟩,⟨⟨Z569,(R (R Z4764 u72 72) u78 78),Z569,Z569⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5774 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,Z6656,Z2665,Z2665⟩,⟨Z3639,(R Z7822 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4919 u76 76) u78 78) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5992,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6862,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3829⟩,⟨⟨Z1168,(R Z5137 u78 78),Z1168,Z1168⟩,⟨Z2204,Z6291,Z2204,Z2204⟩,⟨Z3177,Z7164,Z3177,Z3177⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z4576 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1468,(R (R Z5611 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3445,(R Z7668 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4811 u72 72) u124 124),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1786 u36 36),Z5819,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6691 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3690⟩,⟨⟨Z961,(R Z4980 u76 76),Z961,Z961⟩,⟨Z2125,Z6023,Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z7095,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩,⟨⟨Z1235,(R Z5175 u78 78),Z1235,Z1235⟩,⟨Z2261,Z6416,Z2261,Z2261⟩,⟨Z3225,Z7350,Z3225,Z3225⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4356,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5271 u36 36) u100 100),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2351,Z6456,Z2351,Z2351⟩,⟨(R u127 Z3255 127),Z7569,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4712,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1513 26),(R (R Z5710 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6604 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3517,(R Z7717 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4862 u36 36) u72 72) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1900 102),Z5853,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6743,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3746⟩,⟨⟨(R u18 Z986 18),(R Z5030 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2150,Z6148,Z2150,Z2150⟩,⟨(R u127 Z3057 127),Z7120,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4012 u36 36) u72 72) u100 100)⟩⟩,⟨⟨⟨Z113,(R (R Z4475 u36 36) u100 100),Z113,Z113⟩,⟨Z1388,(R Z5441 u124 124),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6496,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z7626,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R (R Z4747 u72 72) u76 76),(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z1606,(R (R Z5762 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R (R Z6638 u104 104) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3596,Z7775,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),(R Z4900 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,Z5934,Z2001,Z2001⟩,⟨Z2859,Z6826,Z2859,Z2859⟩,Z3793⟩,⟨⟨(R u86 Z1053 86),(R (R (R Z5063 u36 36) u78 78) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2182,Z6255,Z2182,Z2182⟩,⟨(R u63 Z3128 63),Z7147,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4542,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u26 Z1408 26),Z5499,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2505 u104 104),(R Z6544 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3328,Z7654,Z3328,Z3328⟩⟩,⟨⟨Z580,(R Z4769 u72 72),Z580,Z580⟩,⟨Z1712,(R (R Z5778 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2680,Z6664,Z2680,Z2680⟩,⟨Z3645,(R (R Z7829 u104 104) u110 110),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2095,(R Z6003 u104 104),Z2095,Z2095⟩,⟨Z2912,(R Z6880 u110 110),Z2912,Z2912⟩,Z3845⟩,⟨⟨(R Z1180 u88 88),(R (R Z5146 u78 78) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2237,Z6316,Z2237,Z2237⟩,⟨Z3195,(R Z7169 u110 110),Z3195,Z3195⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z4588 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R (R Z5616 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R Z6574 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7673,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R Z4832 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,Z5825,Z1791,Z1791⟩,⟨Z2750,(R Z6700 u110 110),Z2750,Z2750⟩,Z3696⟩,⟨⟨Z967,(R (R (R Z4992 u36 36) u76 76) u100 100),Z967,Z967⟩,⟨Z2134,Z6107,Z2134,Z2134⟩,⟨Z2977,Z7102,Z2977,Z2977⟩,Z3880⟩,⟨⟨Z1277,(R Z5187 u78 78),Z1277,Z1277⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6423 u104 104),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3229 u110 110),Z7376,(R Z3229 u110 110),(R Z3229 u110 110)⟩,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4426,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2358,(R Z6467 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z7578,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4720,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1530,(R (R Z5714 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2570 113),(R Z6616 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3564,Z7736,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z4866 u36 36) u72 72) u100 100) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1956 102),Z5859,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),Z6747,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩,⟨⟨Z1006,(R Z5038 u76 76),Z1006,Z1006⟩,⟨Z2154,Z6159,Z2154,Z2154⟩,⟨Z3073,(R Z7124 u110 110),Z3073,Z3073⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,(R (R Z5454 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6512,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),Z7633,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4753 u72 72) u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1654 u88 88),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),(R Z6643 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,(R Z7793 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4906 u76 76) u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2025 u104 104),Z5967,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2872 24),Z6838,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3800⟩,⟨⟨(R u86 Z1111 86),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2186,(R Z6267 u104 104),Z2186,Z2186⟩,⟨(R u127 Z3153 127),(R Z7153 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z4550,(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z1414,(R Z5506 u124 124),Z1414,Z1414⟩,⟨(R u49 Z2514 49),Z6552,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z7659,Z3357,Z3357⟩⟩,⟨⟨Z588,(R Z4777 u72 72),Z588,Z588⟩,⟨(R Z1736 u36 36),(R (R Z5782 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6672,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3661,(R Z7839 u110 110),Z3661,Z3661⟩⟩,⟨⟨Z922,(R Z4934 u76 76),Z922,Z922⟩,⟨Z2107,Z6011,Z2107,Z2107⟩,⟨(R u49 Z2929 49),Z7056,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3860⟩,⟨⟨(R u24 Z1190 24),(R (R (R Z5153 u36 36) u78 78) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2242,Z6340,Z2242,Z2242⟩,⟨Z3201,Z7331,Z3201,Z3201⟩,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨Z360,Z4640,Z360,Z360⟩,⟨Z1495,Z5651,Z1495,Z1495⟩,⟨(R u113 Z2537 113),Z6584,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,Z7680,Z3463,Z3463⟩⟩,⟨⟨Z684,(R Z4837 u72 72),Z684,Z684⟩,⟨(R Z1813 u100 100),Z5829,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6707,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3703⟩,⟨⟨(R u18 Z972 18),(R Z5005 u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2138,Z6119,Z2138,Z2138⟩,⟨Z2986,Z7108,Z2986,Z2986⟩,Z3886⟩,⟨⟨(R Z1285 u90 90),Z5211,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6432,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3237 63),Z7413,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4250,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5258 u36 36) u100 100),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2304,Z6442,Z2304,Z2304⟩,⟨(R u127 Z3248 127),Z7429,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4678,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1501 26),(R (R Z5668 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2543 49),Z6594,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,Z7687,Z3491,Z3491⟩⟩,⟨⟨(R Z696 u6 6),(R Z4852 u72 72),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1885,(R Z5837 u124 124),Z1885,Z1885⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6735,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3722⟩,⟨⟨(R u24 Z977 24),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2143,Z6132,Z2143,Z2143⟩,⟨(R (R Z3014 u90 90) u124 124),Z7113,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨Z88,Z4456,Z88,Z88⟩,⟨Z1364,Z5298,Z1364,Z1364⟩,⟨(R Z2369 u38 38),Z6482,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3266 63),Z7596,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4734 u72 72) u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5729,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6627,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3577,Z7757,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z747 79),(R Z4888 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6776,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3764⟩,⟨⟨(R Z1021 u88 88),(R Z5050 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2166,Z6167,Z2166,Z2166⟩,⟨Z3093,Z7132,Z3093,Z3093⟩,(R (R Z4042 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1398 26),(R (R Z5467 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2468,Z6534,Z2468,Z2468⟩,⟨Z3318,(R Z7645 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4760 u72 72) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5771 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6650 u104 104),Z2647,Z2647⟩,⟨Z3633,Z7810,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4916 u76 76) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2039,Z5983,Z2039,Z2039⟩,⟨Z2886,Z6846,Z2886,Z2886⟩,Z3816⟩,⟨⟨(R u24 Z1130 24),(R (R (R Z5117 u36 36) u78 78) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2197,(R Z6280 u110 110),Z2197,Z2197⟩,⟨(R u127 Z3165 127),(R Z7159 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z4570 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5606 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2525 113),Z6560,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,Z7665,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4803 u36 36) u72 72) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,(R (R Z5787 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u49 Z2707 49),Z6683,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,Z7848,Z3686,Z3686⟩⟩,⟨⟨Z950,(R Z4963 u76 76),Z950,Z950⟩,⟨Z2113,Z6019,Z2113,Z2113⟩,⟨(R u113 Z2946 113),Z7071,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩,⟨⟨(R u24 Z1201 24),(R Z5168 u78 78),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2254,Z6411,Z2254,Z2254⟩,⟨Z3216,Z7338,Z3216,Z3216⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4332 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1298 26),(R Z5266 u124 124),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2345 u110 110),Z6448,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7469 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4704 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1507 26),Z5702,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2547 49),Z6600,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R (R Z7714 u104 104) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),(R Z4858 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z5847,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6740,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3729⟩,⟨⟨(R u24 (R u18 Z983 18) 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨Z2147,(R Z6143 u104 104),Z2147,Z2147⟩,⟨(R u63 Z3025 63),Z7117,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4468,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1371,(R Z5312 u124 124),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6491,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z7622,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R Z4740 u72 72) u76 76),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5750 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2606 49),(R Z6632 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3591,(R Z7765 u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z751 79),(R Z4897 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1984,(R Z5872 u124 124),Z1984,Z1984⟩,⟨(R u127 Z2850 127),Z6817,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5054 u76 76) u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2176,Z6246,Z2176,Z2176⟩,⟨Z3097,Z7140,Z3097,Z3097⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4516 u36 36) u100 100),Z158,Z158⟩,⟨(R u26 Z1405 26),(R (R Z5472 u36 36) u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6540,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3324,Z7651,Z3324,Z3324⟩⟩,⟨⟨Z576,(R (R Z4765 u72 72) u78 78),Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5775 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6659 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3641,(R Z7824 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4920 u76 76) u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5994,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6864 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3830⟩,⟨⟨(R Z1176 u88 88),(R (R (R Z5138 u36 36) u78 78) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2214,Z6292,Z2214,Z2214⟩,⟨Z3182,Z7165,Z3182,Z3182⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z4578 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1469,(R (R Z5613 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R (R Z7669 u104 104) u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),(R Z4812 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),(R Z5821 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6692 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩,⟨⟨Z964,(R (R (R Z4981 u36 36) u76 76) u100 100),Z964,Z964⟩,⟨Z2130,Z6024,Z2130,Z2130⟩,⟨(R u113 Z2958 113),Z7096,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3876⟩,⟨⟨(R u26 Z1236 26),(R Z5177 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2263 u36 36),Z6418,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3226 u110 110),Z7352,(R Z3226 u110 110),(R Z3226 u110 110)⟩,(R (R Z4182 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1304 26),(R (R Z5272 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2352,Z6460,Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z7571 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4714 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,(R (R Z5711 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6608,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3525,Z7724,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4863 u36 36) u72 72) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),Z5854,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6744 u110 110),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3747⟩,⟨⟨(R u24 Z989 24),(R Z5031 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2151,Z6152,Z2151,Z2151⟩,⟨(R u127 Z3061 127),(R Z7121 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4476 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1389,Z5442,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6500,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7629 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R (R Z4748 u72 72) u76 76),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90)⟩,⟨Z1629,(R (R Z5763 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2623 113),(R (R Z6639 u104 104) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,(R Z7781 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4901 u72 72) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,Z5942,Z2015,Z2015⟩,⟨Z2860,Z6828,Z2860,Z2860⟩,Z3794⟩,⟨⟨(R u86 Z1058 86),(R Z5066 u78 78),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2183 u110 110),Z6256,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u63 Z3140 63),(R Z7148 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4544,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u26 Z1409 26),Z5503,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2509 49),Z6547,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3345,Z7655,Z3345,Z3345⟩⟩,⟨⟨Z583,(R Z4773 u72 72),Z583,Z583⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5779 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2686,Z6667,Z2686,Z2686⟩,⟨Z3647,(R Z7832 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4931 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2096,(R Z6004 u104 104),Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z6882,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩,⟨⟨(R u24 Z1187 24),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2238,(R Z6323 u104 104),Z2238,Z2238⟩,⟨Z3197,Z7171,Z3197,Z3197⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4624,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,Z5639,Z1479,Z1479⟩,⟨(R u113 Z2533 113),(R Z6575 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7674 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),(R Z4834 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z5826 u124 124),Z1808,Z1808⟩,⟨Z2753,Z6702,Z2753,Z2753⟩,Z3697⟩,⟨⟨Z969,(R Z4999 u76 76),Z969,Z969⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨(R u26 Z2978 26),Z7105,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3881⟩,⟨⟨Z1280,(R Z5189 u78 78),Z1280,Z1280⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6424 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3232 63),(R Z7378 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4430 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1311 26),(R (R Z5276 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2360,(R Z6468 u104 104),Z2360,Z2360⟩,⟨(R u127 Z3261 127),(R Z7581 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,(R Z4722 u124 124),Z455,Z455⟩,⟨(R u86 Z1535 86),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2572 113),Z6618,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3566,Z7747,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4867 u36 36) u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5862 u124 124),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u63 Z2826 63),Z6766,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨Z1016,(R Z5039 u76 76),Z1016,Z1016⟩,⟨Z2155,Z6160,Z2155,Z2155⟩,⟨Z3085,Z7125,Z3085,Z3085⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4502,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,Z5461,Z1394,Z1394⟩,⟨Z2454,Z6516,Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z7636 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4755 u72 72) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1655,(R (R Z5767 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2634 113),(R Z6644 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z7796,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4910 u76 76) u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2027 u104 104),Z5968,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2873,Z6842,Z2873,Z2873⟩,Z3810⟩,⟨⟨(R u86 (R u70 Z1112 70) 86),(R Z5098 u78 78),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨(R Z2187 u110 110),(R Z6268 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3154 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R Z4558 u36 36) u100 100),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100)⟩,⟨Z1425,Z5507,Z1425,Z1425⟩,⟨(R u49 Z2515 49),(R Z6555 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z7660 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z589,(R Z4781 u72 72),Z589,Z589⟩,⟨(R Z1737 u38 38),(R (R Z5783 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6675 u110 110),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3663,Z7842,Z3663,Z3663⟩⟩,⟨⟨(R Z940 u17 17),(R Z4954 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2108,Z6012,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z7057,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩,⟨⟨(R u24 Z1191 24),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2246,Z6348,Z2246,Z2246⟩,⟨Z3203,Z7332,Z3203,Z3203⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u24 Z370 24),Z4652,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1496,(R (R Z5653 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2538 113),(R Z6587 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z7681,Z3465,Z3465⟩⟩,⟨⟨(R Z692 u6 6),(R (R (R Z4839 u36 36) u72 72) u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1814 u100 100),(R Z5830 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6708,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3704⟩,⟨⟨(R u18 Z973 18),(R Z5008 u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2139,Z6120,Z2139,Z2139⟩,⟨Z2997,Z7109,Z2997,Z2997⟩,(R Z3903 u78 78)⟩,⟨⟨(R Z1286 u90 90),(R (R Z5212 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R Z6434 u110 110),Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z7422,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4214 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22878 ok22878)
