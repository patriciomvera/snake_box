import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s22943 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6420223621556246741008) (lf 90117) (lf 90117)) (node (lf 2751782921) (lf 1080963973643927606) (lf 2751782921) (lf 2751782921)) (node (lf 68725987057755) (lf 7674647256766074994708) (lf 68725987057755) (lf 68725987057755)) (lf 8658034785)) (node (node (lf 9597722763) (lf 837765192095219736) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834773) (lf 666607518017028104) (lf 33538661834773) (lf 33538661834773)) (node (lf 7047274567) (lf 8117414162626811232298) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 14161240211) (lf 8264979100320919928860) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 120959098355804) (lf 614467) (lf 614467)) (node (lf 141303419347153) (lf 8707854098070271393852) (lf 141303419347153) (lf 141303419347153)) (lf 3219847)) (node (node (lf 103914386137229) (lf 1080959575597318190) (lf 103914386137229) (lf 103914386137229)) (node (lf 53331750412305) (lf 7231970428395444469768) (lf 53331750412305) (lf 53331750412305)) (lf 2056315) (lf 1597492))) (node (node (node (lf 872488965) (lf 9297942718657935556624) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 8855446063959214129210) (lf 15772016811) (lf 15772016811)) (node (lf 1135030266232520860) (lf 8707709960891962720276) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3318163)) (node (node (lf 86321394720901) (lf 12482723864) (lf 86321394720901) (lf 86321394720901)) (node (lf 135801968418983) (lf 105015709630476) (lf 135801968418983) (lf 135801968418983)) (node (lf 108807456308923179341512744) (lf 990895284463304764) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195211)) (node (node (lf 1677910035) (lf 1134992876326518812) (lf 1677910035) (lf 1677910035)) (node (lf 98531217785703672605851654) (lf 111063493050442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577880243) (lf 990899677141106756) (lf 16577880243) (lf 16577880243)) (lf 878301992559493136)) (node (node (lf 1319055) (lf 9298239972726016966702) (lf 1319055) (lf 1319055)) (node (lf 102158438020455122562727954) (lf 891787499989942280) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329366109) (lf 117660831105096))) (node (node (node (lf 1105927) (lf 9297996761853464100880) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 13825114190) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101305041) (lf 936830093333495828) (lf 15101305041) (lf 15101305041)) (lf 3424537)) (node (node (lf 13892968591) (lf 123151745450008) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 860280998456541222) (lf 103916399648923) (lf 103916399648923)) (node (lf 1941613) (lf 936859785516154954) (lf 1941613) (lf 1941613)) (lf 3408225)) (node (node (lf 1269787) (lf 113260972589096) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 6124985639985762959368) (lf 44535120437257) (lf 44535120437257)) (node (lf 138555110105330) (lf 990907373722501202) (lf 138555110105330) (lf 138555110105330)) (lf 117660831105048)) (node (node (lf 270361) (lf 131948912115764) (lf 270361) (lf 270361)) (node (lf 51132995510293) (lf 7748299120674179547148) (lf 51132995510293) (lf 51132995510293)) (lf 139104664527069) (lf 117660831105108))) (node (node (node (lf 40134925950981) (lf 1134986279256752144) (lf 40134925950981) (lf 40134925950981)) (node (lf 925713) (lf 131956428636256) (lf 925713) (lf 925713)) (node (lf 1990891) (lf 101166210678822) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 720655664502898824) (lf 95667980976156) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570860061) (lf 105014769811498) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194343) (lf 7305793462074738245692) (lf 16175194343) (lf 16175194343)) (lf 3309933)) (node (node (lf 51129237069837) (lf 11677368366) (lf 51129237069837) (lf 51129237069837)) (node (lf 131405666967755) (lf 747672311913824264) (lf 131405666967755) (lf 131405666967755)) (lf 16577781975) (lf 963877533915988008)) (node (node (lf 56628540203047) (lf 1135030259721961524) (lf 56628540203047) (lf 56628540203047)) (node (lf 2031840) (lf 7748515293456293724172) (lf 2031840) (lf 2031840)) (lf 2105595) (lf 981863889643962384)))) (node (node (node (node (lf 1106053) (lf 8855193839290336739344) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 12482838586) (lf 12416524455) (lf 12416524455)) (node (lf 68725718605853) (lf 945857086750343188) (lf 68725718605853) (lf 68725718605853)) (lf 1056865)) (node (node (lf 13624270987) (lf 1080959575597105176) (lf 13624270987) (lf 13624270987)) (node (lf 1387141674136125460) (lf 105015709597704) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 16040911015) (lf 891806191687614506) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 46731190542357) (lf 85767544700956) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663171) (lf 882810542942093372) (lf 1663171) (lf 1663171)) (node (lf 1153054011731837136) (lf 7674737355146901635140) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539325)) (node (node (lf 8117288054694580748428) (lf 119858445107246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62128917192721) (lf 846751503716155400) (lf 62128917192721) (lf 62128917192721)) (lf 16980599027) (lf 131954482479156))) (node (node (node (lf 4630618117) (lf 9664102416) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422538) (lf 13825065032) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 778331) (lf 7748515297854340235284) (lf 778331) (lf 778331)) (lf 3326217)) (node (node (lf 702640716170477700) (lf 113254932742168) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653868811560468630) (lf 105012756545548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742763) (lf 891820490707484740) (lf 7315742763) (lf 7315742763)) (lf 3440975)) (node (node (lf 5838921751) (lf 783718698971414568) (lf 5838921751) (lf 5838921751)) (node (lf 127007486173319) (lf 129755190755432) (lf 127007486173319) (lf 127007486173319)) (node (lf 9224480056519836713138) (lf 7748542346939895201862) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212048072720)) (node (node (lf 1269903) (lf 100061195714612) (lf 1269903) (lf 1269903)) (node (lf 1089990970954113218) (lf 936823496263729160) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852675792889672658419804) (lf 138551552344136))) (node (node (node (lf 9597689991) (lf 1080943082922901520) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 14362001492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9445746397716005126304) (lf 945837292588253204) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391773)) (node (node (lf 1140973577) (lf 1008923970718318616) (lf 1140973577) (lf 1140973577)) (node (lf 138001260109979) (lf 882810541465698342) (lf 138001260109979) (lf 138001260109979)) (node (lf 1639378441600868452) (lf 1062960575082758218) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3514795)) (node (node (lf 10537361555) (lf 123156577386536) (lf 10537361555) (lf 10537361555)) (node (lf 12175328513094792527882) (lf 7305577260705321746440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 1099008059235991656) (lf 2023543) (lf 2023543)) (lf 138551552344088)) (node (node (lf 794657) (lf 14630469684) (lf 794657) (lf 794657)) (node (lf 12618104422856248672278) (lf 747674510937079820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345000124) (lf 981902379597906006))) (node (node (node (lf 79791760605864921497911300) (lf 8855446040869469945872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 63225610002451) (lf 138554572243056) (lf 63225610002451) (lf 63225610002451)) (node (lf 7315726437) (lf 8707709970787567370278) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 936836693155217544) (lf 9150368772665060474908) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 68723570810909) (lf 846774592856358962) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943791) (lf 8707746011679214305340) (lf 16040943791) (lf 16040943791)) (lf 3457393)) (node (node (lf 51131384569869) (lf 1135002771930906670) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405666967695) (lf 7305676339897124077576) (lf 131405666967695) (lf 131405666967695)) (lf 1693423836756623476) (lf 878301994572759086)) (node (node (lf 100617059377319) (lf 8855274924974350483510) (lf 100617059377319) (lf 100617059377319)) (node (lf 104576584825608357357961242) (lf 7748524300655548481548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439) (lf 1134986279256260624)))) (node (node (node (node (lf 1138823) (lf 6862972500923845558288) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 117660227125306) (lf 101166412513416) (lf 101166412513416)) (node (lf 68725718556701) (lf 1098979474081218580) (lf 68725718556701) (lf 68725718556701)) (lf 17249018097)) (node (node (lf 1155085) (lf 426008) (lf 1155085) (lf 1155085)) (node (lf 1387172460931489812) (lf 909832137216704520) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1108016365720617126) (lf 846777896961278002) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227973)) (node (node (lf 83418980840616371454885892) (lf 117658213859356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11953940559313576148996) (lf 1062954528037240892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852679251) (lf 9002902928456405270596) (lf 7852679251) (lf 7852679251)) (lf 3441023)) (node (node (lf 8117414157133615890572) (lf 138550143057966) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 132506252353681) (lf 7674728314962298044424) (lf 132506252353681) (lf 132506252353681)) (lf 16846315739) (lf 1008913531129298998))) (node (node (node (lf 1122437) (lf 6863008529720864587792) (lf 1122437) (lf 1122437)) (node (lf 15906201741) (lf 16107044936) (lf 15906201741) (lf 15906201741)) (node (lf 1827035) (lf 7674737328758622568468) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 5301985295) (lf 688152) (lf 5301985295) (lf 5301985295)) (node (lf 16644513974) (lf 860280997248581652) (lf 16644513974) (lf 16644513974)) (node (lf 15906726091) (lf 107764488405060) (lf 15906726091) (lf 15906726091)) (lf 3359063)) (node (node (lf 14429642887) (lf 1008898681950601256) (lf 14429642887) (lf 14429642887)) (node (lf 1035945575395639430) (lf 6124949611188743929864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528305913909) (lf 945864780378947654) (lf 66528305913909) (lf 66528305913909)) (lf 1080971122617221136)) (node (node (lf 1564815) (lf 12482723892) (lf 1564815) (lf 1564815)) (node (lf 8929206034056095482002) (lf 945830695518486536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852675792886373586534460) (lf 14631329882))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (node (lf 3154452497) (lf 16643981396) (lf 3154452497) (lf 3154452497)) (node (lf 106994141370981130044981282) (lf 1062930883168501780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 5435957257) (lf 1135030259721961496) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150619963546) (lf 1062954526560845862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980517101) (lf 1098992670636671056) (lf 16980517101) (lf 16980517101)) (lf 3342691)) (node (node (lf 12550627475) (lf 8855364989270316662824) (lf 12550627475) (lf 12550627475)) (node (lf 1053955576127045770) (lf 9002677715489687502856) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8121147447) (lf 878301993364799516)) (node (node (lf 319523) (lf 16912449588) (lf 319523) (lf 319523)) (node (lf 16577650887) (lf 936849886958714892) (lf 16577650887) (lf 16577650887)) (lf 1056891) (lf 1080983770423492698))) (node (node (node (lf 79174032212100) (lf 783712100156669976) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213631667) (lf 1080987063388209236) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852564549) (lf 945847188192903206) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 5570453523) (lf 85766739230748) (lf 5570453523) (lf 5570453523)) (node (lf 16980091037) (lf 1062954527366152242) (lf 16980091037) (lf 16980091037)) (node (lf 8855513644349823500462) (lf 891816087292264508) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941)) (node (node (lf 85837127663781805736230924) (lf 102266258800686) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8781650092566125297806) (lf 882806691161735176) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130805) (lf 927848737299611694)) (node (node (lf 127005875314855) (lf 12214501430) (lf 127005875314855) (lf 127005875314855)) (node (lf 138003407855819) (lf 1098955282677825548) (lf 138003407855819) (lf 138003407855819)) (lf 2023615) (lf 6862891436130552741904)))) (node (node (node (node (lf 1597579) (lf 7895990169053459496976) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 138550948364346) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 139103053766813) (lf 7674692292762348781588) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 1206980094170578948) (lf 131948911951896) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1396180759362289686) (lf 1098983321566609416) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66528037642281) (lf 891816092660973628) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)) (node (node (lf 10000416900) (lf 136349911810076) (lf 10000416900) (lf 10000416900)) (node (lf 125357547602052) (lf 107764958167108) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846332147) (lf 9002947964452679057476) (lf 16846332147) (lf 16846332147)) (lf 878287698908119056)) (node (node (lf 188431) (lf 8855446057362144362542) (lf 188431) (lf 188431)) (node (lf 1080987069898670224) (lf 9002893888271801679880) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16846119099) (lf 13087752250))) (node (node (node (lf 13221601413) (lf 9297978747454954586128) (lf 13221601413) (lf 13221601413)) (node (lf 129754989936780) (lf 131948912214088) (lf 129754989936780) (lf 129754989936780)) (node (lf 12986944728738600452128) (lf 9002902902068126203924) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293461)) (node (node (lf 13892722831) (lf 16643981336) (lf 13892722831) (lf 13892722831)) (node (lf 11584825526706189451290) (lf 882810540257738772) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16846250187) (lf 945864785747656774) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 1261025489527685140) (lf 102265856147496) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 57729796874311) (lf 7305541231908302716936) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104933028083) (lf 1098987168515031110) (lf 139104933028083) (lf 139104933028083)) (lf 107214061027352)) (node (node (lf 2214830097) (lf 589876) (lf 2214830097) (lf 2214830097)) (node (lf 64327135158341) (lf 1098953083654569992) (lf 64327135158341) (lf 64327135158341)) (lf 139105067049149) (lf 16913031292))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (node (lf 7583686673) (lf 138552827412566) (lf 7583686673) (lf 7583686673)) (node (lf 1876163) (lf 801732000116785190) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 114908697059465) (lf 783712100559470620) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124061) (lf 860290894329774122) (lf 4094124061) (lf 4094124061)) (node (lf 7584211023) (lf 1098999267706437724) (lf 7584211023) (lf 7584211023)) (lf 3309929)) (node (node (lf 14698373275) (lf 9298239969427482083368) (lf 14698373275) (lf 14698373275)) (node (lf 43435743043599) (lf 7231871349203642138632) (lf 43435743043599) (lf 43435743043599)) (lf 16712130775) (lf 1008913529384468508)) (node (node (lf 1876137) (lf 131948912214068) (lf 1876137) (lf 1876137)) (node (lf 1835222) (lf 1098979473544347660) (lf 1835222) (lf 1835222)) (lf 1007727) (lf 783705503086870544))) (node (node (node (lf 1138699) (lf 1116978477548142616) (lf 1138699) (lf 1138699)) (node (lf 133053390700723) (lf 9298240000213807661152) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443547845) (lf 1098969576328986662) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 14161191059) (lf 1080949679992504348) (lf 14161191059) (lf 14161191059)) (node (lf 1564847) (lf 108864470450246) (lf 1564847) (lf 1564847)) (node (lf 7584194641) (lf 8707800054874742849596) (lf 7584194641) (lf 7584194641)) (lf 3449251)) (node (node (lf 88521223348365) (lf 8855274920576303972398) (lf 88521223348365) (lf 88521223348365)) (node (lf 53331750412361) (lf 990893082218823688) (lf 53331750412361) (lf 53331750412361)) (lf 141303956283577) (lf 1080971124630487086)) (node (node (lf 1035923583082487942) (lf 131953610063926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9224371956933029609626) (lf 747678908983590932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067577) (lf 702640712344371216))))) (node (node (node (node (node (lf 90119) (lf 756683905725431824) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 8855446061760190873654) (lf 7046766631) (lf 7046766631)) (node (lf 53332555816989) (lf 846777894948012052) (lf 53332555816989) (lf 53332555816989)) (lf 1056889)) (node (node (lf 10403029131) (lf 95662343831576) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 860278797419986952) (lf 64325524299827) (lf 64325524299827)) (node (lf 7047274535) (lf 7305793452179133595690) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 14161436819) (lf 8855274910680699322396) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 12819300456) (lf 680003) (lf 680003)) (node (lf 1153054011731837136) (lf 9003002003250161090620) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3375485)) (node (node (lf 121506572181645) (lf 113261375242286) (lf 121506572181645) (lf 121506572181645)) (node (lf 62128917192777) (lf 7305757404690416893960) (lf 62128917192777) (lf 62128917192777)) (lf 8389615707) (lf 113262784528436))) (node (node (node (lf 1409359877) (lf 819734300642934800) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 9298167921729048674362) (lf 12550758539) (lf 12550758539)) (node (lf 138553297944732) (lf 9002857866071852417044) (lf 138553297944732) (lf 138553297944732)) (lf 3178761)) (node (node (lf 9731940485) (lf 1008908577555300376) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651925158) (lf 860290892316508172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108807751456828358694338600) (lf 103366441893948) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293515)) (node (node (lf 1677910023) (lf 9150666010240467468316) (lf 1677910023) (lf 1677910023)) (node (lf 98531217821732469624815622) (lf 1098993770618060882) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846315731) (lf 9003002007648207601732) (lf 16846315731) (lf 16846315731)) (lf 107212047974416)) (node (node (lf 1564833) (lf 9298276001523035996206) (lf 1564833) (lf 1564833)) (node (lf 133605361377491) (lf 9002902895471056437256) (lf 133605361377491) (lf 133605361377491)) (lf 68727329366077) (lf 119859854393416))) (node (node (node (lf 2617319431) (lf 9664266256) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 123159127523406) (lf 131403384971431) (lf 131403384971431)) (node (lf 17248821469) (lf 8707800032884510294036) (lf 17248821469) (lf 17248821469)) (lf 3473689)) (node (node (lf 7600842263877932630150) (lf 131948912214040) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393267) (lf 860285396503117862) (lf 138001394393267) (lf 138001394393267)) (node (lf 1639371844329750628) (lf 945866984770912330) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3440993)) (node (node (lf 3959660571) (lf 11274977320) (lf 3959660571) (lf 3959660571)) (node (lf 57729259970569) (lf 828743704423596040) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355885498596) (lf 9003002015344788996178) (lf 136355885498596) (lf 136355885498596)) (lf 119859854393368)) (node (node (lf 6509830169) (lf 13825065012) (lf 6509830169) (lf 6509830169)) (node (lf 64327672045589) (lf 666609717644263436) (lf 64327672045589) (lf 64327672045589)) (lf 139104664527037) (lf 123158389325908))) (node (node (node (lf 40133852274697) (lf 8855401004873196158992) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369155862459121680) (lf 136354475212896) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 1925315) (lf 7231970444888118886438) (lf 1925315) (lf 1925315)) (lf 3326251)) (node (node (lf 936828446616682632) (lf 7600842270470639566876) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074909) (lf 1062954526829281322) (lf 4094074909) (lf 4094074909)) (node (lf 16175194319) (lf 7674728343549600366652) (lf 16175194319) (lf 16175194319)) (lf 3342701)) (node (node (lf 33537050976269) (lf 95663149187118) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912858300559) (lf 8707610875103090622472) (lf 114912858300559) (lf 114912858300559)) (lf 16577781943) (lf 1008913530189774888)) (node (node (lf 88859811084653856798556166) (lf 1135039055815114804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1794139) (lf 8117450174931155845132) (lf 1794139) (lf 1794139)) (lf 2105591) (lf 1008885487810838544)))) (node (node (node (node (lf 1138821) (lf 9297915697060171284496) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 1008908577555415098) (lf 11342766217) (lf 11342766217)) (node (lf 68725987057749) (lf 990893083024130068) (lf 68725987057749) (lf 68725987057749)) (lf 17249050873)) (node (node (lf 11476885643) (lf 1116988373152940056) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460931489842) (lf 860290892048072712) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 16577781959) (lf 7748569353144496685098) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 29138736029701) (lf 1080949679992668188) (lf 29138736029701) (lf 29138736029701)) (node (lf 1728707) (lf 945860937725395004) (lf 1728707) (lf 1728707)) (node (lf 140753663541456) (lf 7748524331441874059332) (lf 140753663541456) (lf 140753663541456)) (lf 3359103)) (node (node (lf 8117414157133615939732) (lf 123156980039726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 132506252353743) (lf 8707709954294892953608) (lf 132506252353743) (lf 132506252353743)) (lf 16980599019) (lf 878304194132918326))) (node (node (node (lf 4630683653) (lf 79170474770448) (lf 4630683653) (lf 4630683653)) (node (lf 1548459) (lf 688200) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 8117450179329202356244) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 1171471) (lf 5637734424) (lf 1171471) (lf 1171471)) (node (lf 136901614297257) (lf 1062954524816015372) (lf 136901614297257) (lf 136901614297257)) (node (lf 7181262891) (lf 936856486981271620) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 12282159251) (lf 95668786282536) (lf 12282159251) (lf 12282159251)) (node (lf 1035945575865442498) (lf 134153237332072) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007157) (lf 936857581124190278) (lf 2007157) (lf 2007157)) (lf 963877532305375248)) (node (node (lf 1564827) (lf 1080963973643681844) (lf 1564827) (lf 1564827)) (node (lf 981902380672499858) (lf 8707800026287440527368) (lf 981902380672499858) (lf 981902380672499858)) (lf 114852675792889672658419772) (lf 13826023502))) (node (node (node (lf 10134560903) (lf 1134986279256653840) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 14630469716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876645) (lf 9002956945263654748180) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 1140957193) (lf 1080981565829988376) (lf 1140957193) (lf 1140957193)) (node (lf 7010609527555859234970) (lf 909832139229970470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175177963) (lf 1098989372101787722) (lf 16175177963) (lf 16175177963)) (lf 3539297)) (node (node (lf 10537361547) (lf 131952670539816) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519691862294538) (lf 7748299118475156291592) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8121147507) (lf 783712100156727324)) (node (node (lf 10805813393) (lf 15033172020) (lf 10805813393) (lf 10805813393)) (node (lf 12618104422856248573974) (lf 846777894411141132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445872513899808129212) (lf 1008923977362178134))) (node (node (node (lf 92918464454791) (lf 9150666003643397701648) (lf 92918464454791) (lf 92918464454791)) (node (lf 63225878437907) (lf 138555109113976) (lf 63225878437907) (lf 63225878437907)) (node (lf 7047258181) (lf 7748515307749944885286) (lf 7047258181) (lf 7047258181)) (lf 3391797)) (node (node (lf 1204243) (lf 9297942725255005323292) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 882810542271004722) (lf 12685107357) (lf 12685107357)) (node (lf 16040911055) (lf 7674737350748855124028) (lf 16040911055) (lf 16040911055)) (lf 3482023)) (node (node (lf 85835946946058649289785356) (lf 100067235512366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 131405532684431) (lf 765686710423339016) (lf 131405532684431) (lf 131405532684431)) (lf 1693419988264583272) (lf 878304193596047406)) (node (node (lf 96218610196615) (lf 12214403126) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510733439179) (lf 891789699013197836) (lf 121510733439179) (lf 121510733439179)) (lf 2056431) (lf 6420169578360718196752)))) (node (node (node (node (lf 1204359) (lf 783705504831881232) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 12839492372788973043740) (lf 7231970434992514236436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249018081)) (node (node (lf 9887580933094851559428) (lf 113254932578328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 990896930509520904) (lf 1499191) (lf 1499191)) (node (lf 66527500738633) (lf 990893085037396018) (lf 66527500738633) (lf 66527500738633)) (lf 3260741)) (node (node (lf 85771907383428) (lf 119857237147676) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115941660810297348) (lf 1098983325056270396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852679219) (lf 7748569367438147846212) (lf 7852679219) (lf 7852679219)) (lf 3506559)) (node (node (lf 270359) (lf 1080959575597416494) (lf 270359) (lf 270359)) (node (lf 131956429430990) (lf 7748515291257270468616) (lf 131956429430990) (lf 131956429430990)) (lf 16846315707) (lf 1116999922186387510))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (node (lf 1548429) (lf 16643981384) (lf 1548429) (lf 1548429)) (node (lf 1827031) (lf 7748524305053594992660) (lf 1827031) (lf 1827031)) (lf 3440913)) (node (node (lf 9731956875) (lf 14630469656) (lf 9731956875) (lf 9731956875)) (node (lf 16644513960) (lf 801722103908155412) (lf 16644513960) (lf 16644513960)) (node (lf 15906726059) (lf 1062957276547874884) (lf 15906726059) (lf 15906726059)) (lf 3424599)) (node (node (lf 14429905047) (lf 1080956277062271016) (lf 14429905047) (lf 14429905047)) (node (lf 44535120453701) (lf 828739306377019400) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727329169461) (lf 8707809067571555745862) (lf 68727329169461) (lf 68727329169461)) (lf 1135014318145765392)) (node (node (lf 8191210140627507527822) (lf 1008908577555300404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132995625029) (lf 9002956938666584981512) (lf 51132995625029) (lf 51132995625029)) (lf 139105067245805) (lf 15033983072))) (node (node (node (lf 13355835527) (lf 119856431841296) (lf 13355835527) (lf 13355835527)) (node (lf 7583686697) (lf 16912449620) (lf 7583686697) (lf 7583686697)) (node (lf 1892581) (lf 1098959680724336660) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 82209907356971112272592904) (lf 1117024657037197336) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227823600260169882) (lf 1098983323579875366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980484325) (lf 1098993770148298834) (lf 16980484325) (lf 16980484325)) (lf 3178857)) (node (node (lf 14698111123) (lf 8855446054063609479208) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173196812426) (lf 6272640657369000624136) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7986667575) (lf 107212853280796)) (node (node (lf 352291) (lf 1008919572671742004) (lf 352291) (lf 352291)) (node (lf 14430036119) (lf 990893082487259148) (lf 14430036119) (lf 14430036119)) (lf 1056887) (lf 1080987068958376032))) (node (node (node (lf 92368171745412) (lf 10469212184) (lf 92368171745412) (lf 92368171745412)) (node (lf 133602945163411) (lf 1117024657037197396) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443613413) (lf 9002956955159259398182) (lf 16443613413) (lf 16443613413)) (lf 3408183)) (node (node (lf 10134659219) (lf 10469408796) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198940) (lf 105015978426428) (lf 138551150198940) (lf 138551150198940)) (node (lf 1974385) (lf 8117477222917199183932) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 86322065875085) (lf 837765193840148526) (lf 86322065875085) (lf 86322065875085)) (node (lf 8781650092566125265038) (lf 891813890416492552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775554745) (lf 107214061338670)) (node (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224371956933029675210) (lf 6936723450620822208532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958111) (lf 702640711539064848)))) (node (node (node (node (lf 1597587) (lf 8264925050528321617936) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 8265069188806141919290) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 139103322218653) (lf 7748479269057321205780) (lf 139103322218653) (lf 139103322218653)) (lf 3187075)) (node (node (lf 1206980094371930116) (lf 138546787024920) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1396180759362191382) (lf 860268902083624972) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 62129453998121) (lf 909830491170488380) (lf 62129453998121) (lf 62129453998121)) (lf 3211591)) (node (node (lf 85771907383428) (lf 138548935098396) (lf 85771907383428) (lf 85771907383428)) (node (lf 125357547602052) (lf 1062957277017636932) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443662547) (lf 8117513256112264724548) (lf 16443662547) (lf 16443662547)) (lf 878294295977984016)) (node (node (lf 10551960966120767406094) (lf 9150593962542034059310) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 131956429430928) (lf 7453376393276635529224) (lf 131956429430928) (lf 131956429430928)) (lf 9298289549712696230074) (lf 1597512))) (node (node (node (lf 1220741) (lf 837748700360425488) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 1008923970718318664) (lf 1433647) (lf 1433647)) (node (lf 12987084341976450695200) (lf 7748542319452104507412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326229)) (node (node (lf 11745222795) (lf 16912449560) (lf 11745222795) (lf 11745222795)) (node (lf 11585104750433446281258) (lf 105013293416468) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16846250155) (lf 990900782021443654) (lf 16846250155) (lf 16846250155)) (lf 3277149)) (node (node (lf 1261021641035644936) (lf 8264979106917989695528) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 44535120453641) (lf 8117197971152999383048) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104933028069) (lf 1098989367538286666) (lf 139104933028069) (lf 139104933028069)) (lf 13086818328)) (node (node (lf 270365) (lf 113254932742196) (lf 270365) (lf 270365)) (node (lf 46734814781461) (lf 9003074032256896827400) (lf 46734814781461) (lf 46734814781461)) (lf 141304224719085) (lf 113262784577614))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 335889) (lf 123159932829786) (lf 335889) (lf 335889)) (node (lf 1925351) (lf 846777896155971622) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 114908697043081) (lf 6715398554930970476572) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107771) (lf 882810541734133802) (lf 8389107771) (lf 8389107771)) (node (lf 7584210991) (lf 129754720993384) (lf 7584210991) (lf 7584210991)) (lf 3178861)) (node (node (lf 8043618171440365453450) (lf 819750793317351470) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 100949364644900102929465358) (lf 7453232278088559411208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712130743) (lf 878297596123529256)) (node (node (lf 1876101) (lf 138546787287092) (lf 1876101) (lf 1876101)) (node (lf 16644833494) (lf 7231970430594467725324) (lf 16644833494) (lf 16644833494)) (lf 1007711) (lf 79168327057424))) (node (node (node (lf 2885787659) (lf 11274616856) (lf 2885787659) (lf 2885787659)) (node (lf 133053122240658) (lf 9298276037806919712880) (lf 133053122240658) (lf 133053122240658)) (node (lf 2007269) (lf 846777896424407082) (lf 2007269) (lf 2007269)) (lf 3391803)) (node (node (lf 12013723795) (lf 1134992876326256668) (lf 12013723795) (lf 12013723795)) (node (lf 175930450870304) (lf 111063493705802) (lf 175930450870304) (lf 175930450870304)) (node (lf 7584161873) (lf 9002947960054632546364) (lf 7584161873) (lf 7584161873)) (lf 3506553)) (node (node (lf 103914654638229) (lf 9297996778346138517550) (lf 103914654638229) (lf 103914654638229)) (node (lf 62127843434569) (lf 101164197412872) (lf 62127843434569) (lf 62127843434569)) (lf 16712114361) (lf 1135014320159031342)) (node (node (lf 1035927981128999046) (lf 136351656640566) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 9224371956382669815962) (lf 9002758786880050085908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067553) (lf 8855139796094808195088))))) (node (node (node (node (node (lf 155659) (lf 756683907067609104) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 9150666024534118629430) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725718605909) (lf 882806691967041556) (lf 68725718605909) (lf 68725718605909)) (lf 8657969249)) (node (node (lf 11476770955) (lf 11677319192) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 860280996443275272) (lf 64324987412501) (lf 64324987412501)) (node (lf 6912794663) (lf 7674728333653995716650) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 1220629) (lf 9297996768450533867548) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 129755191378028) (lf 1614019) (lf 1614019)) (node (lf 140753663541484) (lf 1062952873401057340) (lf 140753663541484) (lf 140753663541484)) (lf 3391869)) (node (node (lf 121508719730837) (lf 11677630510) (lf 121508719730837) (lf 121508719730837)) (node (lf 53331750363153) (lf 7674692286165279014920) (lf 53331750363153) (lf 53331750363153)) (lf 8389615675) (lf 117660831105076))) (node (node (node (lf 4630585349) (lf 837748699420852240) (lf 4630585349) (lf 4630585349)) (node (lf 15772115115) (lf 9150666026733141884986) (lf 15772115115) (lf 15772115115)) (node (lf 138553499295900) (lf 7305793440084505690132) (lf 138553499295900) (lf 138553499295900)) (lf 3227913)) (node (node (lf 10537279629) (lf 1080966172666970136) (lf 10537279629) (lf 10537279629)) (node (lf 9076653869361651925142) (lf 882810539720867852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925227) (lf 1062952878501363772) (lf 1925227) (lf 1925227)) (lf 3359055)) (node (node (lf 3691192343) (lf 9298239962830412316700) (lf 3691192343) (lf 3691192343)) (node (lf 127008023109831) (lf 120959097700444) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315699) (lf 1062957271447568452) (lf 16846315699) (lf 16846315699)) (lf 13087408144)) (node (node (lf 1826977) (lf 837769590141796404) (lf 1826977) (lf 1826977)) (node (lf 133605092909203) (lf 909801898499457032) (lf 133605092909203) (lf 133605092909203)) (lf 68727329235005) (lf 123158389325896))) (node (node (node (lf 4764803079) (lf 79170474934288) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 131955220676686) (lf 131403384938639) (lf 131403384938639)) (node (lf 17248821457) (lf 9002947938064399990804) (lf 17248821457) (lf 17248821457)) (lf 3490073)) (node (node (lf 1187857) (lf 136347495596056) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 105015709843494) (lf 102816351084699) (lf 102816351084699)) (node (lf 1639378441600868458) (lf 990902981044699210) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3473761)) (node (node (lf 6107144219) (lf 117659019165736) (lf 6107144219) (lf 6107144219)) (node (lf 57729796874249) (lf 6936642379230459625480) (lf 57729796874249) (lf 57729796874249)) (node (lf 138554908754148) (lf 1098993765584797778) (lf 138554908754148) (lf 138554908754148)) (lf 123158389325848)) (node (node (lf 270353) (lf 688180) (lf 270353) (lf 270353)) (node (lf 64327135043605) (lf 9002677717688710758412) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345131228) (lf 131954482479188))) (node (node (node (lf 40134926016521) (lf 9298122862643030704144) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (node (lf 1990851) (lf 8117414160427787976742) (lf 1990851) (lf 1990851)) (lf 3211569)) (node (node (lf 936836693155233932) (lf 783712102706954268) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8389107765) (lf 1098983323848310826) (lf 8389107765) (lf 8389107765)) (node (lf 16175194287) (lf 8117450201319434911804) (lf 16175194287) (lf 16175194287)) (lf 3285391)) (node (node (lf 51129237020685) (lf 1008901980485484590) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405666967751) (lf 9002758780282980319240) (lf 131405666967751) (lf 131405666967751)) (lf 16577650871) (lf 1080971124227833896)) (node (node (lf 88859811120682653817520134) (lf 102266795671606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133398278219) (lf 882782499758440460) (lf 51133398278219) (lf 51133398278219)) (lf 2105583) (lf 1080943082922508304)))) (node (node (node (node (lf 1204357) (lf 783705503489703952) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 1080966172667084858) (lf 101716168335497) (lf 101716168335497)) (node (lf 53332555767837) (lf 101165002719252) (lf 53332555767837) (lf 53332555767837)) (lf 17249050865)) (node (node (lf 13624500363) (lf 1135002771930857496) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950764785684) (lf 882810539452432392) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16577781927) (lf 9002947950159027896362) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 46732801155093) (lf 113260167282716) (lf 46732801155093) (lf 46732801155093)) (node (lf 1613893) (lf 990896933999181884) (lf 1613893) (lf 1613893)) (node (lf 140753663525072) (lf 8117459212916736180292) (lf 140753663525072) (lf 140753663525072)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 131953073193006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 123709085573265) (lf 7305793433487435923464) (lf 123709085573265) (lf 123709085573265)) (lf 16980599003) (lf 13087719478))) (node (node (node (lf 9463472261) (lf 1080943082922737680) (lf 9463472261) (lf 9463472261)) (node (lf 1400973) (lf 14630469704) (lf 1400973) (lf 1400973)) (node (lf 778319) (lf 882786897804951572) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 3154255887) (lf 123151745351704) (lf 3154255887) (lf 3154255887)) (node (lf 12416630952) (lf 1098983321835044876) (lf 12416630952) (lf 12416630952)) (node (lf 16040960235) (lf 945863686236028996) (lf 16040960235) (lf 16040960235)) (lf 3490127)) (node (node (lf 14429642899) (lf 8855220874082240544808) (lf 14429642899) (lf 14429642899)) (node (lf 963883583311200390) (lf 1099008064269221996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727597867093) (lf 9002947965552190685254) (lf 68727597867093) (lf 68727597867093)) (lf 981891930814890000)) (node (node (lf 1237135) (lf 1135007169977434164) (lf 1237135) (lf 1237135)) (node (lf 1089988771729391762) (lf 9002947931467330224136) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 114852675792889672658288700) (lf 1597524))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 15033172052) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 876647) (lf 990873288862040084) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 44531361882121) (lf 1080983764853276696) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150620029098) (lf 990896932522786854) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980484331) (lf 114361558171728) (lf 16980484331) (lf 16980484331)) (lf 3162467)) (node (node (lf 12550643867) (lf 136350717116456) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173398212802) (lf 8117233999950018412552) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8121147495) (lf 783712101566103580)) (node (node (lf 15100813469) (lf 16107044916) (lf 15100813469) (lf 15100813469)) (node (lf 14430134471) (lf 882806691430170636) (lf 14430134471) (lf 14430134471)) (lf 9335178535360133824700) (lf 1080981571400237142))) (node (node (node (lf 92918464454789) (lf 9298239956233342550032) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031319405306755432466) (lf 9150666037728258162766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852630117) (lf 882796793409601574) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 3422724115) (lf 819740897712701468) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 990896933328093234) (lf 16980091067) (lf 16980091067)) (node (lf 16040911023) (lf 7748524327043827548220) (lf 16040911023) (lf 16040911023)) (lf 3178869)) (node (node (lf 85837127663781805736280084) (lf 8855256906177794457646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8781650092566125297862) (lf 801715507442368520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1693423836756623464) (lf 107214061240366)) (node (node (lf 127005338443943) (lf 1008906378532159542) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510733439131) (lf 9002956940865608237068) (lf 121510733439131) (lf 121510733439131)) (lf 2056383) (lf 702640710196887568)))) (node (node (node (node (lf 1597575) (lf 95667175669776) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 131953878499386) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 139103322218715) (lf 7305757411287486660628) (lf 139103322218715) (lf 139103322218715)) (lf 17248952545)) (node (node (lf 1206973497100812292) (lf 5637570584) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1396146124410372118) (lf 105012488110088) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 57731139051561) (lf 9002947954557074407474) (lf 57731139051561) (lf 57731139051561)) (lf 3293509)) (node (node (lf 85771907383428) (lf 123155772080156) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953940565910645915652) (lf 909834889686761540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 936856481612562500) (lf 7718199347) (lf 7718199347)) (lf 3539327)) (node (node (lf 221207) (lf 1135002771931168814) (lf 221207) (lf 221207)) (node (lf 123159329751184) (lf 8117450172732132589576) (lf 123159329751184) (lf 123159329751184)) (lf 16846250203) (lf 1135014320695902262))) (node (node (node (lf 10000375941) (lf 819734302656217104) (lf 10000375941) (lf 10000375941)) (node (lf 1941693) (lf 16912449608) (lf 1941693) (lf 1941693)) (node (lf 1827023) (lf 8117459186528457113620) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 9731956871) (lf 15033171992) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 105015709696020) (lf 1531963) (lf 1531963)) (node (lf 16040943819) (lf 1098986073566904388) (lf 16040943819) (lf 16040943819)) (lf 3490135)) (node (node (lf 963870385950048390) (lf 100066832859176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 6936606350433440595976) (lf 57729259987013) (lf 57729259987013)) (node (lf 112434676557187077582389332) (lf 9002956972751445442630) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212852920344)) (node (node (lf 1318945) (lf 1080966172666970164) (lf 1318945) (lf 1318945)) (node (lf 64327672045651) (lf 990866691792273416) (lf 64327672045651) (lf 64327672045651)) (lf 139105067245757) (lf 16107724912))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 385041) (lf 123159664394326) (lf 385041) (lf 385041)) (node (lf 1925349) (lf 9003074038853966594068) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 79724190736521) (lf 1135039055815114776) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 860285396771553322) (lf 1548349) (lf 1548349)) (node (lf 1135039063399416036) (lf 120958627938396) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211625)) (node (node (lf 12550627467) (lf 9150593959243499175976) (lf 12550627467) (lf 12550627467)) (node (lf 1695823) (lf 828753600028393480) (lf 1695823) (lf 1695823)) (lf 16712130803) (lf 13087506460)) (node (node (lf 417827) (lf 1080977167783411764) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 101164465848332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056863) (lf 1135030264486920288))) (node (node (node (lf 92368641532038) (lf 1008892084880637976) (lf 92368641532038) (lf 92368641532038)) (node (lf 133603213598867) (lf 1135039055815114836) (lf 133603213598867) (lf 133603213598867)) (node (lf 15906676933) (lf 990883184466690086) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 10403094675) (lf 85767544537116) (lf 10403094675) (lf 10403094675)) (node (lf 1564859) (lf 103366441820220) (lf 1564859) (lf 1564859)) (node (lf 62129722695761) (lf 8117504244514963456060) (lf 62129722695761) (lf 62129722695761)) (lf 3375481)) (node (node (lf 103914386186389) (lf 7896044228741662457902) (lf 103914386186389) (lf 103914386186389)) (node (lf 8781650092016033906830) (lf 936849886690279432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130745) (lf 963877534318641198)) (node (node (lf 819750800968704134) (lf 119858981978166) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8191345281055680184474) (lf 7231871355800711905300) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958079) (lf 85771570872336)))) (node (node (node (node (lf 873778601320824964) (lf 8855220860888101011472) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12550791339) (lf 9298086856935755857978) (lf 12550791339) (lf 12550791339)) (node (lf 138553499295962) (lf 8117414150532183326740) (lf 138553499295962) (lf 138553499295962)) (lf 3219847)) (node (node (lf 9731940491) (lf 12214255640) (lf 9731940491) (lf 9731940491)) (node (lf 101717107957927) (lf 860278797688422412) (lf 101717107957927) (lf 101717107957927)) (node (lf 66527500509225) (lf 936852088934760508) (lf 66527500509225) (lf 66527500509225)) (lf 3342663)) (node (node (lf 10470203524) (lf 1080949679992766492) (lf 10470203524) (lf 10470203524)) (node (lf 1630279) (lf 1098986074036666436) (lf 1630279) (lf 1630279)) (node (lf 16443662515) (lf 945863680867319876) (lf 16443662515) (lf 16443662515)) (lf 878297594512916496)) (node (node (lf 1319067) (lf 9298167915131978907694) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 7674737322161552801800) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 113262784528456))) (node (node (node (lf 13221666949) (lf 102264245534736) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1135030259721961544) (lf 3154468903) (lf 3154468903)) (node (lf 106390194929471084095471648) (lf 9002920916466635718676) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3375385)) (node (node (lf 11745222791) (lf 1008919572671741976) (lf 11745222791) (lf 11745222791)) (node (lf 11585104750433446281242) (lf 1062954525352886292) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15772246187) (lf 108864000032838) (lf 15772246187) (lf 15772246187)) (lf 3318163)) (node (node (lf 1261025489527685128) (lf 11274879016) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 57729259986953) (lf 630578721601978376) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135043461982863588) (lf 945870277937086544) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1597464)) (node (node (lf 6509830173) (lf 5637734452) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158293) (lf 6936642381429482881036) (lf 64327135158293) (lf 64327135158293)) (lf 141304224653533) (lf 1080977173353726030))) (node (node (node (lf 1122313) (lf 1080943082922999824) (lf 1122313) (lf 1122313)) (node (lf 925737) (lf 131956025983066) (lf 925737) (lf 925737)) (node (lf 1990887) (lf 936849888703545382) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 114909770817677) (lf 6862972507520915324956) (lf 114909770817677) (lf 114909770817677)) (node (lf 33539064504349) (lf 945860936517435434) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449731119) (lf 134152767570024) (lf 7449731119) (lf 7449731119)) (lf 3195245)) (node (node (lf 1286173) (lf 837765192095268910) (lf 1286173) (lf 1286173)) (node (lf 100949364644900102929432590) (lf 7748380183268449107976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880279) (lf 107213658587176)) (node (node (lf 15302197380) (lf 1080981565829988404) (lf 15302197380) (lf 15302197380)) (node (lf 2031830) (lf 846753702739410956) (lf 2031830) (lf 2031830)) (lf 974959) (lf 9663873040))) (node (node (node (lf 5033271307) (lf 95661001654296) (lf 5033271307) (lf 5033271307)) (node (lf 133053390676114) (lf 860264503768612872) (lf 133053390676114) (lf 133053390676114)) (node (lf 1876165) (lf 101166479114282) (lf 1876165) (lf 1876165)) (lf 3506491)) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 114362028589136) (lf 565315) (lf 565315)) (node (lf 111225898279995991999184976) (lf 8117513251714218213436) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539321)) (node (node (lf 121506840682645) (lf 11677532206) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535523123217) (lf 1062950676256882696) (lf 44535523123217) (lf 44535523123217)) (lf 17249018041) (lf 107214597963828)) (node (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1810525) (lf 6936741465019331723284) (lf 1810525) (lf 1810525)) (lf 1056893) (lf 9150287701274697891856))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 92368640737296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 9298239977124063477814) (lf 7046766601) (lf 7046766601)) (node (lf 51133398294557) (lf 936849887495585812) (lf 51133398294557) (lf 51133398294557)) (lf 1056881)) (node (node (lf 13624254603) (lf 1008901980485435416) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299797) (lf 860285394489851912) (lf 64325524299797) (lf 64325524299797)) (node (lf 16040911047) (lf 882798992432857130) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 29139004497941) (lf 10469572636) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630403) (lf 134153237889140) (lf 1630403) (lf 1630403)) (node (lf 132507124990160) (lf 1098981670956892220) (lf 132507124990160) (lf 132507124990160)) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 117659421818926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 62127843385361) (lf 8117414143935113560072) (lf 62127843385361) (lf 62127843385361)) (lf 8255135803) (lf 123158389325876))) (node (node (node (lf 1409392645) (lf 79169669464080) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 9298239979323086733370) (lf 102816082649227) (lf 102816082649227)) (node (lf 794719) (lf 7674728321559367811092) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 10537246853) (lf 589848) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651826838) (lf 945860934504169484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315742795) (lf 1098981675520393276) (lf 7315742795) (lf 7315742795)) (lf 3408207)) (node (node (lf 5838675991) (lf 783718697629237288) (lf 5838675991) (lf 5838675991)) (node (lf 118211393151111) (lf 1098999268176199772) (lf 118211393151111) (lf 118211393151111)) (node (lf 16309182643) (lf 1098986069003403332) (lf 16309182643) (lf 16309182643)) (lf 927848735286345744)) (node (node (lf 1269911) (lf 12214255668) (lf 1269911) (lf 1269911)) (node (lf 133605361344659) (lf 9002920909869565952008) (lf 133605361344659) (lf 133605361344659)) (lf 68726792364093) (lf 131954482479176))) (node (node (node (lf 4765048839) (lf 1008885487811231760) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 138552290541646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206689) (lf 8117513229723985657876) (lf 15101206689) (lf 15101206689)) (lf 3375389)) (node (node (lf 1140973581) (lf 138546787287064) (lf 1140973581) (lf 1140973581)) (node (lf 138001260109995) (lf 860290894061338662) (lf 138001260109995) (lf 138001260109995)) (node (lf 1639378441399517284) (lf 111063023288394) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490145)) (node (node (lf 6107389979) (lf 119858042454056) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 7231790284410349322248) (lf 1663051) (lf 1663051)) (node (lf 138555110105316) (lf 1098999263142936668) (lf 138555110105316) (lf 138555110105316)) (lf 131954482479128)) (node (node (lf 6509830161) (lf 14362001460) (lf 6509830161) (lf 6509830161)) (node (lf 1761367) (lf 828753600296828940) (lf 1761367) (lf 1761367)) (lf 9445872513900345131196) (lf 138551552344148))) (node (node (node (lf 40134926082057) (lf 9298140877041540218896) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 136355548954736) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089999768121016514) (lf 846767996390572070) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3244337)) (node (node (lf 936836693155233928) (lf 8855220867485170778140) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8389107741) (lf 105015709941810) (lf 8389107741) (lf 8389107741)) (node (lf 16040943823) (lf 882808888037507132) (lf 16040943823) (lf 16040943823)) (lf 3441009)) (node (node (lf 51131384569877) (lf 1080959575597154350) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912858267791) (lf 7231889363602151653384) (lf 114912858267791) (lf 114912858267791)) (lf 2039929) (lf 107214061076526)) (node (node (lf 88859811120685952352403462) (lf 8264979114614571089974) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 67626206978123) (lf 9002893890470824935436) (lf 67626206978123) (lf 67626206978123)) (lf 2105535) (lf 1116971880478343184)))) (node (node (node (node (lf 1597573) (lf 6715398548333900709904) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 12482936890) (lf 12416524425) (lf 12416524425)) (node (lf 68725987057693) (lf 1062950677062189076) (lf 68725987057693) (lf 68725987057693)) (lf 17249050849)) (node (node (lf 7453250302387237781643) (lf 102258474123288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1387172460461703188) (lf 891817738707189768) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15503777959) (lf 9002956957358282653738) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 46732801187861) (lf 10469670940) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940565910847266882) (lf 105015977771068) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990771) (lf 891820485338775620) (lf 1990771) (lf 1990771)) (lf 3408255)) (node (node (lf 8117414155484147122316) (lf 136351119769646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 132505178595473) (lf 7453367386077380771848) (lf 132505178595473) (lf 132505178595473)) (lf 16980598971) (lf 107214598209590))) (node (node (node (lf 10000343173) (lf 1134986279256490000) (lf 10000343173) (lf 10000343173)) (node (lf 1941675) (lf 15033172040) (lf 1941675) (lf 1941675)) (node (lf 1843423) (lf 9002893894868871446548) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 5301739535) (lf 131948912115736) (lf 5301739535) (lf 5301739535)) (node (lf 136351858475176) (lf 860278798225293332) (lf 136351858475176) (lf 136351858475176)) (node (lf 16846266603) (lf 990899682509815876) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 12282159239) (lf 11274715176) (lf 12282159239) (lf 12282159239)) (node (lf 1035941177349128326) (lf 5460866824533992112136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867061) (lf 8117513257211776352326) (lf 68727597867061) (lf 68727597867061)) (lf 1008913528579162128)) (node (node (lf 1564823) (lf 102259413696564) (lf 1564823) (lf 1564823)) (node (lf 1089990970752647314) (lf 8117513223126915891208) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 114852675792889672121417788) (lf 14362894422))) (node (node (node (lf 13355786375) (lf 9664364560) (lf 13355786375) (lf 13355786375)) (node (lf 385065) (lf 16107044948) (lf 385065) (lf 385065)) (node (lf 942187) (lf 9003001981259928535060) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 5435957261) (lf 1080987063388209176) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029082) (lf 105014501376038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175177957) (lf 1062963873617641552) (lf 16175177957) (lf 16175177957)) (lf 3309923)) (node (node (lf 14698127515) (lf 138549740404776) (lf 14698127515) (lf 14698127515)) (node (lf 981897982089117834) (lf 666607518621007880) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147479) (lf 878297595318222876)) (node (node (lf 15100813457) (lf 16643981364) (lf 15100813457) (lf 15100813457)) (node (lf 14430134423) (lf 909828289194442764) (lf 14430134423) (lf 14430134423)) (lf 9445872510601273245884) (lf 1135024766928781398))) (node (node (node (lf 756683911430455428) (lf 9298275985030361579536) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816619585683) (lf 9298239990318203011150) (lf 102816619585683) (lf 102816619585683)) (node (lf 7315693637) (lf 9002893904764476096550) (lf 7315693637) (lf 7315693637)) (lf 3522869)) (node (node (lf 5570207763) (lf 837755296490618908) (lf 5570207763) (lf 5570207763)) (node (lf 139100906021021) (lf 105015306682418) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040714415) (lf 8117459208518689669180) (lf 16040714415) (lf 16040714415)) (lf 3277173)) (node (node (lf 85837127663781805736280076) (lf 9297978763947629002798) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8191291231262545068174) (lf 846777894142705672) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1693423836756607080) (lf 13087653934)) (node (node (lf 100616656707719) (lf 1080963973643829302) (lf 100616656707719) (lf 100616656707719)) (node (lf 138003542139035) (lf 990868890815528972) (lf 138003542139035) (lf 138003542139035)) (lf 2023663) (lf 6715317483540607893520)))) (node (node (node (node (lf 1204363) (lf 783705505637187600) (lf 1204363) (lf 1204363)) (node (lf 10994736881380318601250) (lf 136351925076026) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123709890977949) (lf 7453331363877431509012) (lf 123709890977949) (lf 123709890977949)) (lf 1157563659344281824)) (node (node (lf 1206980094371930122) (lf 123151745187864) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1396180759362289702) (lf 1062954524547579912) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66528037642313) (lf 882808893406216252) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)) (node (node (lf 10470203538) (lf 131951865233436) (lf 10470203538) (lf 10470203538)) (node (lf 15302435010) (lf 945863686705791044) (lf 15302435010) (lf 15302435010)) (node (lf 16577896691) (lf 8707800059272789360708) (lf 16577896691) (lf 16577896691)) (lf 107212047581200)) (node (node (lf 221199) (lf 8855401021365870575662) (lf 221199) (lf 221199)) (node (lf 131955422773392) (lf 882780300735184904) (lf 131955422773392) (lf 131955422773392)) (lf 16846250171) (lf 107214866546746))) (node (node (node (lf 1155205) (lf 8855256889685120040976) (lf 1155205) (lf 1155205)) (node (lf 1941645) (lf 1080977167783411784) (lf 1941645) (lf 1941645)) (node (lf 1843297) (lf 891794097059708948) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 11745239183) (lf 16107044888) (lf 11745239183) (lf 11745239183)) (node (lf 33539064487979) (lf 860290892853379092) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943787) (lf 936857586492899398) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 10330320810210796666888) (lf 8264961092519480180776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 40136939708425) (lf 7231754255613330292744) (lf 40136939708425) (lf 40136939708425)) (node (lf 112434676543674628493180980) (lf 9003002008747719229510) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107213658325016)) (node (node (lf 2214830105) (lf 1135009369000722484) (lf 2214830105) (lf 2214830105)) (node (lf 51132995624981) (lf 1062924286098735112) (lf 51132995624981) (lf 51132995624981)) (lf 139105067180253) (lf 16644595832))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (node (lf 925743) (lf 131955757547606) (lf 925743) (lf 925743)) (node (lf 1990885) (lf 765703203097755686) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 114908697059469) (lf 92369446043676) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124085) (lf 105015709876266) (lf 4094124085) (lf 4094124085)) (node (lf 1957999) (lf 1062970470687408220) (lf 1957999) (lf 1957999)) (lf 3228009)) (node (node (lf 14698111115) (lf 9298167911833444024360) (lf 14698111115) (lf 14698111115)) (node (lf 44535523139655) (lf 6936723444023752441864) (lf 44535523139655) (lf 44535523139655)) (lf 16712130791) (lf 107212853379100)) (node (node (lf 1384581) (lf 1135020364117164084) (lf 1384581) (lf 1384581)) (node (lf 16711950551) (lf 1062950676525318156) (lf 16711950551) (lf 16711950551)) (lf 1007735) (lf 702640708586242064))) (node (node (node (lf 92368641532036) (lf 1080949679992307736) (lf 92368641532036) (lf 92368641532036)) (node (lf 102266796662930) (lf 9150666047623862812768) (lf 102266796662930) (lf 102266796662930)) (node (lf 1941733) (lf 1062940778773151782) (lf 1941733) (lf 1941733)) (lf 3522871)) (node (node (lf 12013707411) (lf 1008892084880834588) (lf 12013707411) (lf 12013707411)) (node (lf 1564855) (lf 107764958822468) (lf 1564855) (lf 1564855)) (node (lf 7584194665) (lf 936852083566051388) (lf 7584194665) (lf 7584194665)) (lf 3424633)) (node (node (lf 121506572230805) (lf 8264979110216524578862) (lf 121506572230805) (lf 121506572230805)) (node (lf 1712209) (lf 945857085945036808) (lf 1712209) (lf 1712209)) (lf 17249018101) (lf 1008913530592428078)) (node (node (lf 1035927981531660455) (lf 123157516910646) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 9224371956933029675162) (lf 7748380189865518874644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445859000902036996286) (lf 7600761199080276983824)))) (node (node (node (node (lf 1089541) (lf 9150368766067990708240) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 8265105217603160948794) (lf 11745452171) (lf 11745452171)) (node (lf 123160135155868) (lf 846758100785922068) (lf 123160135155868) (lf 123160135155868)) (lf 3293443)) (node (node (lf 10537246859) (lf 1008906378532012056) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957911) (lf 860280996711710732) (lf 101717107957911) (lf 101717107957911)) (node (lf 108807751488355205487820840) (lf 945859288189517884) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162443)) (node (node (lf 1237015) (lf 1116978477548601372) (lf 1237015) (lf 1237015)) (node (lf 47834058006599) (lf 108864469794886) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880275) (lf 9002956971651933814852) (lf 16577880275) (lf 16577880275)) (lf 107212047810576)) (node (node (lf 1319063) (lf 9150666020136072118318) (lf 1319063) (lf 1319063)) (node (lf 50033618231379) (lf 7748524298456525225992) (lf 50033618231379) (lf 50033618231379)) (lf 68727732084829) (lf 13086916680))) (node (node (node (lf 1613957) (lf 8855274904083629555728) (lf 1613957) (lf 1613957)) (node (lf 3154468879) (lf 1135039055815114824) (lf 3154468879) (lf 3154468879)) (node (lf 12987084341976450596896) (lf 7748569341049868779540) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3408153)) (node (node (lf 13892706439) (lf 1080977167783411736) (lf 13892706439) (lf 13892706439)) (node (lf 11585104750433446215706) (lf 1098983322371915796) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9224444023324234301610) (lf 1062958376059502662) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)) (node (node (lf 1261025489527668744) (lf 1080956277062434856) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 57729796874309) (lf 9002641686692668473352) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135043461982863588) (lf 1098992666073170000) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086916632)) (node (node (lf 2214797329) (lf 123151745351732) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045637) (lf 7231790286609372577804) (lf 64327672045637) (lf 64327672045637)) (lf 141304224522429) (lf 1135020368882270286))) (node (node (node (lf 40133852209157) (lf 1116971880478834704) (lf 40133852209157) (lf 40133852209157)) (node (lf 7583637521) (lf 138553095848026) (lf 7583637521) (lf 7583637521)) (node (lf 1892547) (lf 990893084232089638) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 114909770817673) (lf 783712101901647900) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723570860085) (lf 990896932791222314) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175194347) (lf 1099008063799459948) (lf 16175194347) (lf 16175194347)) (lf 3244397)) (node (node (lf 33537051025429) (lf 95662343880750) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912858300615) (lf 8117315064743311228936) (lf 114912858300615) (lf 114912858300615)) (lf 16577880247) (lf 927848736896958504)) (node (node (lf 1368103) (lf 1080987063388209204) (lf 1368103) (lf 1368103)) (node (lf 16644833494) (lf 7305793435686459179020) (lf 16644833494) (lf 16644833494)) (lf 14093889000144529899614) (lf 79170474541072))) (node (node (node (lf 5033517067) (lf 819750793317302296) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322962) (lf 860268901815189512) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1892455) (lf 7231970447087142141994) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 115461540216914) (lf 581699) (lf 581699)) (node (lf 132507192107217) (lf 990895279094595644) (lf 132507192107217) (lf 132507192107217)) (lf 3187075)) (node (node (lf 121506840682637) (lf 95663149350958) (lf 121506840682637) (lf 121506840682637)) (node (lf 62128917192783) (lf 1098979473275912200) (lf 62128917192783) (lf 62128917192783)) (lf 1153058410315284664) (lf 13086818356)) (node (node (lf 1384489) (lf 8855364996966898057270) (lf 1384489) (lf 1384489)) (node (lf 53332555817045) (lf 9002776801278559600660) (lf 53332555817045) (lf 53332555817045)) (lf 8658034801) (lf 9297861653864642740240))))))
set_option maxRecDepth 524288 in
private def p22943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e2338c70d0ce11b9637286ee8d771b9435d46678de6199a316c6f30c591996380866488a31bfc22846198dfe1862357c6ff0d5d177e38a85de8d9f1c3c2ef46cd8e26177a32ac7110bbd194e38585de88a31b3422846518d9e11420cdc65503351926329819a8c3f19440cd40078c3e001a30cc619000d0f2e0de8427087a1b043838649028605b438285850b5a1afc3868679050a0af21e4c42b07910e8621583ca86bb10b41ae434b86020d2a181c303074110ee213843a8873109c21c41578862055a635c1c918d510fe17a843e80670c1401941178862045a368c20b0da137d617a8df49bff0c2c6ff4dd9895637626d8c3091b61361e17e8d869b6b0c246da4319860a0c62264c2f90991388e01c8d789adf10646b7403d807a35fa124c2f904910dd621a837487e710c41f94317860a0c5a1a7c309069d0d36184834c86df10d41b7436d886a0db21b9c43506e50a8e17b82a2854f0bdc15342a985ee0aa21d4c30b07510b4e17a82d2859b0bd416642cb85ea0b2a1d8c30b07610eae18583aa86630c1c19843d588660f52152c2f705490cbe183832e86570c1c195432d860e0cb21a8c30906a10d4e1848352875f0c2c1d743fb88620fea1fbc43107ed0fd621883f487f310c41fc4449885e1122710c47b1b89362617b8d888d4300f43504e1f89ca142a70ec1391c371b0c320c6f90c8101be12380bd016e01ba1f6c3ed03651ad636486b48ceb1be433a4e1980a206ca70bc4e50a09385610e82ca9c2705340c34e0f83ea07dc004845303b931be34a86f097eb2fd4637415782ae045a704c0bd017600726dfc45f002a07e2635c4270c1210ea5fbc609081a04247048dbf1c1d0eb618583ac97eb2fd45fb83c518d52fd61de83b917e9384617c80b70991383e0dd82d9028605b2706c3bd1a3534761e283bd1a39193e345864e87d3051c2c3839f07d110fe2c782cc8637109c21f403380660c6a705c4e109be119a37bc6f90ded382621381bd081a10ea703c0a5031d38165c48b3d02c62d3a59dce051676059c0b48b2e96772d340b18b3a9c0b2d1459a8165170d380e6278d230776350a1d6c527075931ce30684d10b8d31be5fd8c73077631ba1d6c10307590b3e17a82ce8da300c4026806e8cc712a403d845104321b4433f86629c032d5c5a08163166137fe07c83ae9bfb003c00a806e9bf701340fd448d891a12242fb4df9843a0b326fbc30b01f20eb26fac58f059d369e3068da68db30c2c1d646278db21af43134df3805e01ca168c2f505a137c617a858f05a137be0a6818c9bdb106c1cd4deb8bf214bc2d64de983960294072424d85f209326f3c46b094508560e9807b042937961248de389da13a42334de183a601ec10d4313868611ac1894ddf84120a940fe40d1819e03445994ddd8076044a5e4c20704022f225b1cb6304062eda6ebc0291bad376e17a85190a3a0b326ecc1d300fe086a6ebc46f06291a5635e869488fb11f401f81dc9bab11ec29f46398d7a18e26e9c57b056518ee33f863a9ba3115422b859a9adb123c6b64dcf821e05b26e6c5fd05f5173e052809f0b9e014400e4dcb88da168c2634dc99b76182c2fb4db9839e36e26e3c07f043119a610f822106a503a637f866881c703a40d080e29b8b00ec0ee4dc3804a0c426e0c01d1ae209cc1524dbf8d8236f638386489b77162c2c484669b7302dc0734db7896a13c26dac08706a136ce2c684190b9536c604383529b5f0bc42e64dad8d0e1b1e36486c69b57161c0a382bc9b530bd42cb8da789be17da6d2c43105ea16642fb4319807a0c626d1c527020609ea0c8c51708ce155c2a1418f831e06740c84d9788a2365c2634da189ca14226cfc58f0bed367609c86b10e1a18f26cdc5a1098d36662288d978db61bfc3664d95894e130a6c9c4a9098536462d1844a9b1f0c442638d8d8d221b7e37986de9b17168c29b4d898aca04cc1524d8788e200ac1e283149b0b0ef407781108d3f1a7c37f862a8df7191436486fa9b03138c28444c989ca093208ec1250aa20a6c2b686710e1a1bd208bc58d07ed01de08e800d022d01d603b800900e913161848d808897132422584c48a1b1a8c08945078a0e17942864d83894e131a6c0c4bd011a0d42634cca5041231a2351c0f501e606ca32bc6a30cad092e17c824a9a9f10d427783748b9f05cc0bc809f036603cc6a745cd8b9a17842e74d4f815200740b981791a9d0dc621a83708d331bfc34f461b8c361a62351c6ff0da51a8618286a28cbb1bfc32e469b8d361a8236ac4810641187630e86d48d37187434d4d7f860a11f418c46218c4219826bec69f0dfe1b6a32cc7010cb11a8e23c831a848f0be412346218c421a8a6bdc6ff0cad35e618283189aef03e408d4d758d8a18d637586348143072c05081889ae704b4098801c9ae304bc095801c9adf16340a783f69adb01640fd4d6b8cf21c343814d6981ee09ea2a3c06b00da00722a0c54708ae15026b3c4fb09f2336a6b2c0f71ac7147413d4d61833e069c0c64d5f834206a40c64d538f620e7c3d747799aa61de412a87309abb03dc00e846504f9204613088109ab713e427d8d049aab35546ab8d59945e0e244214d5787060dec5214d5594c2215c1c28a309aa7095c130871c9aa31dbc12b87b49a9f01540d9481f84ae098440f4d4d806a046a6a5c1c905f5) (q (ReplayFast.packedGroup 6 0x5a447f4acb85ea170450c82e513612b2679386310dc618ac32e8ac705ee0bd475a8ac315922a741168ac1056e12a410b8de1159a169c5654de1830601da565c25708952b2656382f705ea3ad45618de115822b2c5648f2a95970bd417c84a5094e08a40468aca9e5700ec23d82f505f2151423082291e53005c08c4ac98b3a131c350846f1591378615b84a91bc13c9e01d847b04562b0411a8ad1095218c43718f27098611bc6bc8ac89e4f13dc567418185ea0be40ae8181153a026403c807b00fa2b04792cacb097a08a2791c2f70af60ac2790c1831a993c7e2e085409e3b13dc4b3825510593c6e47782db11f53c6619e8481008a0c8a6fbc3cd1bed257e4af825713813c5e2ce815d05e53c4e56382b715810abe78982ae9e2b146c6ff4f138bce0bdc2f882ad0afd3c4617b82ad15893c3e0188f0d88f60772785c2f505ee09e413b84571e1300340ee4f0785ee0be402681f48e230e3c3884f058b0a194a781c2e505b626ba780c2db0252154c13382991b9a3bfe3388680874b117419783a507a93bf630885049cdf14947374efb8aa2099c14b4ef98b0a16ba668c52f19a13bde22083949d5300747048ea89deb18540e7839108913bce125824d044207b42334e73816239ca778c5e30bde14126c7c5fb1b1d3bbe05980b500393bb61768df09dd7071c1c2831a8537154c094829a9dd319ec367416f85c205ba773c0fd003919de18d8ee50cee1b2a772c1250aa20a6a771c58509b2194a770c13307a93b7e2a785688203049476b40fd820203f40d94edd805e045276dc125024e27ca76cc00b002201ca76bc6011c9f070c7274ed583823b4e1728dcc9da30bd40a681b29d9f05341684ecd8bc2142a73fc0631cfd3b2e27780c106e53b260bd86a29d8f19ec3414e7d85de39f2741ca67070628ca6e7c14d1be91c5628e85428cd305142038dce8c970534741464989de369c060824d0cd207ac0f6833106e9032621381270e2a0c6a063c143037203240b580c70196191e3248641026d032632586470c82187c06481369d8b11cc29f41e58086079231ac4ef0c693b0e6d383969d83018c09e4ebf82720af433d863e9d7b298c20789189d7717a42af85651bee0fda75cc02f00e11aae35586c49d6f099c6d54eb382523aca75ac0f704ed363e21d8d8f0b593ace215855304ce0a6433b85de887b17ec21e4eb19c120932757c30b06120fd20cbc4d7032d18d6060824c82c318d40b080d29c4b14cc0878c4e8d5338943544ead8dfe119a384c64d0cf905be0a185850e1205ba755c6410c91193e32785ac8797103c1e54ea9843e092a753c1df04260922752c1e90492091c2f781ad054d369e0608da69d470254750c6310d2d1a3e30e868e9d3f01740ef82109b4308c46d04e9d8bda172a72dc1cd1cb53a6e35181189ce30bd47384e999b1e10ea74bc1a901cd3a5626885089d27053c20b818c9d2303dc08c4e8f88aa11842a14e8d8c9a1a1a717c60f1c5d3a2e2f58e369d13082c1234e878882172a742c1490296151a741c21d1be139760a18e5c9d0305240a5801c9cbb0b8472e4e7f824a04f273ec14d1be1386e18d8e1b027d39ee2f185e90b9539e631886e29cef03e408c4e758aba17da739c4dd06b539c62c982cf1cdf14842fb4e63829a398a736c029013139ae02780709cd3165c1684e67843a38dc0d48df09ccb050c16c816e9cc70874730ce371cbf17ac1684e5d8b0a0afa72dc615089139660e486090635395e2d78e558dde1a0a729c1e9054e06b42644e258d660e820cbc0ab032e3892728c1c700c6393e18d8e1b0279393630e86dc807300e46bf46338c8218ca725c06d0146038a724c2fb0c8a04f2723cd71054d3916058835c9c8716641fd4e41899e119a71fc0a3013a007271ec42507f138ee01a80a884eb164c0a8827505a538e605b8e37843a092a384c5af0c9f193c3844e35828e161c15f4e33816e37a26cdc04d03f110f66cd843c9c6311d418b4e2f839a106c2244e2d829e0fe2715c3bd1a2538a624783309c4f04240b64e25857e084c1254e158d0e1b1c18d4df9816e092a6f2c03103b9377e05b8dc09b8f36b421e4d4b8c12352a322c6450d0d370e05b821d1b8313941254da789de092a6cdc5af1b1f1bbc36046518d2a194238ac61f0d7d1c4e024804b0365001e00386508e23138c1b9470f8176091a386c4e504911c2e081852704f91c1e0048013023516c637785b08e0b024407145cf806a173a331c1d30cc51c066ef81f88dff0bdc6e046f985fa363a379c2f91bc91bae2368d9a8dab0bd470a43e988520fa2189c02506251b262c58da68d7b0be46fc46b985fa370a345c4ab1b8d19a6184866885ff0bfc36a421783a6085a10dc1d3043508660e98218887b109c21e432385fe0c8a0f2c1d103c9078e0e881e283cf07440f3434986020d22136c1d504d90c4617e8310861f0bf4187431585fa0c52190c2ff06410d6e216835a8d131a2c34446778d1619da337c68b0cdd066e364819a8c9b1b2432646ad8d921ab233fc6c90d7118de36486368c8b1b2432246318cfe18c2314c67f0c51001e35e80068c5f1af431746e98dd61ba2355c6eb0d5519b637c866c8d671be435946ef8e0e1c1233dc7070cf519ae383866a8ca71c34329461f8e1a187a35bc70d0d6d1ac638686b08d4b1c3435246798e1a) (ReplayFast.packedGroup 6 0x120c32849b7878a00ac17a82870b4611444db86f105b236c2135c515151209fc5478aa7157a2aac1e28b0505fa008c17a82f704f23c2c23081ff041e09ac54b8b29152a2b8a553c2fd1506008c1178237154e2a7c1dc8aa11e1607fc1078a7d15522a560218313090608f43468d7b03c523be477847108da2a3e5528237163523be17a82f7064611bc4778a89955a08dc596483f805a2b0236cc00d002e02a234dc3151b1a130a316c50f04f1145617a82f711dd11461de85111b150c8e1328f3084ff0bd417b8eb484d70bd417c8f2c84d301a431384a0842f085c01280211549085e546802914f907de24084a083eb1a6c1a441d580f601f456d8f1b1629008e01f8023158e0bdc17c8f071e7a07d413f81ff04122bdc5448af91e660bf410b8481008a2b9c0ea81f70c360c8c1e3826b094a116c230845103fa1454009826884d72b1c57c8a89008a186c19183c703aa2bdc01282fd05ee0be436c8af90c360c841aa865d03aa0bd417c82290c5a0d4456b845115f601fc6ec826b0c311b6603c8011002e07f422e861901e209a636c8afe83ef009431186d304d208dc0fb462d85ea0be41148af915ae0c84255835506a22bea312c2f505ee20b441f8267106d09fe17b82f91c1d09a657c8aa1008a3ce210bc33506862a3a0fbcb0515f2120478841f59e7a2c6479f8ae103a62b1c58f8f07152a0cdc022802505fa06c40d181f5165211dc11a8237161e2aa4070807b019607dc03486230c4a186431680eb012605740b18ddd157507de5548f07152a032c58782f5034606ac0ff827f16062bbc56982b71576061c0b187f083eb3cf458c8f3f15c22b1c58f8f07152a0cdc022802505ee0be46c9821703fe07d40fb827f0022116c23f8aef04d22c841a883550642186c78e4d939e7a2c645638b1f1e0e2a5419b8259804a18a434b8310842f2b1c58f8f07152a0cdc0128311158e2c7c7838a95008a009419b80691e822aa41198b0f1e7e2b84254868d0d22197436f8d9304b2085c15b8f3315dd364e79f8d9315c13d0678380cb15293cfe5638b1f1e0e2a5419b8045004a3c6c590822f1652129c18886970d2218a436f822d09862aa412e8f389e7b3cf417b82f90412383a79ecb0305ee0be42358e0f04122bda783c20b1e0d3cee22d84d48df71bec09c4f39819601a279bc4610a7d3cd6004801302310abe17b82ae84ff0bd417b82f903ea07dc009827e9e670bd417b82f904f209dc22e801303f93cc617a82f7163a23bc5754f2d810a08a2792c07b01293c7634683109e232be419a8f1084d312a417e81d505ea0bdc03f83110d1a114430c826b04d2279278dc2f505f23c4e25e808d04513c4627b84a09b6318e40884ad384123712568c81504ae215a567c45b06a109fe22e827e958f0bdc17c8ac5891e01640fe4ac3896236c2560c071155f0044054447980fe12ac1a5431788f20c5a54ec51b0a792a0e17a82f711f7040c293827e8dd712c426a418188820f8201fc03f1afd008e78881810dd6008c0c0800105ea0bdc11b822d04662b445608ac7095223ec5578eb515860adc10d865d159e1b6c56540238bea179c17c8acf00462a0c78d8ad09507060478882370dd72a740108a8280473c440d881a3004608dc37580e080470bdc17a80231d6a2b0c56785f50bce2b4428284f7136a2b14792822d04663c4a011c1811e222abc0118a8395061bae1078ac483030bd42fa85e703022abc3758ad115a62b1c47d8f2d159e141478e84f7136a029416c88f89e3b06045578ad3158e23ec3758ad10bea179c17c8acf1e37141478e4ad383022b4c1198f2d05e23c6a797c25512cd3cb63758ac51e4b2a745688f110bea06c42f381a3041e2a0c0708acf0a0a032c27b882c9e372a743758ad1155e3c442fa81b10bce068c562820f150603845678505019613dc3fd81070fc92b4e0c086eb15a20bd4179815d045608cc5608a9d09523cac31886e3159e2b2e2348ac989ee130a375c2350dd608dc54e8aaf05ea068c0d58ac7030e058c78d88fb85ea0bdc47d46eb955e0bd417b8235158e1bac47dc28705022b4c56188ef8a3a09e2375c235046e2abc0d181ab05f22b1c375818711b2134412b88f88dd7058c11b8a9c83030bd417b82f91d6a2b0c0c08ad30dd623ec5688ac9046a2b045638283056e257447782e704ae26dc26889b491f71bac0c08ad305ee0bd475a8ac30bda179c2608acb158e171c14185a311f62b3616c89b695970604569846d0dd60bdc17a8eb515860bcc2ce8ac904662b0454e84a900f6131c36d86e10cba18bc10c825501291bae0c08ad305ee0bd475a8ac31e2206c40d182f915922b043758ad1046a08dc5638283056e257412a8ac5104a083c07046eb85ee0bd475a8ac303022b24560815d15a612a45658233030a2a74566807b0dd639e404c4acb89822b4c2f682f50bce2b1c2e382830b460adc4db4ac995a617b42fa85e705f208bc1158ad10b8e2b1c14185a312d2095c28289e283030bdc17a8eb515860be45648acb00ee05740c08f2d158208b454e809900f201f47924f2d958e057456885ed05ea179c15b8f2b153a060c56685cb0b4e2862795c07b01313c9e2208424959708dc54e822f158201ec564809902ba01da564c2f705ea3ad456181a303563c9c5638ac915a208bc11b8ac1153a0adc5658acd031a))) (q (ReplayFast.packedGroup 6 0x3ee62d385a319b13ede0ac8151075d2af63698d7b15793ed609982a6823b17fc08e4fb3802601c27d8c52d0add322e1dc8c8a9aeb071c18d8d7501a52af62428abc9f5f07a41584fad81fe0b027cbc1bb05ce37320c9c0e11f2e038a09fc107026d04ee09f819302753eae0ca816c879717ec1e54fa9865e02f41234fa782a2151a7d2c6031c91359e6b38ccf09ee33327d1cfa316f6080c5aa4fa3840e08046304fa191960c7c45f4e49838239227cfc15905a53b9602c81f892a3254449f40858176021232bc48303c6128632b84a09747180c0e08ee494e331ac5384a758a5e29d2337cba317720cd45cc43d380ae0f4c19845df8cde177a160c2c104f93e7643b88d51c4a230a68bc1c30aa20494300831b0d86190433a86f71ec604e4142856898a313dc68b4c4398a2310a7cdcc2d1722314a628c4fb09f23142621cc4309ee31027ccc10d0a620a427cbc1cf07253e562fc852f0ad13e4e026804b05513e4630081c306353e3e0928e4e9f1b11042e24eff86ca01641974ee59dca3bfc17d4f8b83823df2042c085048d3e2670e831a9f0f0c7c1d04f8582723e0e0ca816a9f0307241bb8f7c9eff07247be4d9d8aa636741d0409b813636b60d680e098d731ac6d68d4a9efb182470a8d4a8c4f189c0344f7b840e2d8a2b6c3610989026e22a84530bea3dcc0708435016e13c204bc5510ad9000604d8001012d0966012825900d131e663c820117711b9e16780fb0a8d13f62ff855109fa15b437b86e68dd302dc12346c58d8a1ba427e4f798a5e329a7bbc24309e13dd611e86229ee706740d480e08c4700941a1804303c6188c0344f718396061a7b7c3611b693db6027832e957f2afc1884f6b83960382779c6f50ad13b366f18ef29c37070c70d4e938bd63b32064c1c301911bfe23286fe8df311bc37c445188da114273fc1bf1cfd38962088e249ca30e1472843cb85be0f2a560c2f51581360e2378d829cc70bac7314ba1825e2e820f2c20503c9192e176864a9baf0734749468b85fa375a0e9c1d30d151c4605c87109adf10c46b74f69833a06a40724f3188d63cc210cc07b095208627b3c3ff18d53d9601781189ec7154414c4f61829e0fda7afc5ef0bd614a47054f5d80ae0cb27adc1a7033e06221d2c013025a0e927acc487065d34b602981b29a1f343c42a837d1485343e1c283791099342668483850706215a684c855070e29825d0c1ef054d2e760e580b503652e461df83c518992e365c68b911a1e0cf45d04b91971a2e745c88339172d2e365c68d0f1a122e825c6cb9d1719342668783451a112e865d08d149a1f0d046874d2b9a560cd41998d3e9a5734e419f8d2c9a1f0d0c19b8d2a97430d1419d8d0e973b2e845d4833517392e8619f833317410abe71082ae9eaf39bc13e4435886a02e40d94f55838204e27a9c307091e36ea3a0c74108cd247e0dd81c503821f5a43cc879021a247a7a8c39f080e311a47bc2d705b223da7a7c26705193d3625e808d08320d4a273c4e708cd3d2e2f285eb0b893d260e7839101c939960dd8e649e8f0b540c3453f8a3a14fa7a2c47b041207724a9c20f00e5194623d865092a3254c1bc89509e870b5c452469d841e00c478e46239af6188a314c6290d392ab61d98aac9e8313dc15b823d12f13cfe09c8f3d8c8a0bea6f3c16901311a3e3478de694eb14c453a4f39847a196a08dc01702352b262548ac89e6703dc089432186ae0c82750c3151d420262798c3430d71078e2418043040a078a796cea106213c7602680729e37147407b827c9e23083c6f246558dee1952190c047090a0c82217c42f08660f62785c0f71e0f00ec08c4ee99c3a10ea770c4751c4538a64e588f3080627226ecc4750631265653a8257132936c616982f29b3f147413e4d978dde16aa6c9ce550b55362e15482b09b0b0bc42e54b2b8b0e3ba475b4583839218242c1840105ca3b4c72a85ac964711dc6e24b1f81ee3772585c4771bc92bfe258834c95f716640ac82d095bb129c34dc46f0d352b1e02c8e28958318346cf4abf8d1e128255ec04703c52ade33d82bc956316341f94aad87ca292a555c4b106a12a9e25e8352953f11041c94a9b80fa025254cc41d029e1092378c14f07f518e61f0855907b10d2603e84a706911146143845102c61bc431c8d8483cb120c0f24a95878e0f62547c07d094e001a544c5651dc1199e22a845306be0cbc00883508cb7078c13186670cb52a0e1898568936f11cc2a2426d800a09b2477c4a9098d19462bd8542864715ec2a043138d121bf20f0c02303a217b42f382f705f214ac2d185c712d2365c0f089ac84d71a4c18a40eb91de2a0c01181d105ea0bdc17c827f0a2a09ac13b82791e16005c2878461045203ac1918abf16462b9417e83bb09522c1c1078a9906262caa075c2f505ee09dc13c846105f2005c114826b0982145413f80230bda17d42f380eb15362ac411985c7156e2aec28285a3047a13dc4d040eb85ea0bdc13b827908c20be400b82290a1e03ac785826b098214544778a83004617b42f38651154a2b6c11985c715122c22328c4c1004617b42f382f9078a26dc11985c70ca22c2c56e8a89847a0a1c2d18968936f0bf401181d115422a7c10784a914fa0c4c5544651878a0bf4260802303a217b42f385c7136e2bcc56c820f09522a2c58783138626) (q (ReplayFast.packedGroup 6 0x47644a904107c20e347fe81cf07a617d42f980d701fa38fc2f284410bd608cc2e581d7014a35dc04e8091202635cc1e683af03663b9c82381590282077c0f785df139e414c4af89d91fde047431445dfa082404c2f285eb0b9637542ef8879207e2314303816a8bbf410480985e50bd6172c6ea84d7205a31a465184f70bbd22561f081d707a641041c68ffd039e17bc07081ad016a3bbc08190431129231653989228bbf29d47ce88ed1872177c629833d16a122562fa85ef204a1c04108489384ae222a441c25711050f4e1e9904107c20e347fe81cf0bde0f741ea81ad025a04c471f80e087a741041f0838d202611041bb81cf0bd6179426b85ef063a121c7ac83d31dfe014c6db80090026084407083f3046635fc3288119014a171c8218265112640b481a82571399224e60d8879112621c60dd81c110ee095c4384879939e40fc43c810f1189224e30182fb0d0a1a1c33686f70d5a224c47682571de626e44eb8963092e3ec2449c8951126391443e4895851614c444a88c6983b2e1c67f8c8118ca3dd46724c1b9836304c60b8aad1839414e44c825710f941462f78f5900b2004c108827d2085413e45b904b84ae2212467d04b119d41363358682a097095c4434ba197421bfa756cba11d5941262fe9010920b0b5c17182e5120940160cf9004944723dc511890105d226ca820d0410a0d411e158820902663b9a822c1271fd5410e1588209055141061c883e09217242c12b88de9d1b28c412b897c94f70b8c7e78e8d02e129ce5398e2514f5277626b838d207a27044b389d50162277281fc8e904ae248a81ec25712c140ee22a84f0a07319e415c4f7985ca3de20b5c1bb05c63f3c746816a9dcf17d42f985ef00b60f541858ee693af25a472289d6a06f119413d5035a05a23641738968a0630b8c16b88dc936b40c447c82d9136940c617182d712053ff622f8ffca05b40c481650338bd6179454f85c8a063095c817c2e305ca23aa816c2e305ca2492813c5f50bd617cc2f29026a05712d41a849dd93aa277409489aaa053348c6a383351a6d29de05c8392933729dc12b899a9fff277c12b89649f8f40947ff40838bea17cc040c083010206ca029c053065d0e862a7831f1f8e0e82813c48d03f940962448210a047153c7fc43a387460f5274bc19d1d2d408600d82751c15407e15882109fef073c27084e30bde3d247b480e3035a02cc7b683d50616138c2fa85f30bde382c6b983a51fed308e2988c22a007067c8015015a02a18f27a7c34304b128de1d18f5e8cef0e8c33b45698a5e18042b44a0d824e153c7f645df946e283451f89ef085a16147a785f90bbd27664d588f913c627642fc81b7021214b437d48a986fe22a280ec37914891b0620686c0a0370b8c3345017821a405a80cc6891da9405e3048f889dd317ec77446ab86f20c7c18d86ab1c893e362f585e509fe3e327e7c1bb05c60bea695cd2b1f9d3f862058fe0a02b051430f501388ba11842785011820e0b8c7d5c1b71f560bea7eec1c10c0617ac2f281250df63d542958fdca01f04240e082e7082237347d5c6850d0e19043268faa8df704942a886faa01b041c148500b824a3faa804c5511505401e15282a3025e07e27fdc5fb020e3fea802c1ad01cd400e0d680e495073b542978a82a0030b74063456f8c0215ba7ffc1fd04213ff623184f09dd3070c086840b1dd13fee20786c1836e10ec36186c10c8236f47d5cfab027115a62b4843a9ff33c142c282e10e0616b27fbceef03653fd66058441180d139e27584e69fe70df40944ff18bea17cc2864fef981e13dc6064fdd9fba171a7f5c1c11fd53fb608685310df53fae08382e31e7d3a7e185852708cd19de13b85288adf19dc74f81008ad715bc2e9856a9fb73f6c28340c3818606ca7f4c2e51efd177e2a885de8ad31b0c36086f70dde15a42eb8dea9a2f14c44e849a387f6069c1ea499d933a268c4b48d1712dd10e60e181250871154e05881298252154a44ac52d0a5e22527f3c533139d1a9e37786a69df3161415d4e999d323be27f2c6f70dde3f627f1c33d06b93f662978fd88d53263c4b08d1712d5154e18f85530d513f861728c6a9fbf17ec72745b18bf23b54172852f0b6132de6668cb7066a32aa695cd2b1a4e0ce46884fdd8c820b5434282fa9c5b106471649a9909a20cc42d883d085a26a237dc6fb0ad13f6e27183949657260c4c8897112d6262421685f90aa22caa1c0c98b0702260a78cc3950a0d18ce06986331cfd3bce083810d11c93876300831a935315442fc852f1e0a3bca21cce1d0871247609982a889fb0e0c27e48ed923a23b447c491d820e04244ec48ed821a2472314c8ed021226a2034c0451e3218a40344fd98b56175c2b444fd892e13f27e2c3831f8921e608388788d531aa41ae4fd79a9629827eac1251f7d3f4e20782e718d53f461fe83f89f9f34ac68c4fcd834e0aa27e5c1251ec51b1624b81c90d89371e3048dc71a9519de0e186769f9310541fc4fc783320d7208ec49702393f1624b86c49f870de47bf4fc18bea17cc2f782a9058a06ca362c6050d8a0c6a755ceab02713efe3048e4e9e7b070408382e31e7a04ea7ddc0d500da01ac22c845508a617d42f985ef09e207f47dd85471ae20a947dec0ff03653eee05c8fba8b6316c43414fbb8106021c21a83d306dd) (ReplayFast.packedGroup 6 0xd841bb83b1039601b42fa85eb09ae196c3a38f7f1d0a072416a84350636047c0998d710d861afc465808f0d66153c1e486e70ca60e7445283fb0b0e233232dc47f017237a41bb8149014a409446785df0202130426b86c511050ec623f80a503960404256809b07623ff42468e850dfe0f821d8c14908fe029408084c10bd6135c05c90251bd2233c1bb9053076208d41178f7f1d9e3d0a23fc09b020221e432d8879020208dc812847f013604040359027029217ac2ef88830562414c24b8c61046a08bc65188c718fa08f481848798292040426084d7119e177c0e488b71f8a220a27ec4fd115222b227ec38306f622f21d8c8cf1106177c27e83b082930404256809b07c2073c0a480a5204a3ff42468e850dff135420d82f10319052604d810107c2052432dc20f095a17ac2f78879039e01b403585ef071a409432d8a73013a3eec37f84e6858317d42f985ef055206cc0a582c090f3404c2788489046a08bc75e82a3034e04ac168827c8cb7073c03680b9071a4094539809d19f221e20a4c3e1020208dc812814908ff026c08084ad09e211fc0358f59204e03140ff85eb056208d411788c7136a316c63d8c99047a011c32d41498292026c080805d0bd60ac411a822f118e234c651849712163e744af48d384ae40c481e414987c2026c0808237204a01742f588d3140a08d41178125118e0522469c09b00ba40ec81f48c785a20b347d380ff206d21e62fa85f30bde0aa46d681b290e3103c74c464788e613520a5c5f50be603ec7de4149939e248c4cf8a250c8e29b2080c14b116e026c0a58db710e2072c036806b00ba17d42f985ef020240947ac8ffd1d0a299c0a4887903663bbc1ee83d501f23dc416a81c11afe3e9434281250cda28020a4c1cb023e27640d685f50be63a6c0c341018136052c43881cb00ba17d42f985ef118e05248098ffd091a083c75e8e8503660364469899b0c0604044af8a3f201227ba080c6030202236a4cdc5eb0bca0bc481941019baa266c0808a03201229e2080c3790201266e4ff900914dd04066688101140d236e7ff89d513560de408048d393363a0c7ea8a04918f026c0a58db700ba17ac08f81a7035a400c1bb88c71dae3ffc3e98e4b05aa0b5c11c86e71441231e7df899a90f317bc75e414b9b6e21e480181ad013621c40a590251ffa3a140e5806d0bea17cc463844103123b2408c48c78882358243cc09b1b6e21c40a590251ffa3a140e585f50be606cc06c8d668f2717ac2f2841b1b09052e0a5809b0726359a0a5d04b013621c40a4811f017237a41bb805d0f263b5c4694149839617d421a814b029235442a3479390e202e46f483770396026c02e85f50bde266c3028e4f023e049421a814b0292151c75e879290e321e445b83e11b6e4094809848d10f221c416a9035118d21c604d887100da36dc1f0887911b6299c02e85ef1f4a35fc09286850cda3af4500c9ab1f32280246dca67204a3ff402e84d7023e069c0d6900306ee236c457887711123bfc45f88711afe10b4058868703361ab40a18e731c8a22941a38fa11ae63ec6111808e91b7123480988db206a276616a8fa48c8f050c0db8107085a191a46dc8c71f49191e058864690f3412c1f08db7204a404c24689d9206a0b5443c809b04ae17fc0e7806d00ba17bc107820b1ace03647f88fef1c92047c09282a712b6041c46d49d993b221e46db83e1204a3ff404d81cf00ba17d42f585f31f620bcc1158d6701b23e9c16981b304ca17fc4388d7f04ae1a14336904120a62234297828a9f4f05547d35041823e3922373c2230dcd40ee7ce89cea06b17ac2f290338a86171a43cc87901360f840e7806d041e359c7f780d91fe140960e780b9071a03927d8c20f194a13dc6514f9d8c0e3cf27bac60705f53bfe82982e310ed3af61078ebc9dcf0a9410682a88117022c4624d67841e359a75ec20b054d392e1bb8e4b1efe233a725c05d0bea17cc06f81b3023e3e926dbc09b01b629cc04e80a5041e082c0ec8233045a151c0198e4b02a236da725c5eb05a236de6b389b5193a316c63d8c97194608f419f89809b5b03fc2a34d7f8c060bea67ccd7307b929ce1838a7287a70f4c648c91b05b623fa1e9cfd305b2286208ecebd14d5026e08e84ad0bde3244071887f09fe0f840e7838d013613c426a8489046a40cc38a83d2992308dc08e4295824a0a52634c01b04f9306e67c84f719ed2eae12b898e975317ac2f286510b8d29d653a84fb09ee2eaa53acba909f22eda463d02d118d29ce1848ffd13bb02e41b749d984ae40d24ebc0b500b523e602a902691a7095c4c548c791f20b9c4f148c5896e08a244ac1cb014a0382449c487065521fe0cf8dac8c5302d4097805a8bbf224c469448d88a640ea08ed0410bea17941f081cf023a038c72590051d2e039c22480a5086a02d47ac848d1afe2e341fe80771216257c2ef8c43020e220a2efca3f209222ba246c3e1039e17d408e90051d2e10d407380b51eb2410480985e5089217bc20a83dd07aa0ebc08185f50bd617cc2f285ef07a6123438043d39b1608421d8c25710fd04761e9904107c20e347fe901308820ddc0e785f50bd617cc2f285ef03ae2254052809d01ae08cc1168d77205603f42e58e3f1baa04741d883f915f6069c828870b00b6410c0f789dd205a329c60182851921)))) (q (q (ReplayFast.packedGroup 6 0x2a0c7d286410dee18dc35686ef0a9615340908123027615ac069835b1fb2042c2498a8e8d672f440658b748be717cc3ec86b304aa403c2fc897f00c63cf44b147d98be61acc12a860312d240bc7e786e78d0a1a1c320864d1e7a032c3f246b38be6026c359885f201e06dc6e686850cda20ac297900c8d67026c42f85f3036e0a3c27084df0e6620bc3018d7f020e4114342868710ca19b432681d908ce15044318861051a406c1328a3710cd17ce445809b0ff90e263368290851f012c04d85f50be61acc27e847f10361b9c178828f084e073420d818f1abe1a8c3ec428f837e0e2440c88cf05e206fc1c48e1d0d8619b42f5814d059e0994130885d0a62043414747f180c604ea3ecc1d702311ace3ec809b08fe13f440d88190c0609544738f3d01961aca3ecc2611035194e2088e268bb7041c0928267028640047e585db156e19ca2cfc7fb101d123617182d70fe1012e04d804b079f04cc3ee408384aa2232025c2330b3e123404181cd02fe012c32981d9107e1f6404f80a70bde0954301899112c214bc1728ed50d0a1a0c33686ef05163e641488265020a23540c581a720860f3a46ac3fd0b5a16144b9483f91161f62412c1c10c0635fc42d868510521bdc2978edf10a11f6604d848d0106167c0bf885910b620a41728ed50d0a19b47cc884e8ca717ac1168ece82ff13443c9404b8106123426f84e31b6a026c2f584d70ca608cc1168ecf11161f6441b804b009205fc3ff8255104a26423ecc083091a138c329859f039a08cc2f5822d1d9e222c27084d7203e077c45f814f0ffe09543ec882585ca2caa3ecc97b0fb225ba3ffc25512c1194e2cf848d01060734271809b0be6135c329901f106e012c0248ed110b226a441446538136020c2cf848d039a138c2f984d703be409c47c80511da221644d486528fb30b5c5d14653905e208c41282db174516c639782550eed167e11b809b1fb612321d8c25512c9020e04d848d09c6020c2688507072a17ac2f282331d0d05c60318441169904060838a7a8107020c445825502660244470860312c240bc0808fce8267095444241018d0a1a1c320864d0fc9020e454809b0106123426881010fba17942f585cb05aa02440e088291afe1a1434386410c9a1f943fa410189c6134477b85068107123404180a9846e141a041c09b0bd6024424684df09c636d442c87d910aa1f740b883b1088e040441f87ff0382135c0eb859f015204cc041459f8bf2217c6bf86850d021bdc428842b0a9e3b7c2cf86528763026c3ec8855091a216441f83b103fe08cc0ec822d1c46217c650820918390ec62f5809109be138c6da87dd02e20ff42208507076213040808f59107e388c5c685b1104d1ffe1588fc682e307043ff882f0c06217c0838fcf02d61a1c0a081450c9a219c7e881708dfb34642208d22891b1f6404d848d084e1b9c11b87928dcf1b9c37f82610dcf026c23f885709fa1b9c40988d50d8b14bc2b590190df9123604d84fd091a206423f80910d67180c359448d813613f4048860308fe204c24686c49247098442e46f58dea3e52485c2551341217612a8992891b247c246481790ba095c40b48cd895a13520e3c1c704aa3df44668ed305ae25ea466c95d05b625a20bfc5f50bd617cc0a783f902fe06ca3ecc7d909c610dc04d88cc9083072470a81c91efa210441782db104923a641e82db10b521067be8ed305ae210246dc39b1999235624b85de91a717ac2f282370466171a467c26104aa3df416b8978918f134c23347d9813611fc46380910fb2206e04d8ad08d67098412a86b311cd1fee130881a891b095c24687fb0d0e041c7f582e30c9a3e0a466c2371e31232e0a5801c918f222c45448bf8bea17cc47c8e1903f922be12a88e89153026c42c488b84aa263a444c6d91a99220e08183ae90f310542e2486f85ae20ea435c255070121a66878842906f00b403847d98fb20352407c80f106d18ce031863290c714bc298886090bf217c17282e70fd9217e3ff82e3105d1ff63f387fd10de403c42f4821833a112240fc2550e71206e12a896c901f095c40748139026203202dc32700b520661308f2e9027095c41647e5836e041c7c247d98c02018c1c28e51033235d21c4c3890dff09544c646e79042095c43640d584c20352362c81d0fd6203430386b3820e3fac0ca816a8bbf177c424465b8d8a1acc40c44278cb6109a362c2550d89196e130865a8d8b09844cb4427884e21a2359c25710c51aa612a888a8cb709544cc45df84ae204a27ec4fd103e09544cf44fd903e21aa23fc47f04c2095c3ec448d905a3f3c3fd447f8fca0954444442784ae206a1f6c6a913150f3e2f78ba1054a31a470543c9856217bc4628d7104e2410a080c009155d035612a898081370354080809b014a01b41ee83e107220ec47fb40d582020f841ee809b1dea01b41c883b1039e01ac2718f5909be0f2426884231fee17d42f980d51b6a10641e783ec883317ac2f789a287930e4428341f7866a07da1d8c4cf0a0d052616a8f7e8203026c03584d702021304256814908fe072c05283b107923d648098ffd091a3a1437f90530bbe233c3008427115e222445f81c91f861aac16a82e5119606340c388d5151210646ff44278bbe233c44184fd0d890f2604d814908fe177c0529025119e180421380b91bd2) (q (ReplayFast.packedGroup 6 0x129c1a5496f9bca114c6cd49658392371a4afc2f70ab617da4a8c4cb1c8124b62728268891f0234553405980b2123a494c5590afd24966418c87067a2d9a247c48f065d248e2968fe68a3f148c28f85f68abb15742fb852307a9242e52989c50a5e2942250c483094105fe133817e91d717e42c28e5d1ad616b228bc5190a2e17da474c47b0a8920266ef86150722368440448e789a2141a472c5570aaa119a471c4e511bf134477e48c7899a231a34fca9b0d3e0d2246ac38b09c6233e30a850a915f06fc76048a98c161712449c3a707f5202605b8f489003200449682551011205e491881690330cac44985df891617da06ac0d50bbd204e40c88129003098412b8800911b2b1c12684ef1125013600e8e09009a0932445c7e71a3a3e6a441c405073e350a431c863188121ae6198d2f0782342a3f3c7e71a4d21a622e805290cf10142968e0281371a1434086750cf2026c14c44818bd6178428242698c22142a022c04509ee11a41038481067a09a2432ca991ee21092431cc27066a30c2430c2db12491f8665b833919620ccc65e4451804e114225bc4b70fc1217e2c68fc890bb137472243a58aba0e92420c58d1c5920fe2b28fb49073123c7724835896a3dba418c2ef1b9d078623681e0905f0d947ac482b84ba095c495430f9b1a0c3a412c1cf0891208e06d8506903f003400980729037235c16c89388fa31f343e8839f0f891ff63fe8d572039203e0278f588be717cc12e824f13011ff66ab8a608ff7093c4c647f988ea00ca3fbc04d0dcd1fbe2f585ef07aa069c1fb454b8a96241a3f5c3bd17c11fa64b982d911c91f9e6a283bb18a51f6e3ed89508fcb13fc07147e3816e03823f0c4891eed1f7e0848faa8fb725241bf894089e3121c1b284f08fb32ccc1a18bcc8faf019c09e474d96720cd459e474b86860cdc69c43c9879228c20abc1571555001e02380068e1308f431146e7891207e2311c2050c451aa63548b4716960ee45a846a98d520f141dd8bb28d532e641de8b928c6f2a241ef45f39252095c49f4583999a31741028b748adf32ac5ba83431999127624e849b14cd15362a68b8917020cfc5c2454d8a9a0d141a18ce28a9b339c1a08cf68a4f149c441454b922e0dec48644938806292a19cccb7067e0ce465443ab81fa0eaa1f6cc47077230aa1e4c37f14510ec619b8bea871307240e081bb10e90e0610e814d05d60b421a6c6071c910c4e22b827c85230e4c719428f81f214a2145c1531c79088e445885882ff0b746d587090cd104ce1788db282472dfc0658bd88243048c769410b896a0d841a640d39ec6026e0ca82bc8117098448540838a5a102c6c7404b810604cc025408381060a3c069804b04aa05fc4c8896112fa3b5434286410fe204344c2404b81361f7404d872501a6020c147804b09c2137c45481c101160764233809b03ae180c0bf84e30bde20a476982e50a5e2a0c3428683104a175c2a8866d0dde0e946f5811907fa3d6c1458f9904ca20d48218d888117020c14780d302fe026c42d4083821604cc08581c702160a3c04184e304aa0e04268888b01160482085c09b0fba026c147808309a2216430181c10982216c045882911d23b4c2978a830d06175c6cb408b81a617ac175822f1d9d020e069828f09c6012c04d85eb0bde020c17881d918e608e44cd81d70a3a373c04588c5002e04640c3819f20860a941e7810b04aa0e041f6410b90d2216442a8f8b0ade208c16b88308107026c1e7810b0106071e12a898a8107042c14784e310d6042c4458083024306fc70e86cb0d12071a085c083051e138c04d885910d2215430188408107034c14784e309c2137c04d85eb029a0bac76782cf03b2131474f853f0de2048411180830d52207c148810b1ef1088e3f487e10fc61f9c3ed852f0b05048614784e3062621ac189888b0446034c17581d9029a17ac167853f013609540908f7905ca042c7c585b08243034c175899d0ef60482111c0d305d6088a189c28f09c6026c434809b01a617ac175814d059e216413288550386387436186751f963e2c18982e50e66048441c431381a60bac04d871f0242208a111c3b10712042c090856f04aa256a069c2230266088c06983130ffe0f240df82550c06237c8188ef305f619143f843c984460c4c3ff81bf0c060b8c3738d7e871309543b343139116088a069c22301a60a3c26882ed03b240d4232812111161ffc12a896b1de63f72148c25510f9088e04d82230fae1f9c3ed891f05c635fc3ef86850a62043c1c4422387c2088c04d80d3051e138c26b81c1105222a414887eb0fee1fcc2468d7f01621a1434387f90c821bdc3568531021a04ec2b583451fc50a460e084d106260b5408385eb0bca180c6bf90110d0a0ff433685c50a560a42189c4d10bd617942e584410a0d088e04d80d3051e134417681d9206a119403b810b02421f7442c882904461fe43f7810d1fb9088e08382e31805048e1898f9481a7048c12a80d31109048e04d80d30fae1fa4173891f0fce1f6c76986850d061bdc3778f950bae37ac20887de82430a3c27084df009617bc11c810b03ae07641118eac82170a3c27084df009608e40eb81d904460f2423340d38be6026c14787f5115e138c26b81bf04aa180c475874b0e9a238c46c88df015e14bc1728ed500c60df434286870d06) (ReplayFast.packedGroup 6 0x2c5e2778307061203041ba4b15962e1eb43aa8b1507b10ef6182830b1632346c1de8c2a96330c1c1858b19066a34bc1dd8c34963335041dd8c4c962b1ecc58a830706162a241f0855907aa069c0cf8d6103160414183830516322e341bb801b002a0064007878d0872186258dc3070612138c1ba4b19802a003c0528070962b1ecc57b83ff0f611cd639a8015060a003c38c807116292c5e3d6801b002a0c140078ef501e21c643a980710e6a045458ac06310d62c245ca83bb16992c261db83b3168d21ae182830b16962ebc1e08b9281e33bd400a800f00e203c23fdc305060e0c2c6868d0b076e3092319c305060e0c2c3d887ab0f5e0e7c18f886a81e3003c00c8ef50ff6024472d837701e2006c00a830706161c943d5879b015e071458487af15121864319878c96132bdc3d88305060e0c2c1cf831f1a162e7c1a18d3095ef053c75747fb81e2073477a80151ac2063c6eb8def1d721fec3d887b90f361e6420282db15d70c141838ce519de0cdc5c347fb89e60c1c184830b0b3a134473d87b10f561e6c1ea87af073e0c7c6768d2f17d234cc6948b9f0042112c73c87fa8ee70c1c18480ad015e1dca3c7c30706160494093878e8f7703046a7478f8f1e2a243e047738f76353c3b941179b3e1c2c07f811695b7182c2838f8d0a092b3e229845d03a92b3629183a8954b2a944a44acb85ce3242482cc91120a2b3255cc25b109d2ade12d885481070b6c0414aaf9d8e3e5a481c903129516de2de85b70bed12ce23984b2925724ac4034aa785d6384a552c8d71fa6253a54cc38f0a0d2a3e0aa8fb0919f0e444674a8d81720e3c0724a839db20d4253dc04f1301277e1bc89de94f3138c40744ad895a12bc2fb492b84aa24aa061c0810185249e4018255124d289e2298f3a92070984403482d920620b2499c4730a361512416c9331059240e12e8261100521b612d886c8967378c23384b3049521de4768877021e2262294c5e10a512186430890305ce289a430c2d910c129b631a902b14d929ce12e825b10ad29be22a8f3694db13141244a518d221b7c22544fb8a7214ec23344f989f213ec62844f99a2a13e46924a3f839e0392499c25b126528de31a84c49453356c60d40cf9956033c5e646ff8dfe215a512c029062128861078f0e861f0c3c2254a078c2226a24b9c28b084108862308220903b0974127881c92db096c1278814903b096c40e491d805211ac2418abe8237027c08d468f89ca012a1a5c46b019e0d2a136c5e30bde142a10dc2b704da086a126c0b7049919962b2891c8cbf0d0c3478f308443088437942638cbe19941314045804201124b3c35f00b10d8e2478da7069d02260448363069d248e1f1848e8ccf199c1af8d790012002c567832e87d7146c1f583ae921707a412648dd88aa11842a2480b84ba0984405482b847a08623fdc07d1bcd10ce2198e748e7b115c26a42bb84260aea371c1cb03151a6601789728cb3175c15e42df84260ae2069c2df01a518ae491890a8c331cf400e44b189620d4a28ac25713f104a61bd84d9025111c641587fb12950d2e19f834a88a311bc23584711a910d2e7968000842f0b94297828c83c70bdc0958fbd03c3156c15241d59c161412078c38b1cb5026607880eb15d60264503865916360bd42fa85e705ee0be458c850509ee25e44b6826712cd03c604c8adb0cb22c6c50382190cba1b6c2548acb1631026632c8b1b05ea0be47898b150602129c1168aa5013207540658a8d04562c242288aeb03c203c20eac1d504562c220eac099045a2a9432c8b1b08a22bac07881d5055e2bda0eac22d0132196416a8b1b154a114457580f105f20bd47898b1503aa129c18081e3012a078410b41e3813218ac6bd81e315ed03c616a8aa5034606ac17c8ab9030e0a0446e409984aa03c2013c02702c60262078c2f905ea3c4c58a8659163608b455284a704562c242288aeb0696085c0788a9b163a18c43718dca88a30bd417b88fb0a2a09fc58b8b1d08a22ae21a5c34b04562c2417c82f51e262c5432c8b1b094e0c0430c81e18d322c74141851303c11a66710820f15ed186617c82f51e262c5432c8b1b045a2a942538ab9004e2a6c31886e304ae130a1a5c659163611a458c40f185f20bd47898b150cb22c6c1168aa503aa0c0401181d1151a085c0218a9b0c561a6430c834b01e203b41f18b171e2a2ae232cca2105aa068c0d582f9045e08dc56d8a07154a1964575851504fe2c7455c8187050e23760b188d88cb32a9416a802305ea068c0d582f9056e085432f865915ee078c1578ab9030e058c46e41e38046083c54681e31631288611a8b08940f008c11e8ada940b208c41b4a038d463d922a9c4dd0aa528064878a53081e2932003c1d1000d011606580448d733a8c35c46f58bfa37343428fe50d05034e13385510b0a1bd4338867901a50fa620283e893ff00d474849efa02a04e24ecc10d038604e24e7c1cb014a06324d4ce0b0a15268e28c851b1ec126860ac8599059d193e208864f0ca5267e72b82fa806700cc071499d86da0dbc2f781ad07a9266e0ac8e429043183c20a882110bd248e4cd892314d5266e2968d168b2b16442ca846693332eac5334997817237a208dc00b0235264e30785c892a700c44a9498f806201c24c0c03100e525ce07c801c842b0adc11e82148697))) (q (ReplayFast.packedGroup 6 0xc1400787a70f8a10a403187d116e22dcc20b83bb07660ccc08ac1151fe910fe18f8b7288770054007843f00e2025c2ad843b07d1140e7df8f7f05ca1e5221fc0970ab6394c1f48307087610fc281871d0a5a1db403185088a5b0c141838ca919622dc419e876c8a070c1c1828503195232c45b8833d04aa1c8a281c30704aa1c8c281850996e60cd45bd4503860e137619b83431979110e80b8728887f1ce412a871688770c1c1858a8908ca23a41ec84318722239a214c305060e0c2c65c8cad066e2dda1bcc37713ba0de2208c737049e1ce21f7c1cf0036003c44a80e7022a110420887fa87d318442bf43e7860e1dfc3c487870f0a1d9c38886ab0f050e8649483d8870f17ac2e442ef868632220a3c14702861e8c3a9841707b105be1838309165505b62ad82a6815b17ec21d4097812e02b43aa409782de1e6400d8b93001e057408a816d03861edc3008097060a0c1c184830b13361eb420f8109081a311c61583db07722a2437d878c82db025c3d940f181561dca056c43102de1e64418809708ca006c183830b07d1025e00d80150032003c30c80ad060e0c2c04b8a89086205bc3db84590f321eb4221878d0b1e0bbc2148551024a1d540db8109080e051409c8eab0c7a18fc3388dbd053205b413282d5087e0b3c0d383d50bde2dd43d580b1043a1dba056c3070616025c544843101e2106c3d684430f1a1c9438c875508520494056810913dd03c63cd8015001e01c4078843102de006c22c83050f321eb439282ef00c604540b88b0902122d321acc40700c62d320b8c01b001e045439a40f1812e0c1c1858a89086205bc00d801508b2006400787990f5a110c3c68619024a03c4177875506b2101c628817085df163c30782ef08360e844184359888610a400a800f0036006430c87ad060e0c241858755022a05140db810918760d6461940f1812e10c41838309061638bc4ce83e6812f10c404b8e2f01e20e1c1f3c7ab0eaa1eb400d80150032003c30c8115021230c21c3c09701e20c1c1848b3913ba1ed4392879b0f6e0c2c24b83871a79025e62d809701e30fbc3d640978f36025c18f87ae812f0d542188ab1175e1edc1838309061634a42208d2f0f5a110c20383e7012e03c2221c16f06120c2c3cc899b0f6110c61f087ad08ca116429e87b7060a0c1c3cd84310f7214b469544318f361eb423284590a7a05bc3db8305060e0c2418587990f72266c29687b1080a110481443ef87de354a208c307061610441df83b91a5d1046183830b1a6a0ecc69b43ef82de0c24185899b0f310fa631b827a877b163c1768c7287431c542e441c98bd217220b7c7b7077a17e42c2846508b20e8429e830706160fbc0b784170f5a1ec42968429080a072454487af0a9e220c1f486b70cfe1104221870315ee1b342d487b509ae1304281416f82de1d521f7c7b7077a1eb404187b283931edc1de878d01a61e02041c5850392020a0b7c15d08ca11641d0853d0f6e006c182800f061605bc21183bd0f621eb408a8866877b0e843dc416f874205bc2c287b883731ee420887ac82df0f841d087b7060e0c2418583ef077a15242f485ef07f60fcc0d483fd03720dd42208f6902de0e843db87b90f5a1eac3da85f90a5a10b426c8ff887df0c2418585e108860fca1dec3a10f6e0c1c184830b077a3abc1fd83fd0bd606e45ba82d90f721eb43d585f90a5a10b447585ad04261bbc6fc876f09ba17fc3678a89188105be0488b75101214242608603037639940b7864d173e1efc3bd842d09ba1b320dcc14307421edc00d80150032003c3dc87ad0e4a17e4170852d0372193c30c43bd860e0c2c0d383d5035610c41de83fd07de17dc26b85ff87421edc3dc87ad0f5e17e4296842b20450ef62328459074214f40ae87b90f5a1e6c20883bc87430e8455883e087431edc1f087b10852161c3ef8c61012e31a43d6840702e31e6c39287ad02ba006c00a8019001e01c430c8115021205c204bc377060e0c2c1c887b50f3617fc26c8af7092e1ad435683a10f5e2a243c685510caa025a634cc6106aa1f7c1f080f18f5a1d5420d839705e203c2630c7df07c2316e62887ab162e2ce43bc4c51871a1eaa3efc7b107c238bc3db86030036005400c800f0f5a1d5430c840705b21f7a57bc5ff060e0c2c26c86cd0a9e154457b87ae988315443c64c35988a0ee46134c31860e0c241858c3b187e0d5c61943bd80360c140078307205204541de4c1d83863e2260dc4e30a090de61bc83830f792fae347850496eb0c1c1848b7497d3072c05287e28f17116400781dc8ea3119400d827b0ea220c43c54719836e06fc38c4b9f860e0c2c2a78b9e97c3049c7aa4bd98426099477c4bb38f7e1aae26e86aa975f10ac21487c897570cf41a18d0a8f2b0c1c1858127024a1e525cfc5510f292e5630485fd0fa92dd605c8374815b02bc0568b749727006c00a8019001e1862565c14d05952416565890489b71d8418f875e89b3136c26c8b758ede2c5c3d54b678bd2171a3cac79515121f3a553c1cb0036003c0528119154d2d2e114823896730c1c18484e307160db2595c38d13b90d661ac8eaa956310545584b1d8bde09223cbc30906161e5c4cd87a296330c1c1858125024e1e4454487ca95ef2a243c64569838615a2558c30906162ac239ac7570e6a1d4a20bc41715ed) (q (ReplayFast.packedGroup 6 0x3a12273c00f09cd14f60078f5e8a5b003c7544503801e3bba26dc00f1d9913660078de289af003c71f4485801e382a233c00f0de5119600785ce88c7003c6e44191801e064222fc00f1b7511660078d708887003c6b9443f801e151a00ec00f00390f9e007846686171a1434086750cf20c2a0dec1bd07cd10ee1768e668853180c822441989ca242a20bc20b12dd054e0a988928823003c70443ef85ba176a1f3c5fb10e10e7e0db86528203070408043898abe2e82174c2e91ff501a619e806886f3122445f43598376406a18fc66507b90c2e32c829886130bc47034307863e1a94358835d0bba3e1a182c109021a23ca0b8ca370dd105be277902a82c315c42bb85f682bf13fc2808516828f155c248411585ca246a003c485000d03c6271826881932074400409787f60fd42c684248037006c17282e31241006e4ed82e711e900665398902802b00545c0833d19cd005619b83351711003e3c0801b002a006400786190f3603c40648097002a003c0b0815f022a01c43038f3d028e1f0c3c787570c262094724841b05ca1f1a0a3c16f001e006c0788119028d05be078879b01920c1c184837b02de27743d5416f802a0c14007830700e22e320b0c79b01e203241c1837902bf0c14183805d1719051e0868097060a0c2c61f8c070af630d2078c09702be0f5c22080f1028e05840af844101e2025c00a800f00e2051c0b7801b02320f5c31987ac828f032404b8015001e01cc30383d708ca006c184830b13360fcc757827d0bd216040d38ee709b21ebc3cc8eb30f1903c60af809708820f5c078841702c20e240a34161801e006c08c8097060a0c2c3d0873b0f3e1e8c086839f181230a4623857b077e312a0a3c00f003604640a387ad060a04340b0817100c61cac1cf872c82e32c245a64161860a0c1c185886b18660cdc6144147812e119422c8463060a117c183830b0e7e1d043a1839f085221ac2bd8bab111503c600780970036046422083d708ca1164231845f06160f9c0b8814701e21cfc3a0810f1ea21d0c55885451c4a1d22078c09707ae0ddc38c810706b21f043c78729085604e403180f10c862d340b08eaa86b3041c04b83d707de2ac420887c906b21caa208c30b1ea21ec21f7c46508b20c1418585450d5238942084147812e05c4007801b02320f5c18587a10e761e7c0938719020e3d4409c87a30f2e18fc558814705ba36f432987a887cf11043cd83898f5a05bc0078097003604641eb846508b20c14185863315623abc2a281a90d52222c19e83ee82bf057c06480970036003c183830b152a1f2c54485590f221d1408c83d5024a069c0cf81ad07120f9c130872e87cf032444a86071fd61d621c4c74501920054007805d00e2036c3038f3d1c923d1c3ac4379819218147278e1b021a1e3a0afc0c909e6057c1cc8b170ef106e619e8ca882bf0ddc06484f31efe095c17182d707262c5c3a78aa70ed503263da80150192254c0af40c982be1e6c1828307171a0ddc1bc81b909ae138c27f80c907221dbc3d984e31726025c0e085750f3611943048f7f05aa2ea41c483e705ca2ecc3e743899efe0b5400d800f060e0c24185841907aa04643dc841d034e3f4c371875481932e4c0e0879b0192025c21d83890e421c9c38e81250aa61cac1eb84430b610e265c9879b0192025c12a80630ed21dc409280af1f7e3fcc2d883d70ee906e604b837902be15d477e88df046a08dc1c481b908771d9c12a871e83730c1c182879b171a0ddc21d85b108822c540dc82e315d510ee5c9879b1efe140c172841180c61cca1c4c307060a1e6c5c6830b072221fc1ea83d886f31e2c04b815f034b18442728e17041208bc124415f812e18443cd84650192006c13d8305060e1f841bb8379162e139470b88df034a08bc11a82371b82377c0af81a903423bdc0c68b15120a06e457541a597260054007805d00e20694404878716321f545ca82e51c910de618383050f161e6c3f083770192005422f800f03fa084403883910f6606965c9805d019218247bf8f8f1c361df4083850305ae1d420b6c6111c2d057e71b81a90da9045618283071719032604b80c905561e2a064c11501921d943a38015060a003c18387a700e6019c2848b708193045404b830706162a2406481a502da36fc58b815e834b06b458d830706162a240afcdfd060e057c39b871b0eba136c1bc415f860e096c39587170e4e10ec39140c9822a005400780730192025c0b68dbf016e377c27281e10c22156c17b84650036057c07081a50bee0b1c13e415f812e05b40af8dbe8193003c00a8073060e1c441858a89023e06b4802887f06ee0e44064815f845a377a064c0c90e6e1d843af875d0eb61d8c0e086090d550326007801500e622541c484110e761e743d087a50eda1d4c3048f7f1f1202c40af80c88823104412780671f7e1dda21dc067087d0de60318b72822b10ec3a3830706162a24296837907b20c1c1858a890f9a006c182800f02de1e9c3e287bd08520c7c3e88b731952105c1a083bb076604521bcc7cd024e070418383090616017409e87a70c7a1ac41bc87d302de1ef418f8f871972174c3e88e491336105c558886086f30c1c18483791f7d14b621d8015001e1cc4038843b0e8e0c1c1858a890f9a049c29687d30c1239443d3452d8e8e0c1c1858a890036) (ReplayFast.packedGroup 6 0x35e42408f73086e18442bd874f084a0fe42018775059e368c58f86bf8e761afa3a7c1cb0ede0f6235fc01b1efd1a9603682f5151e1d3a10dc2b10ee618442bd85750ef213fc3b58f7304361a946d2876d00ee100c21b8421045e00fc1658da30e76006a352c21b0ed624143b6421b8ef213fc3b5815b06763dcc1c783770aea0ab430884cf0ee610dc5f481cb0e4606342d5876d020a0ff420e85950412051c18e8e590d7e1a9410d82d705ca25ec42e8a1c84371dec21c89ad043626923bdc88f0436226a3bcc2ad041e038a3bbc90518d51dd61e98f7e8ee708cc3b940fd80da10fc22180fd07a91dce3b580e30ee30ddc0a4476f81c60e3c07081d703b2140c1d281d48edb3e04071476b841e0ab21e5ca3514120f2c483473b9c061cec70683ec8ecf10dc3b3476985e6231411c47679402102c206891a8ecb07a470847218c1a1cb477886010e4219fc27d47638a3a23a23b0c0df01b206ca37ac8f907aa146c4744433886617da161c2e50de909e6161827883f301540fc46378e1618da35ac75b0a0d16ae35a8dee860f17ac2e5413d824e04f4183863c8b5317f42d58e551da915be0d3808f08b1158617b8459003a06cc07f82a882a70074555815287ff0ffc52d8a4d080e245229ec561092112ae2d4801d01fa14f21abc4fb0b8d0c8601a850c83eb15bc0fa8345068232c20facb71067e2dea03fc4ab00fe0d5c0fa83208ebf33a45c583431a0918ce31984248ebb18342e3475b846e038a3acc89f117a221c2a988c88eaf27dc52a898b0aa6290a3aac8bb1142034c44e47539172298c7ef8a6a8b2316441ef46fd8ae60a922cbc6fd1c56309a2b4c5730551100643d892f129e253420085688b270b4c2c985968ea3221c73988bc8e733d2c231465985ea17dc32c87388313151c0c4474f8a92110c0d9474d8b323e7a197c7e1065e2bf4581833f01311d2630685048e8f11cc0af85448363145c762415b834606c407040818e8a02040ad45b98396062204bc03b1aee025a243c5b9090d1d1606e80d703651d062b985f68e3b004438e43b18e821d341a183b080af015c196474389ca0be430885d30bed1d065ef8be5067a2cda39fc3c107d91cee1f683c51c0512be25787398b260f9a38ec0090e3910ce219856107cd103e20788f287430e841f0473790b21f745d18832887b102c21e473589f618622cbc59707cd1c465e18b2f06862efa2dfc3bb078a2fb22bccbbf178a0ee45e044878b7e17da197c487065d0cde2bc8c2d169e0cdc61b45798af20d0c19a8b488af32d1c19e8c248ae7158c2af83e6897312e42fb45598ae615e42fb417b8ab217da0bac10d027504d6355817b02ea04d219dc5750afa17da199c71106762e0c1998b8086770cec1a08ce08e67081c23a471397ba1c4c5ed47319b120f7a397cb6f192e0cdc64c472d8bce17d4282472b81322a2c1a18b0e8e532a2c56c8709161d0bbe492872905de2da2394c335066e2daa38bc5d30afd005600a871719c11c9e3ec8bd48e4b124422f47239ee63dc2390c6191df90efe1df8d068e3f077c01186b1054212b41f34097812e107a38ec01300991c6e2f485e10afd1ad635a8da508391c662b382b2826b04d40d9471799e20d0c5c1471386862cd2388cceb170a0cdc67147038ba6118a37dc5bb0a2d11d62358abe84f7003413d445b9d260b421c1c0f7003903960d181b101c9001e25380068603116c11441d183a20c0213dc6b104f50dee23a838306f6277a1c1c47513aa0e0c4e945118b2a0fe2180c4a7060211b42888d991b2911d64e089bb06fe26fa076cc9301da302a0aac15502a20072019cee108ea00ca379c38f1b011b061c18e58885f2bec29343f7821a182417186c0844f089c0aa8e6080ab015402881b287db0fb41fb8c4b077e30a21fbc3b3076a30ba1f6c3ed189d04fe0dd813e869f0d441a784b907ed015e2178056890f10bc243415f885e057a0b0c42f02c1030e21780c2895b10bc25645b7885e16da376c42f1d351b562178a0283c710bc0f143ab885e0eaa2aec42f0ab91b3e2178f56810310bc040451f885e147a28bc42f0a2d1b3621788188d9310bc4af46b7885e2e7235ac42f15811ac62178e6e8d5710bc76440fd885e03f2351c42f1ce11a6621787128cff10bc3644465885e1192231c42f08c519662178da88a1b10bc2864655885e1a8a2fbc42f0bed06ce21781b28ca710bc0b9850c8c9f11742a1464389ee26d231fc47f021a205a10cc23d09ee086218ac537089e372a015c46b00560c52249c1c10c7d10064a78401128d10262018a6514b6102448a44038806246c20089128807100c2078a5e87ff0ffc206849287ff244c1ff890e8aaf095c81845558aae15542f785b11df9144e3068e9484370b6c63540e98a2611b42d184a90a6e1bb432e80e904350d261a48d7d1b2918fe0938f3e8b23199415843a78b220e9c7b0405780ae34b2181c5db0311098e56183530972172a10cc263043103be07783028c6716342e346198bde17942bf45df85e2063a243c4870bbd003e0078a068967003c25944fb801e13ea302c00f118d18060078ace8bff003c7584221801e08822fdc00f0d311656007859483ab003c0ea45f9801e26a2026c00f0099176e0078e808ba7003c47245cf801e391a2d8c00f12a116a600788ca8a93003c7d34547801e))))) (q (q (q (ReplayFast.packedGroup 6 0xddc0fe415f853e08e4114800b002e057a14fc2d503fb3dfc0f8c4ab1291052e0f783e10c22003c3008007011e036406f8e170a0a366c0a58de506a2115c14f827d05823f0411c41ef801e141a0c4c03b1ab9057e18981dc82930edc39f8d1e801f08dc047800f071e038c2678de4801f001c0a484cb07c2133c2b983e90a3a003c26882f70e8d052611a80070292184414e84cf099615cc268808f05ee057c7b987e50d621b242d8849103120b1c57d847d1b8a07747b8800908460cb41e6857b034f2a940d3801b035f2fd4101888a834f0ffc5c3820719fd0626784827c82bf023c6f24149811e0aca085d00304da3b9a07ec603202103c63a98f7f1f4a22d2047c007011e0aac1f0408f800e03c426584cf011e028c04e83890b6215cc0f885ce811f001c07880fd0416133c26580fd0ae601b417b82a70546173c11781a7033e06b40959003011e2a3428084ff15fe17dc2cc86ce81fb133c26580e310fe1f942b985010dfa0a9c0f8871e81e303c441180f1000e028c04e845905ee141c1088ef10e8a07bc15280ff09ad03c6003876501e20f6420b883e81e3001c43f83e103c201e43ae40ed84ce050c1854081845636c2020c7551171001e1f08041015218442aa83e900f2001c17c80b71c2224b470b815f03da12ca03cc4d10e41001e02080a90aaa0fa43088007014a16ac10881df046e08cc11681d900463bf4283848103aa20d481388f901ba146c6ed8013010210941f94007815201042aa83e901e206bc77e80070422016437a83d8800f01040548555035e3bf453c83e90c2218041ec806b03fa23a428d806d0e5a141c06c80df01fa005c08c850f00f21d7418b800701da06243f7810b0d4a0bcc51183ff194103b605480410aaa06bc77e850707d21844300831714f201ac0fe83d90eba1cb406c80df01fa01e4474850f0a3601b400b811907aa047c003805d06ee120429580f107fa109420e886505d61bc416a834714ca17f40768e490b0a228a076c5fd1c9216b43538750800f037c1bb814903121fbc3b3810b19aa2f4c62f8caf198a32ec0768cd708d20bf401480068293052443241af815215541f481af0862038a0d7c0a90aaa0fa4078855d074a06bc3a3455d8aaa03c480183a4808302a402084218c1a134428284df09c21cd41f0440381fe06ca200c55d07b109ee54d8e791b2902867bf8948808302a406280a104f602942d5874f08021204116803f15f60b440a884d70082108439789490806335c5bc8cd5195e11a47a74401846e09ee0508dc3015217147b980e3071e09ec240874f04720b3c262875d1c1e368c7d183fb1292253c49782e508011d7677886110ec615fa3a7c5c50142370c05482eb1c1e3e8c552427b8b8a038c7b980a105ea133c3f28501046a08bc13d82ca8e5f1084366872f08061d3a397cb79040e335213dc27b03b917160548b0b07c20d467788f0f07d1028605480a1014a1714179822d08fa377c1a846cd9946081c5b745c5814216ae11b88228143028405485c501c60ddc23e86cd01a616ac7d18d6d1c1e1cbc5f489048b5716ac3abc92f05ca253a366c5c501c60ddc05480a105aa0bcc5f48e0f1f4616aa1a8ce0f06a117160508b0b0a0e0ddc6f2845308aa37ec70885c504723b6411445c585aa16ac7bf84aa8b573dfc3ae445d8fc2034a1e9c04309063ce21a8cfa3120a24f46518b6f0686325a10dc3d314450286054861104363bc42bf80a101463c32050c6110a0a137c778857f1c2e1204379847b03ba38844748de50016146c7b9876906a21bc420e80a0843708dc26784cb0c2202a410d8b0b0e2e10c60ad8746874b26dc49983d908ba3db41ea421b9616038a054c0a9086202a410d83a50561121624288f705c626ca242c8f712010e9630684d10a0a15ec469421b855a02a4268860d0a0a086c17683bd175214741078f731be9086e05484d1055a1834379872d1de21204282867f09c2076424282b10af60d5c2e282f1074902a610d85ab072202a2069c9b91466282451a80d313d5086e2d587570a0e035c06e872d0146029410d82b10a1a15ec366475d926e255c498895501a624ea3abc2370b551d3e48a82e714c91afe3b888b48b5716ac1c887788b57086c2d58a6513ee22d448a89cb0bfa402a2d5c2ad056218442d5820f0e9d16ae35f82ad056215d430881cb04361304107815b1ee61f940c685ab06760ff42c08757116a29940e082e50eb91d5e44b89e11366070416d875c8d7f08d43b58f7304361d5c15882f30af6120435f86cd884a1dc43664757846a1dac071838f06ee0ab410d81cb05d62fa415886110ede1d5a3acc10913891d5e3ac876d03821d5c51e89ed14763c044df46cd8d9a21d23b8ca65122a403c526476d9416286c4f389770aa6287a3aec5fd133d1d663ac88ac8d9b234444b8e25118103c61c780f08d7f08ac58f82d28cef17f46c98dcc8b5316142d444ab849e262a10dc21b09a20ac446f857b0a0e17ac3b8875c874b0f6420f83a50ced086e156821b0eda208c051809d014a1dcc21b877506ee0e3c06b80dd056218442bd8efd09021cb441a8ff1041208b40ec803f09561ddc0d389d70d9a0f3421287670d7d1dde21b842505a20fe420187768eeb141c3b6c237043512ae2fa84aa84370ac415687730436083c11c8a99098a038c1bb81d903ae) (q (ReplayFast.packedGroup 6 0x5a603b83e102d20ac41ee860f009a2a242e4845f07f62714515890f05c615320cfc5c90bd61c920b4c3cb05620bdc2b982a90cca067c0d6856f07b60eac1f8899280df2cec200806f068631340b18bee82cf059c0b4871088032e1c672834319fd0fee1ee8325072d0efe1df8ce687db2bec29382cd0596148c7db43cb8a4e2bec38542e193a223cc17089b087530ea480982e6879310bc47d432f865e130a1dec7e71a3a31241dc8c2c867b19bc3a58d11067a349a1dbc59507f50ed62bc85bf0fd62f9a1cac60d18360e521c2c38512910e2e54580cb15450e265b780cb1795089635182250229089e22f85c6844332146458c8c822b1a8c11040cd87ae0cb2019c3b5019a001c1db84d104220e240fa81b90e4e0e2c1138fa3126a253c403887b0066032c09285fd0e1a087408a8e48876f08dc1dac211019a185470b8390837306e426e8508875f018c09e4371908609544be40cd86e213441088fa3019a0ddc3ab80a0819b07d411b80cc874b0d0c399437187c21844198c00703273f6c28240bf86e2064c05f8330858f3ee466f85a519ad0a9e16382a6826308bc386405b8262016a1c8c00700650e3e0038806871308447d1893c819b3e8c10880cc83fb02340fe4373830638ea02dc0bf00b5074624181d0837332c40dc8b7086a300a434d434b89521a6a197cd8d0621033600384f3065e03344034347835a15ba066c34b068e03345b8891d16a90d1e5998bcd004a0d1c5e3434b96f603345ea434789062f5423a8bcc865f160c6668cab18ba24745e843178bd21242189c0a7013e173a182c8a713d62e8c51942e78a3e0ea2112c22507cd0b164028261127d0a9e25d859a844f0164113427d800e0e52068c0d10d65089e41f832b1eba122c15342219cd20f9a0d7c46b08de336a039c07304f9064e273836c829f0b5c1728a188293284c16d8a64822b0b6c49c407f97fa2fcc60a807f182d03ee087810d10e501d603a88f305ce274206fc641027d01d6171811480df01bc5f18167177d01be0b48163185500b62dd85b304dd003e03a800f000e00b478e822d00de11c2039c0fb0805003e189847d001d013639d83ed07860522007cf0f009a08842208b0b00ea3b646f28457006201cc78e881f01be03640c98471044e0be412681af0d3217bc0de82c5001e0cba026cf0f04420f8440f8ed90c720f6403a8a7b009a00c45858de5060a110c22a8457055a0f542bf8317075e182c3b0814f1f6e0bcc5a5404d87c2207c76c807500620c14026832f855a186218bc5f10bce15fa182c81f1db208840188b0b1bca3c7422c845706090c4e40f8f64860b037c06c82f70ab6003c3b082c59f5a09f41628238837b06f424e894b092e2532160c2c106a50ba647688c28443379422a8a7b0442064c2388ecb15050a76305857e835f3e6c14e81ae858312d425c427384e60aa20f8c7fd03e1088623e82e914f6064c00c847101ca3da48018e3305820882174ca7b03260ba400c422183de0884113830510c50b0640f82c100e90ba64ee82e90ffa07ba174ca3f016e11c2160cdf30d6e3b72152c8dd0c8d0a8e2698716853b3e6c5c883c11a8d0a4651c825712fd09e625684d484e30dcc262426f85ee1d020feca6d03f909b62cb8d13076a3462113c94304ba293a110c8b704ba21ea10dc04f12a508161c9837503fb123c4d08f1283e30f2451741ef927a076e12e8a3083ab097453041d38346061a0dec93d1466126451841af9a4e0f0c69041a788c21cf20c9c00700e9057e0e9862108f105662e7855f0ac616c477840e9850603a20a5c029069504be22a82208217149413c40ff8176089a06dc0250d7102ce0e08f3e8153001c148408f800e064a040c2050cad01464e889b1139606f4479403392da24aa008ccfb19c60f1460c4007800e0e4447380070722233c2838011046e1f92008c0070722141c11b8007119e138c40783910a0e00cc26784c11d2609b430a8f49009202cc0088051015210fc117902108ba0fa4295832f146a282445389b91e0616a2028c0071e9202cc1c88507099e185408585f904e610fa008c0071e9201244c0400f9f261582003c007011e03fc2ad800f09a20bdc33f86111c2e120428284e106ae0b540fe88e6801f004411b812f00a2003c00884cf011e3714391400f800e03fc2ad800f00a221fc15480db03e6023c0f8812f001e01440408f7300220ddc7bf821b045e0b2a097c2350021036e040838f000e03fc2ad800f00a221fc15480590c22004427f82f7080216c2040c6b500a3001c047800f01fe156c7c989808023001c07f855b001e184404786f30a0e120470b850509c2401c008812f0256254c26b887e8023156c1bb82a900b21fdc373801100a22254040822d046600fc1668905002a036a040c7691ee60204167411388b20a9207fc00f011e001c159873081b726e41e58a2e801f07bc0a5800f07c2184400382f7014a035c04e80a308b203740d980ff09ae141426f848101b61bcc300808f022611f411981dd06ae115c23d875d04fa0a740ac84250c520cac1e681a68297001c1f0800f011e11f4308850509be385c0a581ef06ee1bcc300815f04e209bc0ea81db08f618641de829d035e15b411c82d503f906be281889502262a3c212801d154a18a419583cd035e271414fca4d1162243c1748a5283fb) (ReplayFast.packedGroup 6 0x26d4242810f1c5201bc0828438821f095c46c402d846a00b2029c17b158900b611b82b300e63dcc016810f0022012c0298015045e11dc08a8445088e1104513818d044a241208ac4770229014e016807308ee0594223838d01c2289c029416582b6185c1ef83d104f1045630b8f73144e0e4c08a80b91ed62412087c23700e62fa40088f73017e241400a822f02f502fe71c821d1cbd00b611a82b3005a01cc05f804b045e0ac411b84cd09a615cc43f8f731be208240be82a90c1e18da05fc4d3096100b611a82b3046e133405f84f105620bdc26985730b6e00b40088073045e031443f8f731be2273c104848d05521c2c026890f00de059c389816507f502fe2698073016e12ac1188273011e18d47d784ac80e708d4039407f97362e9419a8b8e80e700441cc810f00e62e3403f81cd07ae11dc51381a70dd6233405f832a839b13f44098541102e14c40b4c41705c20cfc1a08bb880ff00440398399021e2e340648813063a01fc15583d708fe167c31f865b038204946ce407f821e0e6400880730192012c717860f099a134c5c682b105ee00b42b9826f0b6e3d4c11b822f03ae05a2039c10f019201cc0088399021e073411b822f03ae111c220857b00fe01dc409801b0802205c31f83bf18260d0c5a241cd8732111c22081cd046e075c03f41cd80e608bc1cc810f046e0e2c222804b03620882039c39900e60734104860f099a134c2e984410af6067a0e6c399021e01cc307820900960ac40bec4cd09a60bdc2b9802d02a501ce1cc81d7046e01cc0e6841b00ff01fc0c74073872e0d7c1b3810f099a13c41cc860f03ae08bc11b84d300e60ac4220857b07ae172403b858d159a013440b40738412183c17b8573068e09bc1548589088e01ca0bdcda70769043e1cc810f00222e341f683d708ee12c2087cec300220e640bd81f308060fc41188dd7072e18d4087817d158d100e10e8ec287e3241400a817d07db223405e80c1065907ce17c84d3099a0e5c31a84ef05661c0c0f982ac82f70e641f883ed05f2069c1cb8da70c6a13bc0608231043a07a426d8dd71ba21924158861302f50fc6008839907da0fc41cb427588ce09d416243f19b4e18d410e81e9120a005456383d705610fb617c84d3099a183c1cb863509de03040f684db08be1bec2e48433082a19221ccc0110736153411783991a120f8406480110af6105c155847f084e204c2cf8287024a182460e43c9976a080463a43999b4e0e645c683b5895601642298fa8870f068422442c9946e3c4a162c411048d0a46101820716c9054e2db819e8117022c42d40118022054c23b822f034e119c746422180ee204c110863f102e308c27e4221a05a204a0a9c1df004600440a984770442184c2ba827884e7073c3f1422184120aca008c235002217cc13981531b72004411042738022054c159857b0c1e11041f8838704e617cc31a824d072d09ce15681f30be509b6262870e84430b1412d825d1091043e6d3848f0f75004611a823702a60044087857b0562088426684d30ae60bdc30785b3086215ec1ee87150805043e008810f0443038c06a410f8412075c00881530c1e110422385c903920e1c2f6858d033e0a44173804d00ee01fe08c80f5031900460a9860f09a608bc0eb820908ea369c25582730dd2091c124857b0aea0b240cf81a9017605bc03b83fd1be200444de8a39121222ac303901080230e5c008854b141226e408782dd00fd0046008847307da0f245fa8221077a1aa41da826d01961c22258c22f08e912b610f823101c6056c15984d3072618d4277833b0b1a3d4c25887ba82a708bc11b8152893b00d46a68f3301ea0b2a245c2570fd111ce4d782d911e1054e0a980e30726369c746443988e6095c24582d713d210e4452448b913210e44d544739cb21b0c320847305ae25d45f0888088e721f421c895a87ff155c12b896310fa25745fb88d887f72ff46098c1f168a1c245f943f39316095c53041579b4e02dc047415381aa054c2bd8f1f0a82170c23985431bb61c542d9851b07360fec2ef8da71aaa055c1f983ff091633d21fdcad30b21054e11a815307963c2c1fd804d076a1aa41fe80cb108e209c6358fe105ae0b8c425883b1cfa1fca0a9c47701aa369c1cc8d5501ee12740eb820908ce091c12480bb017a11e40d38589070e054c20f449d905a0fb424e44ab9b4e01642338869048d03de01d8ad301ed0fb61f68c01050e32521f6c2810506311200dc01b120a0fb4026449d970a33dc10382c4891b15cc22e448b89161234413448b84c226d222ecb1f1bba03cc154438b88ba008c04c838b0e5112265378569056111e60d481a1030d11d615982b103ae0824139cb1d04e50a3e6328b8719ca32043848cfe81ef092423382470bde17ac20880f7051d1186005811908b203dc154427388ce091c0d682730821117617a8904868b178c6c542e197320d14693405185c20142218c4ad09e217da217cd091ab228c220bcd3f1a320d0c5d643878bca0e1a0e4c5e30391055e0ab8afe864b0c9429e440388e61994544851b153a18142668489005905f61eb82b282ef05f40bb81b283cb1aa41de81e517e9002e0058f2887f728e4130884487e3134c22f85c887b73ad46b485251d9d067e269819e85930e5c717407383660b2403943ab88b20aa2173c3cd05cd))) (q (ReplayFast.packedGroup 6 0xdd4194832709f60f7213ec1c9083636ba137ca0f05ae2712135ce2f072e033420d830883930bc420d80cd046e063a0a3c133091d03360a38237019a0bc4307841b0b9a172c200847b08bd051e71782f10836111c79a826e819b106c30782f1051e172c13e853b03920f7c3c984631c5e111c3508f3504d603347a98e211dfa07b413780a5106e06e406a40cd9e6a111c0a380cd06ce1954783428f9c5e111c20d8f3505e208dc137c03b04dd09f620d82f1039209ac307857e84d70bc4307841b007a055c3c983df0b9a145c32841c98ae20722131c6bb003e09aa113cf2b1cf223ba112cc9b193e32845568c96841b09f41c94205824a27620fec127115d079609387d683a3003c07141a18ff200420c6c5fd0b5d06262f2830682ff110413e8a9e82cb083431a415789a2004208acf7b07e102d61b0820704062d5a00dc01b02ae038a00dc189039602941a08189014a3dcc44a80b9000e006c54f89ce8037062444a80b502ca02e41eb832d003600f45f483770556001c1788e8d022a05fc19e85330759062603b801a8303178c294416582ae038c00d800702ca055c43f8f730036060410482390076076403b800b1cee3a440e5818d17d207f41808189083a0d14113418983963dcc220818c8303006c03b82b105d63cd4005820903120c7a0bfc991148e29642a989fc82af006c094c0a500ed04564d389c3138e154c4b040e7839e02e41c680e6821714544b540d784ae2642016c6070165006e0168237003501360038e8c8037042c01682090036035c74b86e30b9a08b401f83250099035e00d810b005a082406b80a5045a108c01f8afb120a013600380c514520fec43b804c81af08240858433049a006c8028e97005a07fc05281d9045a3bb401f80d7039e183c20a80e7086a0c5c17380b5019a0ac41498115000e26d40628427091629d46218bf5077a0f141dd8709191d04562a680c5084e28a41fd845103ca013206bc433049a0ff480280070752178c30582b105260aa41e580d7090a0ffc4da40d78a9a001c2138a2908a20794538401b821600b408a85cd007e035c10480c5014a08b420b801b051e001c06283fb04c60f045158995009a1d7c2d084f71a0d04560168115014a3c9a08ac441005a029408583a90c160602085c2330059016e67f8d0318ca3404679805b19f9040e35882a70bed016e27b81d0805b00b47b985b910fe072c21a80e3000e2a7a026c00705d100b601f80070022040c2be85750556082402d80e30216173401f887f1ee6001c0ec804d039e0f5c139802d00ea0054746404d81c6042c2e683771ee6001c1ec839306be0c7408a8365079a08940268905053e0d1a08ac0e3000e0e4c18e86350682068411c887f1ee60f546d1820503fa17ac28882cf022a05fa085c4410751016e081857d0aea0aac071803f10fe3dcc104800703b208ac0ab83a300b6073c1c683d701c200b405583570251016e2ba83a3000e0f641c9805b063a1ce417985931b46042c1ea882f06750e8e0038441153e0f6420f842500b6121c41783a309cd05fe51588a7120e26e450489eb145a06dc0bf410387c2073c3f180e101c611041ee803f0412075c281800705621994081804d075b261412b8a4e875318cc20f435784120eb41d4874d06ae3d2c17944398c4e128a219c5e50bd6171a1dbc4d90ab10c064d08301076d089e6fa8301044d10c640d87db0141109e00380c509f226d41314417841208b412342a38b820a8a1d8c4a907a504a60268a2b1492293c4f881291481045619b8015067a0ec40b181151369104648b825711c1103e24b856a88072fe463883bb18d91006229864e84c7098c67443f581d22db21f8cbb7040231da1efc5e71d390f4e23684c71b1a361a131cce71702318c1318c7e87a3274420789ca8683001c1a080e2879325a412b89e2868329dc070424f8682093a0eec03703b903f603a8c6b1396245453180fd11690c5e2e38317044d0efe1e4820704062d7a1dac1e90c6907965fa83bd094207921d2c34f07e90e2e1c58ad0838f071c42a43998ffe20a21c5c2610dfd0e1e268817c86df00d408c436d916e09843ee436197120804633435f8ece1afa1abc5f7092216521a3c96513950d0612d8926849f200c127880c865718ac653432580ee006a151c4cd0b7a0a8a131c20104c506760d5819c863b13ac192426389ee0f4a0cec19d0ca5021e043826285c3182c1ab4279804a0e92137c5db031909b60f4883e846307a412341fb83be008c232405580aa07ea110c9d105b626c20f9c85904c2299a0e6c9cd04c220a20d3c36d06de17941c3419f90b60984534417d9c6200420b7c80b10da25620b3c1eb0a5905966ec801082a700347d9410f843e10fa04bc84304c228c2039c63504da05ba037c6d5030d015e107800e80230044007820f002100b621a8056802301cc3ad8235046e004423b8073005a056c2ba857d04f1004611780731ee600b40088df102ae01bc0e7838d01c202d406680150762025c20d8d5e812f01dc4da833702c6155c087406f80e608bc0ab8471002201cc016815b045e055c23b84cd0ba60e4c05c8f6b1ee637c43058209055615ec03780150762054c19e819f136a0d8404b833702c60456143810e80df0e4c2e9860b06ee13c421884630b6e1634192806f1efe0fca037c9b50aae) (q (ReplayFast.packedGroup 6 0x60c2e682ad032205ba01ec1dd08a611f4710822d046e08cc01e805500a6074c01a85e903920a841668889030605cc0bc809f03223aec0fc8e7706c608940a789d080ab00f4004822d00aa17bc124807c80ab0c4c22e4053806a3a4408d8112807b0acc2ad81dd08ae11542298e21045a08dc11981d3006a3a4403b836f1cee046c79a8461030605cc0bc8acb01e6195438085cd1b4e09141d2859b06750056108805300290026444809f02f205cc04589ff046e074c01a8ef102260024007847d03ba00cc22980548013022c44482370902141c01e801f02f2060c11981d3001207ec07c86550a823d840c880890c56297c6658cd907ca334a004c1d304220024502403d9112027c0bc8173011627fc11b80350c223bc40b68505007a044c1bc8033011b054c1b7408b911205e40b982371de2120428381d3006a0dbc3768f3501e6022c308816d0bee0da4061408b85620acc104846080fb27fc0fa81d3006a22240bc86ed007a08b41198acb02f205cc0648813046e074c01a81ad00fa083c046808b0292046400980c3102e0c8c1b38533067a03520a4c08b1026205c299832302d2035203ec1ad019200d473b847f007a08b41198acb013e05e40b9881303b208dc0e9801f0116064403e854111d2205c1b78f35022615dc1d380c30b3e145c1608125044a0da41b581a71dd2052203ec5e30bd217bc03e41f5830607d20e9cde1012200f4075822703a617b42f382f904661724131808b046e204c13c8b2715da0a0c586427985ca2c4c2d08b1084c708cc1168091007a03ac11381d3018a098c04c802304f22bbc5738ad50e120abc1078a8684f302642f685e70b920a3c13c85a50b4e2c1c0088b2c851f008c56c8b0f15e61c24157820f151509e617c827915ca0a0c1e4427980460bd417c823d056e25ea131c03d04c60262138c2b712b9098e011822d15be08f40628b250c462a4c007820f1601089e2fa85e7046e14120e9c5f50bce08dc28281d283eb1b6479041d3846e08b411981d314420bdc6b2802305ea0be45798ae716062c147a08ad683a7388401181df1e4608420d7c02305f2204c0d7823d15c62b5457084f704aa18920d7c2f705f2167c011819d04ce2a1c5788aef08d213dc040419d85ea0be4408897883230b1c6538ca10b4232920c7c3ab0552028c43f415580523a820a6ca3505ca26e20a5c14d07b60b2a0a3c1550d45036674586bc819f019447f82d711e5019616c82e313610126012834309ee11a413c844d065d00263838049001206740bc869880c30cf40ff80a7107205ec117822d067a029c02c835502d2259c0678d49177234ec5f8806500c21a7a067c207092a126c5dd8ba706922cfa053c29118f1023604381830b9a15ec7a28f1b0b2101f62fb81611d1e064200fc0d1003e336c05380d1007e007c6598b0519b60bc40ae8bd70296333c03e80c50396000431886971e622df4007854701b201ba03ec0d1007e007c6598bd7005206bc66d807d0c621a5c798831116fa0cd465f804f131d01f6068801f02ba2f5c01f8cb305e208e4736800100fa032c6648b7d1e9a054c7b2818e803f007c01f808d179a32c4043859d02ba13dc22586e10c5e000406280cf08420e6a046c03f003e029c658401f803e0234053c0a7014a021c4218261084228c2053c0a7014a034401f8087028e0e541cd414783ea39ac19c408d803e029406881d3010e0234306847b03ba141403c868e811b10bc46d401f81a206bc2ce815d003e2f54014826b198e089c63e80d1010e0f843058146803f0344178823901a206bc043859d02ba0a3c26386e10dba1a5430e8f31003e09ac599800f03fe082c5e3848309ee127c2b383e0803f0a3c0e980d1011a0a9c0e982f1031e007c78a82a3091e098c1d98cc2803f074c79a800b007e16746b789a31cee17ec6fb801f03721be2046c1af05e216741678f4d097a02340c48d5f031e09c46b78352851f03440d781d305e2167425284a7053a0a3c1678f4d0312357c0c7800b053e09c46b742cf979e330419f84f514a2289214fc35319890a3e14e84a7094a074c06882f10b3a0ff40c48d5f031e002c1388d6f06a6330c66083b3051d09c61ce851b059e37dc138429d894e074c178829d054e063c15183b3053e0b3e4208f1519850a9e2ce8f4d179e0a9c37084f708950a9e043815d0c5e000406283e100f237b214ec4a705e2098c1518f4d193613dc14e8007149d0a8e178818f198a0a7e2478d6f007639da131c0d1035e074c01f82f1010e0ff40c483df031e098c78a848f07c208940b0858f04dd098e2ce815d07c635bc20982631ced0a76427826f0c9609544c2428f88de0cfc27a830e84d701f46c18e791cd9074e17880d103920a740e940d1807e0bc404384d100220344135829f051e0e6a14fc29f09a209ac068803f054600244c742a3802201c4024804f045e3a243f080d4853f021c268826b01a200fc00882f1051f151c4e782a307c109f61bb81f1132e10ba135c00f01a308dc04384d104d60e6c217803f05e208bc73e84d1002207d464e80d110de209a135c087039602941a041d3810e0f820e4c5e316cd062e16b8eb6819b06ac0e94087810e0724307841b05e212042e54087819a106c2ef8e2f04d6072406684470c1e106c13e813305e21e4c053818b0b96021c0d485db0b16) (ReplayFast.packedGroup 6 0x8ac62b403b805207fc01d8b231c4231dc053868b0d2e1a4c34886310dca1b7c792800118ae057411580b502e60a0c7998c58806f03340ff8037040e08047d1803d17f200ec71080a7077239dc638403d861a04141e2840300f6029a01bc0cd006e3e8c01e8b4f078a0eec053807b176100f60ff803b1c42029c1dc8e77176100de06681ff04063e8c01b8b410076388405383b91cee2d7201bc3c50776029c03d8b5c805703340ff802b01b20114101803d16620f1401b8f0d014d011606c80cd005607fc59e80371e1a029c02283c5169d0366066802b03fe2f241038201006e3c340538045078a2fe2066c1ff019a081c100847d18d903360ff80cd040611f45ac40cd83fe11f45cb402b83fe033406c80b5005600f459e8b4f046e388408a80a7045a060c1fa8b6a807b036405a81ff04062cc45a08237007a08b408a8007014a13dc24e89b481b303641018233166103661198b3c805703340ff802b167a08dc01b81151e1a029c11685a307622daa015c0cd08d6080c0158b310d2208dc36f822d022a2b245a940cd83fe2f241038201046e00dc1198c6718ee3c3411680a718ae168c07484a918b2060c1e98bf88133168c6e5844b089e126429a407b8a361942027c07b02a9011e0f684ae808b04a4004403182c203345a2803101921b42018c0cd168a2fcc60f8045182a00c402780c900e101160228c2109ee080c19a80470132046c11e86d30dae2ff430d86df05fe05241aa84c5182d03360228c210092307a064c03f182601146108c1f019201245a24045983e300c06680450ff2304c19a821b1829033602280d9000e06846014045968a307c10380e51c62304c06c80c5008a0332072c3431c62304a06cc04d012e1394421804d046e08bc5de824901961b445a240cd846e2ef2064c00f00d6254c6014099957a046a049c1071805020605b821d0461019610e824b0bd600ca02bc21d04e9010e10e82cb03520362019c21d01fe0b440a881d7003a07ac1624025881201d467a4023807e010c04c85f50bce0be4019809103a608b4075806500ae08dc28282330046204c0d783430e562a1c1408a7e804700cc11985f50bce010c03282370a0a015c011820301320bd417b80c5014a0ac42b38025152e190c5454065806602440e980eb045a08cc0328af28067020404982f5006606ac1158af30192273c06740c9810200cc049822b15e6039417a8441019201dc0c840c985ea179c17c80cd003e002c1d088dd0451024e17c8033045e17d42f380928103015c04040938a0a0e2a040c2f705620be417a80331e26010c0118203090602642358567045e197c54b8a9109ee0524726849e806700cc00380c50102010c011820301322b5c5508029012608d410c8b0481272a8403d8023047a0bd417c8af3019209fc5738215056e19844ae862f05c6024a064caf315420bd40d181ab05f22ad40c38163136a155c46c4033810200cc021809901920cd44c7804f15f1032617c804c8067008c0ef82f9042200cc0ad80c88103010c04c82f900ae020454283430099020602b8023047a06740ab8235010106762fa85e700861414011823d0906026423582fd05ea0bdc17c815b102606742cf8267034e29f454b8a870c5a198a0d3c5f50bce010c28280990046188c1a180cb01d606ba040c099008611ac011823908ee004478884f30e560204545415785aa0bd411c815700f901960e48ad68087026402181a715c208b455482f905ea3c4c5908b0f045e2ca40e1859d00ca09aa0e1c04305ea01f458740cd845a03320d3c1dd0386069c17a8b29046e06420eec043161d070e0218b0f004608f413f82f505f22bbc15b8970834f084c02184c1034e074c11c41a78982084c021802305ea0be45878abb047a069c04880eb03862bba0e4c023047a0bd417c8ab515ce070e1408270834f08e4021c099008600a401182f5046a08ac5948ae108de20ac330865d0c5e1b6c7958f1711dd010e1198aa8804b010c012846b09060d0c21c419185aa03340674189814a036c2dc4183807a029458f41798e4611e441684c9049d05ce2d1846d062905a60b4844f07a505be12d883c82d311b429b8c6f0d15058601f8c12829f0dfc7c8414988de365208dc46b03ed03e630780f8815b102c05641198a7e1222089c4fb115103de04380f681f3163443c40f78396029400f820f0681036e2a38f72809b01341b840d589a201e42bd8ada818713443068330815b070c056409f841a141a00dc01b0559023605b84da8113181c2fe8a68804302245a8802118aa00fc617804918a50086010803f00223042022c34308d6030a010c4f301122d440468c55013e2f1401080cb18a6141c234804518720124617866704f630f2061c2590006036a04fc039011a3154629808916a20124617408d811a02245a8820718a502360468237178902360448b5109e6032c0468bfb0086314c11784831e722ffa046c08d01122d44065838e811b0824608408b80a6216a044c00f041e3042042c61517d501f60a7822080a709544c84009801201f401e8035041207641168237046603dc124808506e606241914035801200d4444801f033d00d6004807d00a6222401a803d0b3a074c0bc808d0422150437688e9048a015628c816080a708dc11988890306064201ece21001208dc119803d1112)))) (q (q (ReplayFast.packedGroup 6 0xe40018001000e2adc30685e10022096c42d8fd30fea0e040b78083157100e60088003000e201c306894f0bc22a941c0893905b602841c2893c8007003c011803f000e004402584d10072000c30a84e50002159c0d8862b00c1012e00886151c2d011638c80008073001c4038011038a18540008e17098213444a782c3125d00de33c868105f500360ea8948800300044a6800d04b62162006c001129a001c12e8a66800301140068053009e008c022800d0096014c000800f002202dc0e780e704e601641908039013a01348158243006e21cc453803b066d00de00381db000e004411d8067066e0bbc03f815f07c6108c01b89171236243c24d84051769014e0078be90021013e006800f000e0044027809d009a17ac277902b041a07c474b842507f208cc012404f801a003c0258011016e001c0e880e1011e0ddc0da808903aa369c18d821d0d96033c3448d4a809b00441168df8809700340258023127a003c0088273039e02dc44a88d710f6250c190803902120cdc1eb83ec809700340078011016e2254552400d80220034403894f00321394134816d06ee130426784cb0e8616040e2804b041a25246d3821d12720b6c21e89428097003400c801109ca09a41bb880711aa250405781c5127a0f5c43d83af1289003600c801109ca09a41bb825b10b61f7400681c10006373434286870c821b1c0f28e5910a20f5c55b4045808a00ac022804b003200446fc8213001e02dc305843b112a033c026894b10f6235c49c8607036e050c17d86810cf20afc15c85810d9224d4133892e809b004421d800f016e22540678df9009a097448b8a150046050c12e80111bf2084c4e6833b0b02163415f8a5d0cfa19341ac8a4e809b08ac366404580221394022804b94ce09744a64045802213a42768735070e004427684e909de13942f5811305c2006400783fd05aa0bc41768045086231ac0ea4045888236e201ec1e113f1009e0ae8077007618ac013403b82ba00dc45880fb112100de0838758804f15040104011802200ec4cc8603009e07040138037075a283402240278076009c1d64029820e0b8c7f58f3d1efe065402e83770e0a05aa013c04f0382004401d89990c06009c0258551024a3fb40224027804e00ec1c580290aca00f420880a5003e0bc406d8f710412075c230404b8076042a01ec023004e00ec01480110096159401e840d080e0fcc30785f70b1a014a013c0270076035c534403d802200ec4cc804f0c06404402240278076009c1f98fd308220114172827d1efd009e01d80111332013c0e08027006e153c0908044806f295c12b8986804f00ec02783c7004e104480783ac804f004401d8999071600dc026804f03820e341bb80c5005207fc02282e50a5e0b0c3628ed5024213dc34185d70bba263452286ef1bd602c41fe8027020a062201bc03b0716013c01e8411014a038c022805d006e0eb2029ca5d04ae2622027c03b209d011681e89cc807b00ec01e8257110a403c4c2403d916e403c527403b800e0f3c1cc81c1000e00ec01e84c109a20b0c045403d800e00a4008804b010a141c01581c706ee3fa4045403b8022088a01bced50c8a05d2015c4d10e91009e34286870c821bdc356813b0ad60d7402f80688023009c003839900220954015885501aa1f7442d884f0bfa0b94086849307ae2142015c4370186001c42d8fe1109d009e014838b004e03dc1c5801104ae22dc0158a57024e10ac01381c1139a245c08382e300ee03247f58f5505da174431e8a150cf2050c30f823f057d00ae013838b0022095c45b89cd0052293c07b891707ee0f5c1f940278022095c45b89cd14d23b5434386c7004e295c1eb83f3015a293a013c01104ae273445b8a691daa1a1432081c1024e04e40868a4e802325840148011071622140e0898d0c0e013401582fb0d0e1b1c36083f30c0e26140868493004d00ae17282e3132203dc4704029872211c2008c04d0022001c40a837706fa09a427189828023001c40a81c50022071c46a88851306018c057813d004f0f5c4c34011800e10dc008805309a23f6c46f40119efe004412a82e512c1004621b80070022216c268860d032500460038f7f001b0b94414400587f21022000c1ff001e0002001c25b10850006066802b005200dc01d80010406000c11a811509ee0d2c1158b528007000410180cd08d600ec01b802b005207fc05a8003022a13dc345835115ba1a3434986910696113c5ad86af0dca1b7c5a980990896029c2d38e211e1a0efc5a0800d07d62d7449180ee8007000410180cd08d600ec01b802b012207fc591822f1c02013c5a94001807600dc01580cd061a07fc7d1803d00022d8c008822f0e1a0c341c88010800302d45b08029012207fc345868d0d2e35ec31d8631008a029c7108f0d169e381400680270002000c002825104be04441a88281089a2db40f382931ac5011634586910dbe1a4c37286970c621a346bd802903fe05cc0228d911b960a0c5a7825f04a611345b68dc5012a115c0018d690526079a01ec03b16c200dc01580cd046a0454345868d0cba20ac1158b6a80773e8c01d80a703fe374a01dc20704020334015803701963e8c01d8bf901220c340ff803d016a058c143804518ee00440bc80070fd9011614385a302d100f6014823518ee1a2c34b86311e4a) (q (ReplayFast.packedGroup 6 0xb740278267002208ec06280530d0e1a0418586ad0cf2066415c8eb7057a084c0af85d70bb2369c14b81df0e1a092412380730352098452e8a4510be35541ad405385ba01346bf88b8809f099c33986710cf61a0415e85d105f5013613382dd0286013200dc26705ba050c00d8079002a0124026c1b7020e049402682990bae3afa026c26705ba19cc33582888093099c16e8143002222dc0dd8f750d0a1a0433a867905720af410985d70dd2077c14b401b8046099c14982dd0286004402481bb009a013c27288b706da3dd400d86810d3a19e416f86e8809f008c026801111be0db400d869d0499013600080110a7614e426c808d11be0db2024c02304ce0a4c16e81430022041c092830b007e01dc1c380490b6a14ec29c83b68093008c008816d036e050c024801b00ba1a7409b86e90c7a084c81c4049836e0ad404b804900c6031c5408ab302a609da024cf7510ad00fe03b8030807b0b740a182b505e600f4535803313fa099c45d8107024a00c41858eb51f9e02240038ae9018e216a019c00100220aac2ad8032807b159c013401f816e0192005c0230022005405b80010016225471980a900da151c3b084ef000604b41ec400b8046007c0088001002a002c0e580b7112a38cc052806b0a8e01bc1c683d7026a05fc0c4400b8002072c00880b71d4a07a40f1810f0015007e0118011002a02dc000801f010e022444a8e331cc6017403685470ec2047c01e8ea5043e116201ec08700fa3924020401f802a008c00880b70002007c44a8e331cc601742a3876106ee047c03e80f0805f27dc42a891514c60fbc5094015802a073200ec26113f1005600a801d005e0bb404482eb00420db413080491fd5005600e802f05da02241758021007e0db442b89f9002a3f3c092805d01be1a12017c03f002200bc27484ed003a0b541b6803d00ba01340ef804f13f22e8c0928a670e6a0224724404f84c200f402e801d05aa0db442b8049069900f601f8009002a00f2026c011009a091c05e898e809b08ac00e403f8022007401f8000805f00740008011005e00fe1158ea4805f007416a836d002200bc01f801f033e013c42b8833107a07040268f74809f00fc00f819f005e007416a836d037e098400889f9142a3b4c026c26700971a1434086750cf20a547538ef8807f00bc00e82d506da0084083803d04c227e450a81250286099c063830b0baa3f3a01ec021123e007416a836d10ae0124419883d01da3dd2017c01d05aa0db4008821d05d638dc6d38249123e008405581df005e005442b8049106621347ba842d0d0a1a1c0cd8675028a0a54429803984ca1d32017c20b000100761b68011007e005400e8021020e00bc38e803900ea10ec06740399d7200c2017c001002217bc017803383ae0132017c5eb06da00740108107007e0004008826105c627e457a8125018e00cc50a401d86da007c0cf803f037e3b4c342864104c2012c00a802f003a00c2017c01f00ba041401781371d2200e408f8125007901360f48ea5043e173a025c01f007e0054000801100fa08747318ea5029602f441b8478807f00fc17282e310b6007c3fa403f86da012401f805d069a215a024c00100220494093883304da214201fc36d10ae181c0008011001200841718fcf01261a0433c803f1b4e076404b8319072e05ec199403f80020044109821d107a050c15c8267106607a41084015801200841b682e3002a024c4448388802b08ac004802105c60db41308107000200446d38ea5148a27e42168125018e28541768077002900d62c78032802b0db40048021020e000400a82108043245c13087f4802b000400881e9001202241b680151066402c3fa401596860db40318096801300445f4801f0096067c00481cd004200342998014804300445f4804b06da0076086800c802b2d0c01082a5181e303401f80491809002e108800080130004108802300220004025800903d207ac00f81d903ae00fc0058003070639dc079801d008601f400a824109b605dc1d3836304490056025801117d2000400a8096803b008c008800100962fa400481d7000639dc0f585db00160e0c01a81d903da07a40ef801f05aa1aac11a8185045603041a7801d097e237438d804c803b0f9c00e81810e2e013639b862b0245007601180550a81002601181eb003e2fa42778245096e07640eb80090016233400e86ab0471012e0088001003e012c01f82110a8218ac0ef81e919ba32d45bf8343029a0c12025c02302da24b42aa874707d101060208890808b021404f40398a820caa00cc00103ae0044272802b007e08440f681e903d6140411a85b1045e051c00a80d2801b0034527400f85c60b5c48b864b14290036130884e8007059c2ff4001801e0ddc0018001001a00e47bf400f801e000c0088019016e22540e8804b009a08b40018039001e000402280111b4e1b34218404d8006006411981d08097003c00180191d2e0744008821d1c7217ac11982d08073003c001801105aa00e400c804b1d2e02fa01cc00f0071012e00880b7112a033a01cc00100060044106839b0172369c44a821d019d000602280030002159c0088019016e003c44a81bd03de00e465180cf043a05ec01f81b88073000c00c8011039e003c05b823301c1000e00880030072012c6d3822f1c2d012e1068e1e8073) (ReplayFast.packedGroup 6 0x27cc2c28f970856153c343868103363c1433c8196803b00640018007000a005c00a801b003e00840db8089006e000c008800103d21ba4109801f000e001400b80150032006c0108e5d0039008604480010022245c48d88fd123224440e083b51afe10ac2a7890d1dc61a0200fc01500060004008801f11fe020447e401f8036006400180010022007c0f486e9043a285c50884291361007e00d8019002a27ec4f98429134d006e00c8015000a000c0008011003e006c010821d0dd207a401388fc8043000400888ff142e27947cb81e90cca1a14132866d1362041c10b401b803e006400a80170006001c00280890002004400d81c105f623f434081e90cca19e45ec86e88037007c00c8015002e006c001401f800a007602389d08037050c00080111f2e1a1c340864d0cf20e7c72e82130dd207a44f84019802a000c0028001002221cc44e88bb03d21ba4109821d11422abc72e4015802e000c00380050112004400a8873117606ec4488fcf00921a1434388a10cda193410e8891007622c42998669051a00e44594015824a005c0018007000a0224008800103820bec34286810cea19e400c801b042600547f589b11cba274200dc0110002000c00380050112070400b82fb0d0a19d400c8df909d2006c179823903b2135200dc003000e001404481c1002e0bec342867500221ba400081eb0032028c04e84d7003600446d38df909d236d404880070112070417d86850cea1ba40ef829b0bd602dc00a82f3003a073c06e828b12e60094204810106f50076011850d036600c42218107138d006e0018007000a02240e0801705f61a1433a80110002006407a82f3006200ec00a4019843a38e437485eb03be07ac14a826505a615240a884d71ee5005e001800100220b5400f80ce800b0014008800100060154067859d000e005400d89cd112206ec303812505f61a14320803b1ea900560678007002221cc48b88ff11e607040928f7504ce1a1434086750cf20a5414c81df0bae0aec3744005802200040018055019e001c00283b503d200cc374824d02e2084c11785ef002a21cc48b891911fe24340e08f750d0e1a043638679029e38d448a891310be03e420a81171f9900560018011000200140f486e9042600cc02a80cf0b3a001c00d89cd136206ec7ba81430d0219e415c8265063d00160088001000601544f288fd113a00a44d3400380060084002859d00360732002c003000a005400e802100ea0734044836d020e0494059401580060db4001802110ae00144198075039a041c092802c8027014c41e40058006008400a800100220db40e68075020e07a409781d9006a15cc179845d0061000e000801109ca00f402b801707fa000c1da81e9009a1064097870d059206a40d680bb0032133c00984810009006601183fd0ae615a438583a5081218540814013899e0212001c01700a20ddc02b80cf007a0044272802b0562010400183d11f1600ba001c011000213940eb80030026006200bc05100ae033c01e801109ca00040eb802b0006004c00b82b101fa006604280710031005e008800109ca075c001801700560bcc0ec80cf03d204ac097870d045e0b240ac81190ad2021424089730e16016a028c01109ca142c30a851300ae247c01e8507098203f4028811d0586011a02bc01109ca087471b81a900ae116c11a850680af0004008821d1b4e083430a8e170996133c272821d1c6e1c340d481ed07ce19642908592809f008c2aa816d0c2213942bf85170b6207b4098403d804600440b684cf11c6155430884e5007a15fc28b8544808f006c48d403f804605b4267855509ca18442fb821d095e07b4386403d802206940004035841207640eb805680370004008803f00360bb401a401b807a00fc00d8011107a09840268a14807b00fc01e801b000200440038055019e285c50a81bb1afe1a1437b8a09141e14c4207403f807a006c000801100ea2864535821d007e067c374804f03d227f201fc011043a000438681df03d227f45d188ba807b008c00d8001002200f401f807514320874027819f09ca18440b685550e1a17dc2678046809f004410e81bb000e38e43748a69011222ec2f581df1eea041c09286850c8219d409f829500ba099416981411ee602440b5403f80020044471803f009e0156176801e809f28544508607201500fe00888e3002a00fc027805384c22852027c2ed0876163c27684e902fa0b8201fc01111c60db4083883d05da0b8c01f403d8066000400889e513fa0bb4471801f003a20ca00dc03d0036013c019889d0053013c019801111c6007441989f90c0e050c083816b012200a2027c2dd0286013c0db810700a627ec3018d7f02d61a14048864100aa20cc3f889ea80ab180c014c0111e7a00a402e827313ed014e08381b705ba050c000801103d201341ee866504ca01546bf80530d090156083801114ce0984303885902d63cf4014809100ba09cc53140538cda0a22027c1bb05ba050c0008011113a22e40f48d7f0d0219e4026836d0dd20934109821f0bde0ae4132818f00da0eaa026c4e50055006e00d81bb009a012413382dd0286004411d804f00a621642a88f631afe3bec04d81990d0e1a040ef85d90b0e1ab433c863510a60ae4426821302be0d6c386824906ee355403988208093001c02440538286))) (q (q (ReplayFast.packedGroup 4 0x1f742fb84c1117601f40e285810cee224429988b0802b000c000801100160db4009c0b7041e2252002c023000a1a1433680030002004400b80150016004c05b81cb112a38cc052801900d601b436a84410605004e00681cd05ca04342998013051900560118017000a00540e081250d061bbc342864100020044272861102da155401f85f7098201f42c08677031a3d541e189c5141e0a14025401380060044132826700260bac0214017800a00540e086850c82005a00cc0b7112a05940544017824a294c00b800710b639fc51a4017800600440cf80b7112a274402e810d026d0056340867900060044043864b01a2182c09980151426272c0c58a5a802b1a1432080151392081452540158d0219e434386c71ece09bc5078eb71389001634386c70066000c44e800513fa021c068860b13ee04cc4fa8f6713e100162fe86870d8e1a143208033000a20cc4f581fd1dd627cc1eb89f6800b000c0008011000e02dc44a820f0015000e0028015000600cc47e89fd1f2e006400a8003006623f40db800513fa005c00886850d0e19b4326801b13ca08744d3810713e214cc334828d007227d200dc64d000a0054001803313fa23f400c801702860e7c4f840038032005400b8003000e001404480110036007c01081b7028600744fe89fb1db6) (ReplayFast.packedGroup 2 0x7cc1b681c1039a003c7cc904d1afd003e00880010006002c00982d705ca067c325800e800b000c0008011002a004c01e8005000600441b681cd03823b540cf80870c96005c16b800f801e098441e40179eea3f5a00ac00300020044027800a800b008c0008011000a005400384e50c2205b42aa88e3007e)) (q (ReplayFast.packedGroup 1 0xc0f4870d076a08bc02240038022002c2728003001a002438e8007131d003600282b08017004400080030016004c006800500220004001800b0026) (ReplayFast.packedGroup 0 0x4400580050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22943 : (runProg 6 (evenMask 217) (s22943,get4 s22943 0) p22943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s22943 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z976 24),(R Z5635 u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2351,Z7100,Z2351,Z2351⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z221 65),(R Z4954 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1294,Z5959,Z1294,Z1294⟩,⟨(R u49 Z2597 49),Z7440,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3614⟩,⟨⟨(R u65 Z450 65),Z5134,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6478 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2899,Z7728,Z2899,Z2899⟩,Z3868⟩,⟨⟨Z714,(R Z5470 u100 100),Z714,Z714⟩,⟨Z2039,Z6829,Z2039,Z2039⟩,Z3124,(R (R (R Z4388 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4812,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),Z5702,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2398 u102 102),Z7126,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3326⟩,⟨⟨Z284,(R (R (R Z4993 u38 38) u76 76) u102 102),Z284,Z284⟩,⟨Z1382,(R Z6054 u28 28),Z1382,Z1382⟩,⟨Z2670,(R Z7639 u28 28),Z2670,Z2670⟩,Z3663⟩,⟨⟨(R u15 Z513 15),(R Z5177 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1788,(R Z6618 u116 116),Z1788,Z1788⟩,⟨(R u113 Z2953 113),(R Z7763 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4000⟩,⟨⟨(R u79 Z744 79),Z5507,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2108,(R Z6853 u116 116),Z2108,Z2108⟩,Z3194,(R Z4568 u100 100)⟩⟩,⟨⟨⟨Z88,Z4848,Z88,Z88⟩,⟨Z1167,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1167,Z1167⟩,⟨(R u108 Z2491 108),(R Z7155 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3434⟩,⟨⟨(R u79 Z346 79),(R (R Z5038 u76 76) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,Z6234,Z1479,Z1479⟩,⟨Z2753,(R Z7660 u28 28),Z2753,Z2753⟩,Z3759⟩,⟨⟨Z618,(R (R Z5277 u38 38) u102 102),Z618,Z618⟩,⟨Z1831,Z6732,Z1831,Z1831⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7837 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5548 u90 90) u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2154,Z6895,Z2154,Z2154⟩,Z3220,(R Z4652 u106 106)⟩⟩,⟨⟨⟨Z157,(R Z4888 u106 106),Z157,Z157⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5811 u38 38) u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u113 Z2534 113),(R (R Z7340 u28 28) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3524⟩,⟨⟨(R Z400 u88 88),(R (R Z5093 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1510,(R Z6338 u116 116),Z1510,Z1510⟩,⟨(R u127 Z2837 127),Z7688,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3816⟩,⟨⟨Z680,(R (R (R Z5422 u38 38) u90 90) u102 102),Z680,Z680⟩,⟨Z2006,(R Z6776 u116 116),Z2006,Z2006⟩,(R u127 Z3061 127),Z4232⟩,⟨⟨Z935,(R Z5583 u90 90),Z935,Z935⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z6995,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,(R u127 Z3248 127),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4781,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z998 82),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2358,(R Z7112 u28 28),Z2358,Z2358⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z233 65),(R Z4963 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1309 u18 18) u28 28),(R Z5982 u28 28),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u113 Z2633 113),(R Z7458 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨Z472,(R (R Z5150 u100 100) u106 106),Z472,Z472⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6494,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2909 u88 88),Z7734,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3879⟩,⟨⟨Z719,(R (R Z5476 u38 38) u102 102),Z719,Z719⟩,⟨Z2050,(R Z6836 u116 116),Z2050,Z2050⟩,(R u127 Z3151 127),(R Z4412 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u81 81),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3359⟩,⟨⟨(R Z295 u102 102),(R (R Z5013 u76 76) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1393,(R Z6090 u116 116),Z1393,Z1393⟩,⟨(R u49 Z2707 49),(R Z7643 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3683⟩,⟨⟨(R u15 Z531 15),(R Z5212 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1810,(R Z6702 u116 116),Z1810,Z1810⟩,⟨Z2961,Z7770,Z2961,Z2961⟩,(R Z4024 u106 106)⟩,⟨⟨(R u79 Z748 79),(R (R Z5514 u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2130 u106 106),(R Z6866 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3198,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4865 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2504,(R Z7160 u116 116),Z2504,Z2504⟩,Z3452⟩,⟨⟨(R u24 Z359 24),(R Z5043 u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1492,Z6254,Z1492,Z1492⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7665 u28 28),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3763⟩,⟨⟨(R u79 Z645 79),(R (R Z5281 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1894 u38 38),Z6739,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3018,(R Z7852 u116 116),Z3018,Z3018⟩,(R Z4120 u76 76)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2212 u44 44),(R Z6929 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3226,Z4676⟩⟩,⟨⟨⟨Z164,Z4898,Z164,Z164⟩,⟨Z1251,(R (R Z5815 u38 38) u102 102),Z1251,Z1251⟩,⟨(R u49 Z2542 49),Z7351,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3553⟩,⟨⟨(R Z405 u88 88),Z5100,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1519,Z6407,Z1519,Z1519⟩,⟨(R u127 Z2847 127),Z7695,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩,⟨⟨Z691,(R Z5430 u90 90),Z691,Z691⟩,⟨Z2013,Z6784,Z2013,Z2013⟩,(R (R Z3094 u28 28) u44 44),Z4320⟩,⟨⟨Z948,Z5595,Z948,Z948⟩,⟨Z2318,Z7003,Z2318,Z2318⟩,(R u127 Z3253 127),(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5674 u38 38) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2367,(R Z7117 u28 28),Z2367,Z2367⟩,(R u127 Z3295 127)⟩,⟨⟨Z247,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z247,Z247⟩,⟨(R (R Z1314 u18 18) u28 28),Z5998,(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R Z2645 u116 116),(R Z7567 u28 28),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3635⟩,⟨⟨Z484,(R (R Z5159 u38 38) u102 102),Z484,Z484⟩,⟨(R Z1735 u38 38),Z6526,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2920 49),Z7740,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3883⟩,⟨⟨Z723,(R (R Z5480 u38 38) u102 102),Z723,Z723⟩,⟨Z2076,Z6841,Z2076,Z2076⟩,(R u127 Z3162 127),Z4456⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4826,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u86 Z1112 86),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7138,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6110,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2732 113),(R (R Z7649 u28 28) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3716⟩,⟨⟨(R u79 Z556 79),(R Z5231 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1815 u100 100),Z6715,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2981,(R Z7784 u116 116),Z2981,Z2981⟩,Z4040⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2135,(R Z6871 u116 116),Z2135,Z2135⟩,Z3203,(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4870 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1188 24),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u49 Z2524 49),(R Z7170 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u24 Z372 24),(R Z5053 u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1497,Z6286,Z1497,Z1497⟩,⟨(R u86 Z2794 86),(R Z7672 u28 28),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3774⟩,⟨⟨(R u79 Z656 79),Z5289,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1920 u102 102),Z6747,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3025 63),Z4140⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2223 108),(R Z6975 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3232 63),Z4700⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4906 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1274,(R Z5847 u106 106),Z1274,Z1274⟩,⟨(R u49 Z2549 49),(R Z7385 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3572⟩,⟨⟨(R u1 Z426 1),(R (R Z5105 u90 90) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1546 86),Z6442,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2855,(R Z7702 u116 116),Z2855,Z2855⟩,Z3848⟩,⟨⟨Z697,(R (R Z5445 u38 38) u102 102),Z697,Z697⟩,⟨Z2027,(R Z6819 u28 28),Z2027,Z2027⟩,(R u108 Z3100 108),Z4340⟩,⟨⟨Z952,(R (R (R Z5618 u38 38) u102 102) u106 106),Z952,Z952⟩,⟨Z2338,(R Z7035 u116 116),Z2338,Z2338⟩,(R u127 Z3259 127),Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4807,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),(R (R Z5679 u38 38) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2384,Z7121,Z2384,Z2384⟩,Z3317⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4976 u76 76) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6026,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2665,(R Z7634 u28 28),Z2665,Z2665⟩,Z3642⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5163 u38 38) u102 102),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6558 u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),Z7753,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3980⟩,⟨⟨(R u15 Z735 15),Z5503,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2081 u100 100),Z6847,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3166 127),(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5771 u100 100) u106 106),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2476 u44 44),Z7144,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3418⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1468 u31 31),Z6130,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2743 113),(R Z7654 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5249 u38 38) u102 102),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1824,Z6722,Z1824,Z1824⟩,⟨Z2992,(R Z7795 u116 116),Z2992,Z2992⟩,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2144,(R Z6882 u116 116),Z2144,Z2144⟩,Z3213,(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4874 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1192 24),(R (R Z5806 u38 38) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2528 113),(R Z7329 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500⟩,⟨⟨Z386,(R Z5088 u90 90),Z386,Z386⟩,⟨(R u32 Z1503 32),Z6306,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u63 Z2814 63),(R Z7684 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩,⟨⟨(R u79 Z660 79),Z5311,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1990,Z6769,Z1990,Z1990⟩,(R u127 Z3050 127),Z4176⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5569 u90 90) u106 106),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R Z6981 u28 28),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,(R u63 Z3238 63),(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4919 u76 76),Z194,Z194⟩,⟨(R (R Z1283 u81 81) u90 90),Z5870,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2575 113),(R Z7396 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u65 Z441 65),(R Z5112 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6458 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u24 Z2875 24),Z7716,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3861⟩,⟨⟨Z708,Z5451,Z708,Z708⟩,⟨Z2035,(R Z6825 u28 28),Z2035,Z2035⟩,Z3110,Z4360⟩,⟨⟨(R Z966 u81 81),(R (R Z5622 u38 38) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2345,(R Z7065 u116 116),Z2345,Z2345⟩,(R u63 Z3265 63),(R Z4761 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4770 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z977 24),Z5647,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2352,(R Z7107 u28 28),Z2352,Z2352⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z4956 u76 76) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1295,Z5966,Z1295,Z1295⟩,⟨(R u49 Z2598 49),Z7444,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3615⟩,⟨⟨(R u65 Z452 65),Z5135,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6482 u28 28) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2906 u116 116),Z7729,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3873⟩,⟨⟨Z715,(R (R Z5473 u38 38) u102 102),Z715,Z715⟩,⟨Z2047,Z6830,Z2047,Z2047⟩,(R u63 Z3127 63),(R Z4392 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4813 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),Z5704,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7127,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3351⟩,⟨⟨(R u86 Z285 86),(R Z4998 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1389,Z6058,Z1389,Z1389⟩,⟨Z2671,(R (R Z7640 u28 28) u116 116),Z2671,Z2671⟩,Z3668⟩,⟨⟨(R u15 Z517 15),Z5190,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1789,Z6670,Z1789,Z1789⟩,⟨(R u113 Z2955 113),Z7765,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z745 79),Z5508,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2121,Z6855,Z2121,Z2121⟩,Z3195,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R (R Z5792 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2492 108),Z7156,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3436⟩,⟨⟨Z349,(R (R Z5039 u76 76) u106 106),Z349,Z349⟩,⟨Z1480,Z6242,Z1480,Z1480⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7661 u28 28),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3760⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1834,(R Z6736 u28 28),Z1834,Z1834⟩,⟨(R (R Z3015 u90 90) u106 106),Z7839,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2155,(R Z6898 u116 116),Z2155,Z2155⟩,Z3221,(R Z4660 u106 106)⟩⟩,⟨⟨⟨Z159,Z4891,Z159,Z159⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5812 u38 38) u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u113 Z2535 113),Z7343,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3525⟩,⟨⟨(R Z402 u88 88),Z5094,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u32 Z1512 32),Z6342,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u127 Z2840 127),Z7690,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3817⟩,⟨⟨Z688,(R (R Z5424 u90 90) u106 106),Z688,Z688⟩,⟨Z2007,Z6777,Z2007,Z2007⟩,(R u127 Z3062 127),Z4240⟩,⟨⟨Z940,(R Z5585 u90 90),Z940,Z940⟩,⟨Z2295,Z6997,Z2295,Z2295⟩,(R u127 Z3249 127),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z999 82),(R Z5668 u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2360,(R Z7114 u28 28),Z2360,Z2360⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z237 65),(R Z4964 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1310 u18 18) u28 28),Z5986,(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R u113 Z2634 113),Z7468,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨Z473,(R Z5154 u100 100),Z473,Z473⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7735,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3880⟩,⟨⟨Z720,(R (R Z5477 u38 38) u102 102),Z720,Z720⟩,⟨Z2064,Z6837,Z2064,Z2064⟩,(R u127 Z3152 127),Z4424⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4819 u90 90) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7133,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨Z300,(R (R (R Z5014 u76 76) u100 100) u106 106),Z300,Z300⟩,⟨Z1429,Z6094,Z1429,Z1429⟩,⟨(R u49 Z2719 49),(R Z7645 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨(R u79 Z550 79),(R (R Z5213 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1812 u100 100),(R Z6706 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2965,(R Z7779 u116 116),Z2965,Z2965⟩,Z4028⟩,⟨⟨(R u79 Z749 79),(R Z5518 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2131 u106 106),Z6867,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3199,(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4867 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2510 49),Z7162,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3454⟩,⟨⟨(R u24 Z365 24),(R Z5044 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1494,Z6262,Z1494,Z1494⟩,⟨(R u86 Z2783 86),(R Z7666 u28 28),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3764⟩,⟨⟨(R u79 Z646 79),(R (R Z5282 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1896 u38 38),Z6742,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3019 63),Z4129⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2214 u44 44),(R Z6971 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3227,Z4680⟩⟩,⟨⟨⟨Z173,Z4901,Z173,Z173⟩,⟨Z1254,(R (R Z5816 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u49 Z2544 49),Z7356,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3564⟩,⟨⟨Z406,Z5101,Z406,Z406⟩,⟨(R u86 Z1534 86),Z6410,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z2849 127),Z7698,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩,⟨⟨Z692,(R (R Z5434 u38 38) u102 102),Z692,Z692⟩,⟨Z2022,(R Z6790 u116 116),Z2022,Z2022⟩,(R (R Z3095 u28 28) u44 44),Z4324⟩,⟨⟨Z949,(R (R (R Z5608 u38 38) u100 100) u102 102),Z949,Z949⟩,⟨Z2326,(R Z7006 u116 116),Z2326,Z2326⟩,(R u127 Z3254 127),Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4803 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5676 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z2373 u38 38),Z7118,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z268 u22 22),(R (R Z4971 u76 76) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,Z6014,Z1341,Z1341⟩,⟨Z2661,(R Z7574 u28 28),Z2661,Z2661⟩,Z3637⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5160 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1736,Z6530,Z1736,Z1736⟩,⟨(R u49 Z2921 49),Z7748,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩,⟨⟨(R u15 Z727 15),(R Z5491 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6842,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u127 Z3163 127),Z4464⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4829 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3394⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6119,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2733 113),(R Z7650 u28 28),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3719⟩,⟨⟨(R u79 Z557 79),(R Z5232 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1819,(R Z6719 u28 28),Z1819,Z1819⟩,⟨Z2984,Z7785,Z2984,Z2984⟩,Z4048⟩,⟨⟨(R u79 Z757 79),(R Z5528 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2141,Z6873,Z2141,Z2141⟩,Z3208,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4871 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1189 24),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2525 113),(R Z7171 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3463⟩,⟨⟨Z375,(R Z5054 u76 76),Z375,Z375⟩,⟨Z1499,Z6290,Z1499,Z1499⟩,⟨(R u86 Z2797 86),(R Z7677 u28 28),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3793⟩,⟨⟨(R u79 Z657 79),Z5307,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1922 u102 102),Z6764,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3037 63),(R Z4152 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5562 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2224 108),(R Z6978 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3233 63),Z4712⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1277,(R Z5850 u106 106),Z1277,Z1277⟩,⟨(R u113 Z2572 113),Z7387,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3574⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6450 u28 28),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2859,Z7708,Z2859,Z2859⟩,Z3854⟩,⟨⟨Z702,(R Z5447 u106 106),Z702,Z702⟩,⟨Z2028,(R Z6820 u28 28),Z2028,Z2028⟩,Z3101,(R Z4344 u106 106)⟩,⟨⟨Z961,(R (R Z5619 u38 38) u102 102),Z961,Z961⟩,⟨Z2342,Z7057,Z2342,Z2342⟩,(R u127 Z3260 127),(R Z4758 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),Z5683,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2390,Z7122,Z2390,Z2390⟩,Z3318⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4978 u76 76) u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6030,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2666,(R Z7635 u28 28),Z2666,Z2666⟩,Z3644⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5164 u38 38) u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6562,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2946 113),Z7755,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3984⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5504,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6848,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3175,(R (R (R Z4556 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4839 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1129,(R Z5775 u100 100),Z1129,Z1129⟩,⟨(R Z2477 u44 44),Z7146,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3420⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1469 u31 31),(R Z6158 u116 116),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2744 113),(R Z7656 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3746⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5254,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1825,Z6727,Z1825,Z1825⟩,⟨Z3002,(R Z7816 u116 116),Z3002,Z3002⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5543 u90 90) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2145,Z6883,Z2145,Z2145⟩,Z3214,(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z4875 u38 38) u102 102),Z139,Z139⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z5807 u38 38) u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u113 Z2530 113),(R Z7332 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3501⟩,⟨⟨Z392,Z5089,Z392,Z392⟩,⟨(R u32 Z1504 32),Z6310,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u63 Z2815 63),(R (R Z7685 u28 28) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3810⟩,⟨⟨Z669,(R Z5418 u90 90),Z669,Z669⟩,⟨Z2001,Z6771,Z2001,Z2001⟩,(R u127 Z3051 127),Z4196⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R Z5571 u90 90) u106 106),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z6982,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,(R u63 Z3239 63),(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5872,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7423 u28 28),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3591⟩,⟨⟨(R u65 Z446 65),(R Z5114 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z6462 u28 28),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u24 Z2878 24),Z7717,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3863⟩,⟨⟨Z709,Z5453,Z709,Z709⟩,⟨Z2036,(R (R Z6826 u28 28) u116 116),Z2036,Z2036⟩,(R u108 Z3113 108),Z4368⟩,⟨⟨(R Z967 u81 81),(R (R Z5623 u38 38) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2347,Z7067,Z2347,Z2347⟩,(R u63 Z3267 63),Z4765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4774 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z5650,Z980,Z980⟩,⟨Z2354,(R Z7108 u28 28),Z2354,Z2354⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1298,Z5970,Z1298,Z1298⟩,⟨(R u49 Z2610 49),Z7446,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨Z459,Z5137,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6486 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7730 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3874⟩,⟨⟨Z716,(R (R (R Z5474 u38 38) u102 102) u106 106),Z716,Z716⟩,⟨Z2048,Z6832,Z2048,Z2048⟩,(R u63 Z3128 63),(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4814 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),Z5705,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2400 u102 102) u106 106),Z7128,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3353⟩,⟨⟨(R u86 Z287 86),(R Z4999 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1390,Z6062,Z1390,Z1390⟩,⟨Z2700,(R Z7641 u28 28),Z2700,Z2700⟩,Z3680⟩,⟨⟨(R u15 Z518 15),Z5191,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1808,(R Z6690 u116 116),Z1808,Z1808⟩,⟨(R u113 Z2956 113),(R Z7766 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z746 79),(R Z5509 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2125,(R Z6860 u116 116),Z2125,Z2125⟩,Z3196,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4861 u100 100) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1174,(R (R Z5793 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u108 Z2497 108),Z7157,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3437⟩,⟨⟨Z353,(R (R Z5040 u76 76) u106 106),Z353,Z353⟩,⟨Z1490,(R Z6246 u28 28),Z1490,Z1490⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7663 u28 28),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3761⟩,⟨⟨(R u15 Z622 15),(R (R Z5279 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1837,Z6737,Z1837,Z1837⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7841 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4108 u76 76)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2156,Z6900,Z2156,Z2156⟩,Z3224,(R Z4664 u106 106)⟩⟩,⟨⟨⟨Z160,Z4893,Z160,Z160⟩,⟨Z1235,(R (R Z5813 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u113 Z2537 113),Z7349,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3546⟩,⟨⟨(R Z403 u88 88),(R Z5095 u106 106),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u32 Z1513 32),Z6346,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u127 Z2841 127),Z7693,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3823⟩,⟨⟨Z689,(R Z5427 u90 90),Z689,Z689⟩,⟨Z2009,Z6778,Z2009,Z2009⟩,(R u127 Z3063 127),Z4244⟩,⟨⟨Z941,(R (R Z5589 u38 38) u102 102),Z941,Z941⟩,⟨Z2300,(R Z6998 u116 116),Z2300,Z2300⟩,(R u127 Z3250 127),(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4799 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R Z5669 u100 100),Z1004,Z1004⟩,⟨Z2361,(R (R Z7115 u28 28) u116 116),Z2361,Z2361⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z239 65),(R Z4965 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1311 u28 28),Z5990,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u113 Z2635 113),Z7473,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨Z475,(R (R Z5157 u38 38) u102 102),Z475,Z475⟩,⟨Z1712,Z6518,Z1712,Z1712⟩,⟨(R (R Z2911 u88 88) u116 116),Z7737,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3881⟩,⟨⟨Z721,(R (R Z5478 u38 38) u102 102),Z721,Z721⟩,⟨Z2065,Z6839,Z2065,Z2065⟩,(R u127 Z3153 127),(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4823 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7134 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u15 Z308 15),(R (R Z5017 u76 76) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6098,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2727 113),(R Z7646 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩,⟨⟨(R u79 Z551 79),Z5219,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1813 u100 100),Z6710,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2977,Z7781,Z2977,Z2977⟩,Z4032⟩,⟨⟨(R u79 Z751 79),(R Z5520 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2133 u106 106),Z6868,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3200,(R (R (R Z4596 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4868 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2514 49),(R Z7167 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨Z366,(R Z5048 u76 76),Z366,Z366⟩,⟨Z1495,Z6278,Z1495,Z1495⟩,⟨(R u86 Z2788 86),(R (R Z7670 u28 28) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3765⟩,⟨⟨(R u79 Z647 79),(R (R Z5283 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1918 u102 102),Z6744,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3023 63),Z4131⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2217 108),(R Z6972 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3228,Z4684⟩⟩,⟨⟨⟨Z179,Z4902,Z179,Z179⟩,⟨Z1260,Z5835,Z1260,Z1260⟩,⟨(R u49 Z2546 49),(R Z7359 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3566⟩,⟨⟨(R u1 Z414 1),(R Z5102 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1535 86),Z6434,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 Z2850 127),Z7699,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩,⟨⟨Z694,Z5440,Z694,Z694⟩,⟨Z2024,(R Z6815 u116 116),Z2024,Z2024⟩,(R (R Z3096 u28 28) u44 44),(R Z4332 u100 100)⟩,⟨⟨Z950,(R Z5613 u100 100),Z950,Z950⟩,⟨Z2328,Z7026,Z2328,Z2328⟩,(R u127 Z3256 127),(R Z4754 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4804 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u22 22),(R (R Z5677 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2377,Z7119,Z2377,Z2377⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4972 u76 76) u90 90) u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6018 u116 116),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2663,Z7617,Z2663,Z2663⟩,Z3639⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5161 u38 38) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1737 u38 38),Z6538,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7751 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3886⟩,⟨⟨(R u15 Z731 15),(R Z5493 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6844,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 Z3164 127),Z4468⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4831 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7141,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,(R Z6122 u28 28),Z1447,Z1447⟩,⟨(R u113 Z2738 113),(R Z7651 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3722⟩,⟨⟨(R Z562 u76 76),(R (R Z5238 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,Z6720,Z1821,Z1821⟩,⟨Z2986,Z7786,Z2986,Z2986⟩,(R Z4052 u76 76)⟩,⟨⟨Z758,(R Z5529 u90 90),Z758,Z758⟩,⟨Z2142,(R Z6878 u116 116),Z2142,Z2142⟩,Z3210,(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4872 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5803 u38 38) u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u113 Z2526 113),Z7172,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨Z380,(R Z5055 u76 76),Z380,Z380⟩,⟨Z1500,Z6298,Z1500,Z1500⟩,⟨(R Z2800 u102 102),(R (R Z7682 u28 28) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3794⟩,⟨⟨(R u79 Z658 79),Z5308,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1977,(R Z6767 u28 28),Z1977,Z1977⟩,(R u127 Z3045 127),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2241,(R (R Z6979 u28 28) u116 116),Z2241,Z2241⟩,(R u63 Z3235 63),Z4720⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4917 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1280,(R Z5851 u106 106),Z1280,Z1280⟩,⟨(R u113 Z2573 113),(R Z7392 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨(R u65 Z437 65),(R (R Z5108 u90 90) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6451 u28 28),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2871,Z7714,Z2871,Z2871⟩,Z3858⟩,⟨⟨Z703,Z5448,Z703,Z703⟩,⟨Z2029,(R Z6822 u28 28),Z2029,Z2029⟩,(R u108 Z3107 108),Z4348⟩,⟨⟨(R Z964 u81 81),(R (R Z5620 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2343,Z7058,Z2343,Z2343⟩,(R u127 Z3261 127),(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4810,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 Z1051 86),Z5686,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2395 u102 102) u106 106),Z7124,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3320⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1369,Z6038,Z1369,Z1369⟩,⟨Z2667,(R Z7636 u28 28),Z2667,Z2667⟩,Z3651⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5175 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1765,Z6566,Z1765,Z1765⟩,⟨(R u113 Z2947 113),(R Z7756 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3992⟩,⟨⟨(R u79 Z742 79),Z5505,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,Z3177,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4840 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1130 24),(R Z5785 u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2478,Z7151,Z2478,Z2478⟩,Z3432⟩,⟨⟨(R u79 Z343 79),(R Z5032 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1470 u31 31),Z6162,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2745 113),(R (R Z7657 u28 28) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R (R Z5268 u38 38) u100 100) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1828,(R Z6728 u116 116),Z1828,Z1828⟩,⟨(R Z3012 u106 106),(R Z7820 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2146,Z6890,Z2146,Z2146⟩,Z3217,Z4640⟩⟩,⟨⟨⟨Z141,(R Z4886 u106 106),Z141,Z141⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5808 u38 38) u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u113 Z2531 113),(R Z7336 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨Z394,Z5090,Z394,Z394⟩,⟨Z1506,Z6326,Z1506,Z1506⟩,⟨(R u63 Z2826 63),(R (R Z7686 u28 28) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3811⟩,⟨⟨Z671,(R Z5419 u90 90),Z671,Z671⟩,⟨Z2002,Z6773,Z2002,Z2002⟩,(R u127 Z3056 127),(R Z4216 u100 100)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5574 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R Z6989 u116 116),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,(R u63 Z3241 63),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4952 u76 76) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5954,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7431 u28 28) u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3595⟩,⟨⟨(R u65 Z447 65),(R (R Z5118 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6466 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2880,Z7719,Z2880,Z2880⟩,Z3864⟩,⟨⟨Z710,(R (R (R Z5464 u38 38) u100 100) u102 102),Z710,Z710⟩,⟨Z2037,(R Z6827 u28 28),Z2037,Z2037⟩,(R u108 Z3116 108),(R Z4372 u90 90)⟩,⟨⟨(R Z969 u81 81),(R (R Z5624 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2348,Z7071,Z2348,Z2348⟩,(R u63 (R u32 Z3268 32) 63),Z4766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4775 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z989 24),Z5651,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2355,(R Z7111 u28 28),Z2355,Z2355⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z227 65),(R Z4962 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5978,Z1307,Z1307⟩,⟨(R u113 Z2632 113),(R Z7450 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨Z471,(R (R (R Z5148 u38 38) u100 100) u102 102),Z471,Z471⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6490 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7731 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3875⟩,⟨⟨Z718,(R (R Z5475 u38 38) u102 102),Z718,Z718⟩,⟨Z2049,Z6835,Z2049,Z2049⟩,(R u63 Z3140 63),(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4816 u90 90) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,Z5706,Z1063,Z1063⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3357⟩,⟨⟨(R u86 Z290 86),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1392,Z6078,Z1392,Z1392⟩,⟨(R u49 Z2706 49),(R Z7642 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3682⟩,⟨⟨(R u15 Z519 15),(R Z5208 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1809,Z6698,Z1809,Z1809⟩,⟨(R u113 Z2958 113),(R Z7767 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4020⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2128,Z6862,Z2128,Z2128⟩,Z3197,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4864 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R (R Z5795 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2498 108),Z7159,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3451⟩,⟨⟨(R u24 Z356 24),(R (R Z5041 u76 76) u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1491,Z6250,Z1491,Z1491⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7664 u28 28) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3762⟩,⟨⟨(R u15 Z634 15),(R (R Z5280 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,Z6738,Z1871,Z1871⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7850 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2189,(R Z6920 u28 28),Z2189,Z2189⟩,Z3225,(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z161,Z4897,Z161,Z161⟩,⟨Z1236,(R (R Z5814 u38 38) u102 102),Z1236,Z1236⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7350 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3547⟩,⟨⟨(R Z404 u88 88),Z5099,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u32 Z1516 32),(R Z6402 u28 28),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 Z2846 127),(R Z7694 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3828⟩,⟨⟨Z690,(R Z5428 u90 90),Z690,Z690⟩,⟨Z2010,Z6783,Z2010,Z2010⟩,Z3071,(R Z4316 u90 90)⟩,⟨⟨Z943,Z5594,Z943,Z943⟩,⟨Z2303,Z7000,Z2303,Z2303⟩,(R u127 Z3252 127),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1010 82),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2364,(R Z7116 u28 28),Z2364,Z2364⟩,(R u127 Z3293 127)⟩,⟨⟨Z244,(R (R Z4967 u76 76) u90 90),Z244,Z244⟩,⟨(R (R Z1312 u18 18) u28 28),Z5994,(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨(R u113 Z2636 113),Z7478,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨Z478,(R (R (R Z5158 u38 38) u102 102) u106 106),Z478,Z478⟩,⟨(R Z1733 u38 38),(R Z6522 u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2912,(R Z7738 u116 116),Z2912,Z2912⟩,Z3882⟩,⟨⟨Z722,(R (R Z5479 u38 38) u102 102),Z722,Z722⟩,⟨Z2066,Z6840,Z2066,Z2066⟩,(R u127 Z3154 127),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4825 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3378⟩,⟨⟨(R u15 Z309 15),(R (R Z5018 u76 76) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6106,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2731 113),(R Z7648 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1814 u100 100),Z6713,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2978,Z7783,Z2978,Z2978⟩,Z4036⟩,⟨⟨(R u79 Z752 79),(R (R Z5522 u90 90) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2134 u106 106),Z6870,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3201,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u49 Z2518 49),Z7169,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨(R u24 Z369 24),(R Z5051 u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1496,(R Z6282 u116 116),Z1496,Z1496⟩,⟨(R u86 Z2792 86),(R Z7671 u28 28),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3773⟩,⟨⟨(R u79 Z648 79),(R (R Z5284 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1919 u102 102),(R Z6745 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z3024 63),Z4132⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z2219 108),(R Z6974 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3229,Z4692⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4903,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1273,Z5836,Z1273,Z1273⟩,⟨(R u49 Z2547 49),Z7361,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3570⟩,⟨⟨(R u1 Z415 1),(R Z5103 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1536,(R Z6438 u116 116),Z1536,Z1536⟩,⟨(R u127 Z2852 127),Z7701,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩,⟨⟨Z695,Z5442,Z695,Z695⟩,⟨Z2025,(R Z6818 u28 28),Z2025,Z2025⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z951,(R Z5614 u100 100),Z951,Z951⟩,⟨Z2331,(R Z7031 u116 116),Z2331,Z2331⟩,(R u127 Z3257 127),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4806 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1045 u22 22),(R (R Z5678 u38 38) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2378,Z7120,Z2378,Z2378⟩,(R Z3316 u96 96)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4975 u76 76) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6022,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2664,(R Z7633 u28 28),Z2664,Z2664⟩,Z3641⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5162 u38 38) u102 102),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6546,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2940 113),Z7752,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z732 15),Z5496,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6845 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 Z3165 127),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4835,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5765 u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2454,(R Z7142 u116 116),Z2454,Z2454⟩,Z3397⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1452,Z6126,Z1452,Z1452⟩,⟨(R u113 Z2739 113),(R Z7653 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R Z586 u28 28),Z5243,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1822,Z6721,Z1822,Z1822⟩,⟨Z2990,Z7793,Z2990,Z2990⟩,(R Z4056 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z5531 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2143,(R Z6881 u116 116),Z2143,Z2143⟩,Z3211,(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4873 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5804 u38 38) u102 102),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u113 Z2527 113),(R Z7304 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨Z383,(R (R Z5064 u38 38) u102 102),Z383,Z383⟩,⟨(R u32 Z1501 32),(R Z6302 u28 28),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2806,(R Z7683 u28 28),Z2806,Z2806⟩,Z3795⟩,⟨⟨(R u79 Z659 79),Z5309,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1978,Z6768,Z1978,Z1978⟩,(R u127 Z3049 127),(R Z4164 u106 106)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5565 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u108 Z2274 108),(R Z6980 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3237 63),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4918 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5869,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7395 u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3579⟩,⟨⟨(R u65 Z440 65),(R Z5111 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6454 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u24 Z2872 24),(R Z7715 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3860⟩,⟨⟨Z704,Z5450,Z704,Z704⟩,⟨Z2030,(R Z6823 u28 28),Z2030,Z2030⟩,(R u108 Z3109 108),Z4356⟩,⟨⟨(R Z965 u81 81),(R (R Z5621 u38 38) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2344,Z7062,Z2344,Z2344⟩,(R u127 Z3263 127),Z4760⟩⟩⟩,⟨⟨⟨⟨Z35,Z4811,Z35,Z35⟩,⟨(R u86 Z1052 86),Z5694,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7125 u116 116),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3325⟩,⟨⟨(R u86 Z281 86),(R Z4987 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1370,Z6042,Z1370,Z1370⟩,⟨Z2669,(R Z7637 u28 28),Z2669,Z2669⟩,Z3661⟩,⟨⟨Z512,(R Z5176 u106 106),Z512,Z512⟩,⟨Z1770,(R Z6590 u116 116),Z1770,Z1770⟩,⟨(R u113 Z2952 113),Z7758,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3996 u90 90)⟩,⟨⟨(R u79 Z743 79),Z5506,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2084,Z6850,Z2084,Z2084⟩,Z3183,(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4846,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1132 24),(R Z5787 u100 100),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2479 u44 44),Z7152,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3433⟩,⟨⟨(R u79 Z344 79),(R Z5033 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1471 u31 31),Z6166,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2750,(R Z7658 u28 28),Z2750,Z2750⟩,Z3758⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5274 u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1830,Z6730,Z1830,Z1830⟩,⟨(R Z3013 u90 90),(R Z7831 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z763 15),(R (R Z5547 u90 90) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2153,Z6891,Z2153,Z2153⟩,Z3219,Z4648⟩⟩,⟨⟨⟨Z156,(R Z4887 u106 106),Z156,Z156⟩,⟨(R u24 Z1201 24),(R (R Z5810 u38 38) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2532 113),(R Z7339 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3519⟩,⟨⟨Z397,(R Z5092 u100 100),Z397,Z397⟩,⟨Z1507,Z6334,Z1507,Z1507⟩,⟨(R u127 Z2834 127),(R Z7687 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3813⟩,⟨⟨Z677,(R (R Z5421 u90 90) u100 100),Z677,Z677⟩,⟨Z2004,Z6775,Z2004,Z2004⟩,(R u127 Z3057 127),Z4224⟩,⟨⟨Z917,(R Z5581 u90 90),Z917,Z917⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6992,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u63 (R Z3247 u31 31) 63),(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4953 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1287 u81 81),Z5958,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2594,Z7434,Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u65 Z449 65),(R (R Z5129 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6470 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2888,(R Z7727 u116 116),Z2888,Z2888⟩,Z3866⟩,⟨⟨Z712,(R (R Z5466 u100 100) u106 106),Z712,Z712⟩,⟨Z2038,(R Z6828 u28 28),Z2038,Z2038⟩,(R Z3119 u116 116),(R (R Z4384 u90 90) u100 100)⟩,⟨⟨Z970,Z5629,Z970,Z970⟩,⟨Z2349,Z7081,Z2349,Z2349⟩,(R u63 Z3269 63),Z4767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22943 ok22943)
