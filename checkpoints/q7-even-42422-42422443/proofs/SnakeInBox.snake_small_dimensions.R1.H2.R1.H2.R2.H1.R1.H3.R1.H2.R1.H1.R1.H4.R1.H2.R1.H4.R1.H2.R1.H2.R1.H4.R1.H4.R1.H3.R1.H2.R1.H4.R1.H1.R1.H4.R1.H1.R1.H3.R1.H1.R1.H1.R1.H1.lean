import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 1098959680723648520) (lf 57349)) (node (lf 10805813401) (lf 138551552344128) (lf 990889780730855474) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 13422297132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 1004396185324437524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033517067) (lf 3375481) (lf 8560054939110678544396) (lf 5033517067)) (node (lf 1351139264859291660) (lf 7895891089861657165840) (lf 990902981313134666) (lf 1351139264859291660)) (node (lf 104576584825608357357961290) (lf 1117005965339246644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 1004400584578973734) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 109961363611672) (lf 1098959680723943444) (lf 14161207443)) (node (lf 1107989974220161174) (lf 702645107706527768) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 1080977173689270350) (lf 1892581) (lf 1892581)) (node (lf 1007679) (lf 12819333176) (lf 1007679) (lf 1007679))) (node (node (lf 14698373275) (lf 1008901984982138926) (lf 1098968476817063972) (lf 14698373275)) (node (lf 1459221259480481796) (lf 9150566928849641881624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899593) (lf 122607492284424) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490073) (lf 1004423676470984774) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3277139) (lf 97860293378056) (lf 1335431)) (node (lf 1351717) (lf 136352865214584) (lf 9003056040948131495986) (lf 1351717)) (node (lf 14698602707) (lf 1008923970718318636) (lf 14698602707) (lf 14698602707)) (node (lf 16443662547) (lf 122605479329812) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 945859285236727820) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 109960826814480) (lf 1062977062656868420) (lf 8781505959233624260750)) (node (lf 1567320846489067610) (lf 109963377115190) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8389615723) (lf 1098983323579875366) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268876933) (lf 783715955829489692) (lf 9003056024455457079316) (lf 10268876933)) (node (lf 32439015923739) (lf 981868287690637336) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1135039060915486832) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 134153237332024) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 136350381572148) (lf 765703199876530214) (lf 103914654638221)) (node (lf 8486466157489772093634) (lf 1080949679992438812) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 120952655151112) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 1062960569982378058) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 5906137096) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 1080981571400237142) (lf 129749620391992) (lf 10847144912192639614982)) (node (lf 16376283284) (lf 1080973873409556526) (lf 16376283284) (lf 16376283284)) (node (lf 13724936103172250566708) (lf 860285396368900132) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 738671706507608084) (lf 5301985295)) (node (lf 133603213631667) (lf 1134986279256490000) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101304989) (lf 9150666024534118629430) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 909820589593149482) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7896026202252887867526) (lf 1134996726765027356) (lf 801730897383931940) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 1134990677303001112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099008067021611172) (lf 9298276019115222040654) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 17249050865) (lf 129755191410796) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 1116999922186387510) (lf 801734195918815274) (lf 221207)) (node (lf 12175328519691862294538) (lf 1008892084880932892) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 1004392886252634124) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506479) (lf 129757338239064) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 6567779557548658819084) (lf 13355901063)) (node (lf 58827026571307) (lf 1117024657037197347) (lf 108864268189764) (lf 58827026571307)) (node (lf 1108007568553951382) (lf 119852807749684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130803) (lf 105014367027236) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214731785) (lf 1116982327450206224) (lf 8707628896098669903892) (lf 2214731785)) (node (lf 64324987297813) (lf 1080973871396290576) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321753) (lf 131954818023488) (lf 6510321753) (lf 6510321753)) (node (lf 139104664527037) (lf 105015306387506) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10738671764) (lf 123158389325868) (lf 990882084149461028) (lf 10738671764)) (node (lf 1564847) (lf 963880281621315608) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 122609640030271) (lf 15503777959) (lf 15503777959)) (node (lf 3178761) (lf 14965997636) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 1135009371618508858) (lf 1044938479052324906) (lf 1564823)) (node (lf 129757137682572) (lf 95661001654316) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194347) (lf 990868890211549196) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 1099008066416705644) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 103365099159560) (lf 90119)) (node (lf 15100813465) (lf 117661167542358) (lf 103366038945842) (lf 15100813465)) (node (lf 7584096273) (lf 113263120072748) (lf 7584096273) (lf 7584096273)) (node (lf 17248952557) (lf 105013293023252) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 3506553) (lf 9002812825677532119052) (lf 13624254603)) (node (lf 61026049810471) (lf 9150269686876188377104) (lf 129754989428824) (lf 61026049810471)) (node (lf 121510733439131) (lf 1080981565829988404) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 122608164323366) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7748434236364146507923) (lf 963859940656201752) (lf 103364025843732) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 900805697581842456) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876131) (lf 1008923977697722454) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 14965833784) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237069837) (lf 1116999921649516590) (lf 9002902910864219226148) (lf 51129237069837)) (node (lf 12027736550504854511682) (lf 9298167903037351002136) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 12818350088) (lf 16712081641) (lf 16712081641)) (node (lf 3473693) (lf 1062972120894373958) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3178841) (lf 12616925192) (lf 1597579)) (node (lf 10773348923200854310916) (lf 981897979403911246) (lf 111063291478072) (lf 10773348923200854310916)) (node (lf 14698569875) (lf 1080983764853276716) (lf 14698569875) (lf 14698569875)) (node (lf 16846315731) (lf 1044916484390510612) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 89620667195420) (lf 1062952875548573708) (lf 86321394720901)) (node (lf 1974417) (lf 1116971880478507024) (lf 9002920943954426413126) (lf 1974417)) (node (lf 15101305051) (lf 1116992771199598646) (lf 15101305051) (lf 15101305051)) (node (lf 16980599027) (lf 1004400584847409194) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 89620667170844) (lf 846768000416923684) (lf 3691192343)) (node (lf 11585104751532957909034) (lf 1134990677302935576) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852630117) (lf 8855401038958056620110) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 12617244740) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 837769597188259894) (lf 91264028966950) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 900815593455075356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 127558314950664) (lf 16846250187) (lf 16846250187)) (node (lf 3260711) (lf 1004423677276291154) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 115454627168264) (lf 11074183301)) (node (lf 12282290311) (lf 1008926174237950042) (lf 1062958370958917688) (lf 12282290311)) (node (lf 48934106587207) (lf 9150512897748741242926) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 122606552809508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 107212047908880) (lf 8560027921910960783380) (lf 13892722831)) (node (lf 1089971177395601554) (lf 9150404794865009737744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353181) (lf 1008916280176803898) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227619420) (lf 990885382885965866) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 48930482233365) (lf 4496719916) (lf 7453286336677250744356) (lf 48930482233365)) (node (lf 16912982202) (lf 8264961083723387158552) (lf 16912982202) (lf 16912982202)) (node (lf 7047274567) (lf 9298140915524447191126) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 134155385405556) (lf 17248952545) (lf 17248952545))) (node (node (lf 778255) (lf 107214866481210) (lf 93463052222506) (lf 778255)) (node (lf 13893197963) (lf 981894680399265820) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 1004400582834143244) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 1044956066809110620) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 7305649320498383061004) (lf 13745036271621)) (node (lf 129205167055019) (lf 1135039060579942512) (lf 127555966140484) (lf 129205167055019)) (node (lf 53332287348761) (lf 138546787123252) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 1004423674189283364) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170764) (lf 734172511369134104) (lf 7305712375291212873748) (lf 87970662170764)) (node (lf 1499191) (lf 8265069165716397735952) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 981897974504865856) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131196) (lf 1004411580500721714) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107127827) (lf 95668450787374) (lf 103365099421732) (lf 6107127827)) (node (lf 1441222253865320480) (lf 1117002668952191000) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860044900) (lf 76972189384712) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 127556167467076) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 113260637044800) (lf 9002902914162754109482) (lf 8191210140627507527822)) (node (lf 5302214727) (lf 102258474123308) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 1044957718492545036) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 76969572139016) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 1062939679260966920) (lf 77978150488493595035746308)) (node (lf 303139) (lf 123158725419104) (lf 1098981675117740082) (lf 303139)) (node (lf 184725470445584) (lf 131954818023468) (lf 184725470445584) (lf 184725470445584)) (node (lf 7852679251) (lf 105013293121556) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3375485) (lf 909804095509299212) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 702640711002193936) (lf 1062977068025610344) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 1080983764853276724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 1004413778718703654) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 81369766592532) (lf 29139004497941)) (node (lf 66524279136281) (lf 9150287705672744402968) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 1008926176720978010) (lf 1892515) (lf 1892515)) (node (lf 2105567) (lf 12818513976) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875817996) (lf 13423108148) (lf 1044925280483475492) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 783712100156801052) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 122608834625544) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 111063492919370) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3342681) (lf 129749620293640) (lf 872488965)) (node (lf 125355399856260) (lf 1117005968225271886) (lf 127555966140472) (lf 125355399856260)) (node (lf 8929206034056095482002) (lf 1135039055815114796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1098983322371915796) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 123158389325859) (lf 9002956940865608237068) (lf 702640716170477700)) (node (lf 32439150206995) (lf 79169132593168) (lf 1062970465587003480) (lf 32439150206995)) (node (lf 14832853149) (lf 1080973873946427446) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 103365502296106) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 765702100364902436) (lf 10268893319)) (node (lf 103916399648923) (lf 83567179104280) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564517) (lf 8855419053356566134862) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 122609104027722) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 109963377926198) (lf 1098969576328593446) (lf 8117414157133615939732)) (node (lf 15570903238) (lf 963856087936040988) (lf 15570903238) (lf 15570903238)) (node (lf 1941613) (lf 134153237331976) (lf 1941613) (lf 1941613)) (node (lf 3309867) (lf 120959097602136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 6051198665889813790732) (lf 1543577607)) (node (lf 1368229) (lf 1135026963804553306) (lf 120952453791800) (lf 1368229)) (node (lf 65426915254295) (lf 100059853537332) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135043461982863588) (lf 105014366863396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706439) (lf 109964250185744) (lf 846767999343181844) (lf 13892706439)) (node (lf 31339638579221) (lf 927820693310537744) (lf 31339638579221) (lf 31339638579221)) (node (lf 778331) (lf 9150512904345811009594) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 1062942977796333610) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48932092846089) (lf 10939269164) (lf 8560090981101837107236) (lf 48932092846089)) (node (lf 16912982172) (lf 900822190256504856) (lf 16912982172) (lf 16912982172)) (node (lf 6912794663) (lf 9298276025712291807322) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 111063492804676) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 963872585778118714) (lf 990885382684344362) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1135017067730141212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 105012756250636) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 1099000919389798492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496369373188) (lf 3441009) (lf 8707601870102859120652) (lf 1188963496369373188)) (node (lf 1053937981793255562) (lf 5756068777307456864272) (lf 945864786016092230) (lf 1053937981793255562)) (node (lf 1549291054346977304) (lf 123158724870196) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577650871) (lf 1062939679261188132) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 878297595049787416) (lf 9002812830075578630164) (lf 3422773267)) (node (lf 65424633258023) (lf 8855401004873196158992) (lf 65424633258023) (lf 65424633258023)) (node (lf 876645) (lf 981902372551442496) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 105015306551346) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 107214061174830) (lf 1044938478649671716) (lf 10537361555)) (node (lf 614467) (lf 8265069170114444247064) (lf 614467) (lf 614467)) (node (lf 1621361844068098148) (lf 122605478772744) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326221) (lf 129749620613188) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 119859854393408) (lf 8707854088174666743850) (lf 4362346525)) (node (lf 61028197556239) (lf 131948911951916) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855513644349823500462) (lf 1098955282677751820) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 1062926485121237000) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 93462246801416) (lf 1335429)) (node (lf 1351843) (lf 131954818441328) (lf 9002920932959310135346) (lf 1351843)) (node (lf 12470512453668972421186) (lf 1080977167783411756) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332403) (lf 909808494965243924) (lf 8255332403) (lf 8255332403))) (node (node (lf 24740957921293) (lf 3473789) (lf 1062926485121597452) (lf 24740957921293)) (node (lf 11745419407) (lf 8855139796094808195088) (lf 1098987168514752580) (lf 11745419407)) (node (lf 68725987057755) (lf 1117024657037197364) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754200477928) (lf 1044957720237375526) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10268876947) (lf 1134996726496591896) (lf 8707754996888236507156) (lf 10268876947)) (node (lf 66524816023577) (lf 83567179038744) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 1080987069293920352) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 122610311200824) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 119857706909748) (lf 9003001990056021557284) (lf 103914386186381)) (node (lf 118210990497927) (lf 927827290380140572) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266891) (lf 122609640030216) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 1004423676739420234) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 120958896275464) (lf 1409392645)) (node (lf 56628540137479) (lf 981902377450422358) (lf 115454224400440) (lf 56628540137479)) (node (lf 16443482261) (lf 8264961095818015064110) (lf 16443482261) (lf 16443482261)) (node (lf 13724936103172250681444) (lf 1004393987374891044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 878287698908119056) (lf 8707908114877520871436) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 981863889644191760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1843421) (lf 9150512902146787754038) (lf 1843421) (lf 1843421)) (node (lf 16846119099) (lf 122606955561002) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 765702102512386084) (lf 14429642899)) (node (lf 102816351084699) (lf 981868287690702872) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 9150593980134220103758) (lf 15638241445) (lf 15638241445)) (node (lf 8657969249) (lf 120958896300124) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 981884785264377910) (lf 1044938478783889446) (lf 270363)) (node (lf 50033081278475) (lf 819740898383806492) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792429613) (lf 666609717040283660) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506477) (lf 127550328922200) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 666609716570521612) (lf 4765048839)) (node (lf 15570616484) (lf 1117015863829921888) (lf 1062970465587003448) (lf 15570616484)) (node (lf 103367511432038939215052822) (lf 1116992771199516724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 1004411579561197604) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 981874338628845584) (lf 846770198366470164) (lf 9346855575561)) (node (lf 64324987412501) (lf 927851484065415184) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 113263120072768) (lf 1827035) (lf 1827035)) (node (lf 141304224719037) (lf 105015306289202) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87971199107220) (lf 113260637044780) (lf 90164517339172) (lf 87971199107220)) (node (lf 516151) (lf 1080947480969347096) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 9298276037806919712880) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 115455096930372) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 1008913531397734458) (lf 103365502074922) (lf 1269903)) (node (lf 15906611341) (lf 8855364982673246896156) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 945832893937762316) (lf 7584210991) (lf 7584210991)) (node (lf 3277113) (lf 1099005865245966440) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2885787659) (lf 3539313) (lf 747674509863337996) (lf 2885787659)) (node (lf 59926403964965) (lf 6862873421732043227152) (lf 1062958376327938118) (lf 59926403964965)) (node (lf 51133398278219) (lf 963883575726948404) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295513) (lf 1098968476817285156) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 837759151089598488) (lf 909808493555810324) (lf 10403094675)) (node (lf 100617327796375) (lf 9298167898639304491024) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 1135043453861691456) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 1044957721042681906) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 109964250431534) (lf 945846087204765732) (lf 12550627475)) (node (lf 1728707) (lf 8043744270026546003992) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 105014500835336) (lf 16712016103) (lf 16712016103)) (node (lf 3277077) (lf 134155384815684) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 131954482479168) (lf 97861098733618) (lf 6509830169)) (node (lf 1071978770998051014) (lf 109963377033260) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211049) (lf 1004392886789505044) (lf 7584211049) (lf 7584211049)) (node (lf 3227973) (lf 103364025286664) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 765702099425329160) (lf 90117)) (node (lf 10805813393) (lf 113263120769102) (lf 1044932977064607794) (lf 10805813393)) (node (lf 7584096335) (lf 123151745286188) (lf 7584096335) (lf 7584096335)) (node (lf 16175194349) (lf 860285395295158292) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 3408249) (lf 9002776796880513089548) (lf 9597722763)) (node (lf 1351139264859242508) (lf 8043465042451602014224) (lf 1044946176841678922) (lf 1351139264859242508)) (node (lf 104575551798932480008470554) (lf 1135020364117164084) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950943288) (lf 105014500982822) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 109962102767640) (lf 103364025679892) (lf 12013756563)) (node (lf 1107989974220062870) (lf 702645108243398680) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925349) (lf 1117005970708299854) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 14966816824) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 891802892078989348) (lf 1286173)) (node (lf 1459221259480481796) (lf 9298140881439586730008) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016101) (lf 12818251784) (lf 16712016101) (lf 16712016101)) (node (lf 3244315) (lf 1044943978019749958) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3424599) (lf 103366038798344) (lf 1597575)) (node (lf 55528894341157) (lf 138551888207996) (lf 9003074055346641010738) (lf 55528894341157)) (node (lf 16309215443) (lf 1080981565829988396) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 990873288258060308) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 3408255) (lf 103363488972812) (lf 86321394720907)) (node (lf 1433745) (lf 927820693310373904) (lf 1099005860212703300) (lf 1433745)) (node (lf 1567305453124927516) (lf 927841584031465526) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615707) (lf 1098969576328912934) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 89620667072540) (lf 9003074038853966594068) (lf 10537312389)) (node (lf 67623924949035) (lf 1008889885857513496) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 1135043458961997944) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 134148203995192) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682637) (lf 136352529055796) (lf 846770199574429734) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 1116978477548273692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 122610311200776) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 1098989367538212938) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 129749620391944) (lf 4630814725)) (node (lf 12282355879) (lf 1117010366271782998) (lf 134148203774008) (lf 12282355879)) (node (lf 134155184259220) (lf 1117002670428586030) (lf 134155184259220) (lf 134155184259220)) (node (lf 139104933028083) (lf 1004400584444756004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 846766899831537684) (lf 9731956875)) (node (lf 133603213598867) (lf 819734301314039824) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103322218653) (lf 9298276005921082507318) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 1004418177033715754) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 846774597486788644) (lf 1253401)) (node (lf 9224227823600260169882) (lf 819738699360550936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 8265123247394833252438) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 129757338894444) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 1135007172595253302) (lf 846774597889441834) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1116978477548437532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 860278797688422412) (lf 16175177963) (lf 16175177963)) (node (lf 3522863) (lf 134153237332056) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 738667308461096972) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1117024659922944112) (lf 115461338054724) (lf 90068884478223274941366282)) (node (lf 1108007568553853078) (lf 123151745286196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130791) (lf 90166329540644) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 1116999919636250640) (lf 9002776801278559600660) (lf 10035172900632860393480)) (node (lf 11363716797751741530148) (lf 1117002668415320080) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 106390194929471084095537184) (lf 136352864600128) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664395965) (lf 97862910771250) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 131952334995500) (lf 1044925280483213348) (lf 1269787)) (node (lf 1441187619047669792) (lf 981894680130830360) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1908841) (lf 12818571352) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 120959097602116) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 1135014320964337722) (lf 1062952877561839658) (lf 1826967)) (node (lf 129757137682572) (lf 819750793317302316) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194343) (lf 1004423672578670604) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 666609712007053320) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 90164517175304) (lf 155655)) (node (lf 15100813457) (lf 119860190535770) (lf 990895284060651570) (lf 15100813457)) (node (lf 184725470445646) (lf 117661166649388) (lf 184725470445646) (lf 184725470445646)) (node (lf 17248952553) (lf 122605479067668) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476787339) (lf 3539321) (lf 103363488710668) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 9297843639466133225488) (lf 134153036005464) (lf 11142112669538808283150)) (node (lf 138003407855819) (lf 1117010363385823284) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955257345633878072) (lf 105014501081126) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1220629) (lf 963877532842246168) (lf 1044938477575929876) (lf 1220629)) (node (lf 66524279136309) (lf 8043483061248158040088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 1080981571735781462) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 122608834625592) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 1135002774548742190) (lf 7748542328248197529636) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 9150666008041444212760) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145161) (lf 6375899144) (lf 16175145161) (lf 16175145161)) (node (lf 3490077) (lf 1098987173548294214) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3211609) (lf 4563861512) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1008919577168183374) (lf 115461338054712) (lf 10773348927598900822020)) (node (lf 16309182611) (lf 1080987063388209196) (lf 16309182611) (lf 16309182611)) (node (lf 16846315699) (lf 1044957719029415956) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 95668450910254) (lf 1098981672567603212) (lf 9731940485)) (node (lf 16107552912) (lf 900815592649768976) (lf 945864779305205830) (lf 16107552912)) (node (lf 139103322218715) (lf 927851486615552054) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 93462716678186) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 107212853215260) (lf 8707610890496253411364) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 6715398552731947221016) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693637) (lf 9150548944137946316878) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 108864268189759) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 837769590745808950) (lf 91265371144230) (lf 121508719730829)) (node (lf 15570903238) (lf 85766202359836) (lf 15570903238) (lf 15570903238)) (node (lf 16846250155) (lf 129755190755336) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 1044950569250971730) (lf 3309863) (lf 3309863)))) (node (node (node (lf 90169886736517) (lf 3440993) (lf 120952453791752) (lf 90169886736517)) (node (lf 15503646887) (lf 1008926176385433690) (lf 945866977925742648) (lf 15503646887)) (node (lf 65426915254355) (lf 9150593962542034059310) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980582645) (lf 105015978262564) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222795) (lf 109960826740752) (lf 8707601874500905631764) (lf 11745222795)) (node (lf 1089973376418857106) (lf 900822189719633936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353181) (lf 1080973874214862906) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227553884) (lf 1004423674591936554) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 31337759285257) (lf 100066497314860) (lf 7748434241857140441124) (lf 31337759285257)) (node (lf 138551150198940) (lf 8855256894083166552088) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 8855446079352376918102) (lf 7047274535) (lf 7047274535)) (node (lf 1157563659344281824) (lf 108864469516356) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 86441664369572614215221262) (lf 109963646361658) (lf 891806189405798442) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 1008916278163537948) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 105012756152332) (lf 16980517101) (lf 16980517101)) (node (lf 3326259) (lf 1044957723861254236) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 7748371178268217606156) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 1135043456478969976) (lf 129754989428804) (lf 129204361715851)) (node (lf 66526426882073) (lf 113263120072756) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880247) (lf 1044940127917113380) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 878287699444989976) (lf 7748434233061047418900) (lf 1204243)) (node (lf 31339772796967) (lf 9150512881256066826256) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 1008919572671742016) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345000124) (lf 909832140035276850) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959644171) (lf 819750800632234030) (lf 891816091318796324) (lf 3959644171)) (node (lf 1597507) (lf 1135017067461705752) (lf 1597507) (lf 1597507)) (node (lf 1621357445551800420) (lf 122604941836296) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178765) (lf 127550328922180) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 113262784528448) (lf 9002956957358282653738) (lf 1318945)) (node (lf 7449731147) (lf 4295393324) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 1062954524816015372) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 103363488350216) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1098968476816801800) (lf 1106053)) (node (lf 319523) (lf 123158724870211) (lf 1098976173398458418) (lf 319523)) (node (lf 1728595) (lf 136352864600108) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 81370236354580) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3391869) (lf 945832893065134092) (lf 13624500363)) (node (lf 11745452199) (lf 900805697044971536) (lf 1099005865044639848) (lf 11745452199)) (node (lf 9224371956933029609626) (lf 1117012562409111604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284712) (lf 1004418176765280294) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182728842672787832836) (lf 1080971123154092056) (lf 1044916484390289428) (lf 10182728842672787832836)) (node (lf 35737953542169) (lf 9297861658262689251352) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 1080983770759037018) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 6376063032) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875768844) (lf 13423370292) (lf 1062939679261392932) (lf 10478164982626875768844)) (node (lf 127007486189767) (lf 819740897712635932) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 111063492804616) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 111057050468426) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 134148203675656) (lf 1409359877)) (node (lf 1368103) (lf 1117005970372755534) (lf 129754989428792) (lf 1368103)) (node (lf 16443482323) (lf 109962840145966) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867123) (lf 1098959680724262932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 123156241842243) (lf 990868890010189836) (lf 1171471)) (node (lf 32439284424723) (lf 109960826880016) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980353243) (lf 1117002670965456950) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 122608164356138) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282175639) (lf 981874339434151964) (lf 846770199440212004) (lf 12282175639)) (node (lf 138001394393267) (lf 109961363750936) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 9150566958536455831630) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 122609640898642) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939724) (lf 109964250497078) (lf 103365233639462) (lf 8117414157133615939724)) (node (lf 15570903238) (lf 1008892084880834588) (lf 15570903238) (lf 15570903238)) (node (lf 68726792478765) (lf 134148203995144) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375405) (lf 120952655151192) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 6272559594774731063308) (lf 2617319431)) (node (lf 15637733541) (lf 1135026965952036954) (lf 127550328864824) (lf 15637733541)) (node (lf 65426781003799) (lf 109963377033268) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 90166329376804) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 747678906567671828) (lf 13892968591)) (node (lf 64325255864371) (lf 1008885487811166224) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 9150566947541339553850) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 1062972119015325738) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210772) (lf 13086752812) (lf 8707664933691781955620) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 109961363849240) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 9150666047623862812768) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 111057050353732) (lf 3227907) (lf 3227907))) (node (node (lf 1564833) (lf 963877535123947578) (lf 1044928579018096682) (lf 1564833)) (node (lf 15906611403) (lf 7896134290838605381660) (lf 15906611403) (lf 15906611403)) (node (lf 7584211051) (lf 76972189843468) (lf 7584211051) (lf 7584211051)) (node (lf 3408183) (lf 1062977068226936936) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188963496839159814) (lf 3457393) (lf 9002749775282748817420) (lf 1188963496839159814)) (node (lf 1053944578863022218) (lf 684626311150501904) (lf 108864268337222) (lf 1053944578863022218)) (node (lf 1549304248486510616) (lf 131954818023476) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 9150697582724241866934) (lf 1062954526426628132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 107212584681496) (lf 103364025581588) (lf 5570256915)) (node (lf 65424633159703) (lf 9150548910053085855760) (lf 65424633159703) (lf 65424633159703)) (node (lf 942181) (lf 1080987063388209216) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 122607492595762) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 109962840096803) (lf 1062952877159186468) (lf 10537361547)) (node (lf 680003) (lf 8855364980474223640600) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 105014366601224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 129757338239044) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 123156241842240) (lf 8707908131370195288106) (lf 6509830173)) (node (lf 100949364644899552838074382) (lf 136347495333932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 1099000914021089292) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 738671705165299720) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 103365501861896) (lf 1597573)) (node (lf 1368227) (lf 131954818023491) (lf 9002956961756329164850) (lf 1368227)) (node (lf 12470404365078690807826) (lf 1117005965339246636) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7718199347) (lf 1004413777510744084) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957888517) (lf 3506557) (lf 1098955282677432332) (lf 24740957888517)) (node (lf 16040452263) (lf 79168327221264) (lf 1098993765584617540) (lf 16040452263)) (node (lf 53332555816989) (lf 1135039055815114804) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754200461544) (lf 1062954526560845862) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10537312403) (lf 85764860043292) (lf 1062930883168370708) (lf 10537312403)) (node (lf 11511056563710617616408) (lf 109961363685400) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990819) (lf 1117015866312949856) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 127556167467064) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 123156241842228) (lf 8707908128071660404772) (lf 121506572230797)) (node (lf 127008023109831) (lf 963856087935975452) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 12818513928) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 1044946177043005514) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 127555966140424) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 981902379597906006) (lf 5906137144) (lf 10846928735012479320070)) (node (lf 16376365266) (lf 109962840244270) (lf 16376365266) (lf 16376365266)) (node (lf 13724936103172250681396) (lf 860280998322323492) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301723147) (lf 89619861700624) (lf 9003074034455920082956) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 1008885487811067920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980386013) (lf 8043744286519220420662) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 891817740988891178) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 8117333094534983532580) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1008889885857579032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443613413) (lf 9298167932724164952142) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 122610311987292) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 1008906383028650038) (lf 1062952877293404198) (lf 270351)) (node (lf 12175328519692063694914) (lf 9150404801462079504412) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 1004384090159480844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359023) (lf 127558314950744) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8707529812508821061644) (lf 11208351879)) (node (lf 1400875) (lf 1117015865977405536) (lf 1098999263142838328) (lf 1400875)) (node (lf 135804116164807) (lf 1116994970222805044) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 909817291058266148) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973581) (lf 981891930814890000) (lf 765693305077186580) (lf 1140973581)) (node (lf 31339638464533) (lf 963880281084444688) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827031) (lf 117661166649408) (lf 1827031) (lf 1827031)) (node (lf 141304224653501) (lf 122607492333618) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87971199107220) (lf 117658683621420) (lf 891802890870915108) (lf 87971199107220)) (node (lf 516143) (lf 1116976278525181976) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 14965792776) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 122609640030276) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 1080966176089964602) (lf 909830490230964266) (lf 1564827)) (node (lf 15839494346) (lf 8855446047466539712540) (lf 15839494346) (lf 15839494346)) (node (lf 7449960527) (lf 105012756414476) (lf 7449960527) (lf 7449960527)) (node (lf 3359035) (lf 1099005860212703327) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3277173) (lf 765688906225369100) (lf 5033271307)) (node (lf 59926403964941) (lf 684626312492679184) (lf 1098987173346967622) (lf 59926403964941)) (node (lf 67626206978131) (lf 981897974504865844) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528306077785) (lf 1099000915631702052) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 878304192119652376) (lf 81369766494228) (lf 12013707411)) (node (lf 135801968418983) (lf 9150666003643397701648) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 963883583377424462) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 1062954527366152242) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 927837191689322542) (lf 90165859614756) (lf 14698111123)) (node (lf 178127595151426) (lf 9150548914451132366872) (lf 178127595151426) (lf 178127595151426)) (node (lf 15638257865) (lf 122606686879752) (lf 15638257865) (lf 15638257865)) (node (lf 3293461) (lf 1004413780866187334) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 136350381572160) (lf 891810587452309554) (lf 4362346513)) (node (lf 999912930287337614) (lf 1008906378532012076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186217) (lf 860278798225293332) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260741) (lf 81368424022024) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 801730896981164040) (lf 155653)) (node (lf 15100813469) (lf 113263120072771) (lf 1062947375842525234) (lf 15100813469)) (node (lf 6510206993) (lf 131948912050220) (lf 6510206993) (lf 6510206993)) (node (lf 16175194345) (lf 1004400583371014164) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403029131) (lf 3424633) (lf 801717703244398604) (lf 10403029131)) (node (lf 1433647) (lf 8264825971336519286800) (lf 1062960575351193674) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 981902372551442484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 122606687027238) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 109964250251288) (lf 891816090245054484) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 6715317487938654404632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1135020369217814606) (lf 1990885) (lf 1990885)) (node (lf 974943) (lf 12818350136) (lf 974943) (lf 974943))) (node (node (lf 15944730714125) (lf 1080959579020197934) (lf 8560181053094384680996) (lf 15944730714125)) (node (lf 1630279) (lf 8855446045267516456984) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 14965735432) (lf 15638241481) (lf 15638241481)) (node (lf 3375389) (lf 1044957722384859206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3490135) (lf 97862440861704) (lf 1204363)) (node (lf 10773132750418740527108) (lf 138551888470140) (lf 12617023544) (lf 10773132750418740527108)) (node (lf 14430134419) (lf 1117010363385823276) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1004423673115541524) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 3506559) (lf 990895281510514700) (lf 9731940491)) (node (lf 1974447) (lf 1008885487811002384) (lf 1099008059235991620) (lf 1974447)) (node (lf 1567320846489067548) (lf 1008906378532094006) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615675) (lf 1099000915765919782) (lf 8389615675) (lf 8389615675))) (node (node (lf 702645114753925252) (lf 819744752848519196) (lf 6567788577942053109796) (lf 702645114753925252)) (node (lf 67623924883483) (lf 1080947480969183256) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258181) (lf 8043744299713359953998) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 134155384815672) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 138549404860468) (lf 9002812839971183280166) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 1134992876326191132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 127556167467016) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 115461539430482) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 134148203773960) (lf 10000375941)) (node (lf 11745419399) (lf 1117010368419266646) (lf 909835981346619448) (lf 11745419399)) (node (lf 16376365204) (lf 1135017068938100782) (lf 16376365204) (lf 16376365204)) (node (lf 16712114419) (lf 90164181794852) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 738671707312914452) (lf 9731956871)) (node (lf 837769598262853778) (lf 900819990696345616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2072797) (lf 109963645550650) (lf 2072797) (lf 2072797)) (node (lf 68727329366109) (lf 105014769680426) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13745439023113) (lf 95668450738220) (lf 801730898189238308) (lf 13745439023113)) (node (lf 139100906021021) (lf 900819991233216536) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449944167) (lf 8855419057754612645974) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 134153237921908) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 1135014320695902262) (lf 9002812842170206535722) (lf 778267)) (node (lf 14698537163) (lf 1134992876326354972) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 1004393985764278284) (lf 16980484331) (lf 16980484331)) (node (lf 3162419) (lf 134148203995224) (lf 3162419) (lf 3162419)))) (node (node (node (lf 891803995751956615) (lf 3195245) (lf 846766899294666764) (lf 891803995751956615)) (node (lf 90068884532266470469812234) (lf 1117024662070427760) (lf 12617187396) (lf 90068884532266470469812234)) (node (lf 9076798001593970114710) (lf 131948912050228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 122606553071652) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 1134996725959720976) (lf 801722101290909716) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 1135017066924834832) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 140752589668572) (lf 138551887888448) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104127525053) (lf 122607492431922) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959660571) (lf 136350381572140) (lf 1062939679261130788) (lf 3959660571)) (node (lf 1441222253865320504) (lf 1008916277895102488) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 66528037642343) (lf 127558314950719) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260681) (lf 120952655151172) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 13423108160) (lf 1098981674580869162) (lf 1564815)) (node (lf 15839494284) (lf 109962840096812) (lf 15839494284) (lf 15839494284)) (node (lf 16175194319) (lf 1044940126306500620) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 738667307118723080) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3293515) (lf 90165859352584) (lf 548871)) (node (lf 1008894837687255184) (lf 119860189937731) (lf 1044938479589195826) (lf 1008894837687255184)) (node (lf 184724396556304) (lf 119860189937708) (lf 184724396556304) (lf 184724396556304)) (node (lf 1153054011731837160) (lf 105015978131476) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624270987) (lf 3187075) (lf 76970377805836) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 702640709660016656) (lf 1044956072446328924) (lf 11142328850567594852390)) (node (lf 9224371956933029675210) (lf 1135024762163740724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 122606687125542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29138736029715) (lf 981891931351760920) (lf 1062952876085444628) (lf 29138736029715)) (node (lf 35737953558553) (lf 8264843990133075312664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 1117010368754810966) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 122609103093816) (lf 2105591) (lf 2105591))) (node (node (lf 10477894764999764770828) (lf 102265520603188) (lf 9002956954059747770404) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 9298239960631389061144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016073) (lf 14965833736) (lf 16712016073) (lf 16712016073)) (node (lf 3522845) (lf 1098987168514957382) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3227993) (lf 5906038792) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1008919579315667022) (lf 12617187384) (lf 88255274414894044026257412)) (node (lf 120410953375891) (lf 1117015860944044076) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 1062954525352886292) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 102265520676922) (lf 76971720081420) (lf 10537279629)) (node (lf 1466419) (lf 9150368766067990708240) (lf 990900775847395398) (lf 1466419)) (node (lf 1810651) (lf 963880283634581558) (lf 1810651) (lf 1810651)) (node (lf 16980599003) (lf 122606955462698) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 109964250284060) (lf 9002758795676143108132) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 900815593186639896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693605) (lf 9298122896727891165262) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 108864470483014) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 100066497396790) (lf 1044926379994841126) (lf 6936696433977169445004)) (node (lf 1646790) (lf 109961632186396) (lf 1646790) (lf 1646790)) (node (lf 15772246187) (lf 129749620613128) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 1044957723190165586) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3490145) (lf 129749620555784) (lf 1105927)) (node (lf 127005338427527) (lf 1080983768276009050) (lf 111056580591672) (lf 127005338427527)) (node (lf 48934106587159) (lf 9150666020136072118318) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114405) (lf 103365099642916) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706443) (lf 109962102702096) (lf 9002749779680795328532) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 9150422809263519252496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 1117002671233892410) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 1044940128319766570) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 48929945329673) (lf 100060054863916) (lf 801730899531415588) (lf 48929945329673)) (node (lf 138551150198940) (lf 9150404799263056248856) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449927719) (lf 9150593986731289870426) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 108858027065412) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 109964250529850) (lf 945849385739550762) (lf 1319067)) (node (lf 14698504331) (lf 1080973872201596956) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 122604942196748) (lf 16980484325) (lf 16980484325)) (node (lf 3391797) (lf 1062970465587028060) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 738667310608580620) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 1135043453861691459) (lf 134153036005444) (lf 837765199679471754)) (node (lf 66526963769369) (lf 117661166649396) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 1044925280483532836) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 89620398571544) (lf 8560090972305744085012) (lf 3422724115)) (node (lf 31339772698647) (lf 9298086833846011674640) (lf 31339772698647) (lf 31339772698647)) (node (lf 140752589668512) (lf 1080977167783411776) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445872513899808129212) (lf 1004413779524010034) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 103365099585572) (lf 6107389979)) (node (lf 565315) (lf 7896134288639582126104) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 105013292728328) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244301) (lf 127558314950724) (lf 3244301) (lf 3244301))) (node (node (lf 2214830105) (lf 117660831105088) (lf 990885382684606506) (lf 2214830105)) (node (lf 5302214671) (lf 13422198828) (lf 5302214671) (lf 5302214671)) (node (lf 16040911023) (lf 1062926485121916940) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 76970377445384) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 91263223513096) (lf 1138821)) (node (lf 352291) (lf 123158725681248) (lf 891810588660383794) (lf 352291)) (node (lf 63228026216531) (lf 138551887888428) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 122605479165972) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 3416479) (lf 76971719983116) (lf 1155085)) (node (lf 11745452175) (lf 7600761199080276983824) (lf 1099008064067895404) (lf 11745452175)) (node (lf 9224371956382669815962) (lf 1080987063388209204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754200477940) (lf 122606687289382) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182836929063844724740) (lf 1116982327987077144) (lf 1062930883168206868) (lf 10182836929063844724740)) (node (lf 66524816023605) (lf 83566373732376) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 1117012567778066522) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 14965997624) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 113260637044788) (lf 1098968476817227812) (lf 86322065875085)) (node (lf 113812943986823) (lf 85766202294300) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 111057050353672) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 122609103208522) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 12617023496) (lf 2483101701)) (node (lf 30239724199943) (lf 1135020366734786638) (lf 134153036005432) (lf 30239724199943)) (node (lf 14832787605) (lf 1116988373152989230) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867109) (lf 1099000914557960212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 878285499884830736) (lf 1044912086343942156) (lf 1140973575)) (node (lf 63225878437907) (lf 927820693310439440) (lf 63225878437907) (lf 63225878437907)) (node (lf 14832853149) (lf 1135017069474971702) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 105014769516586) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429659287) (lf 981891931620196380) (lf 7305676355290286866468) (lf 14429659287)) (node (lf 103916399583387) (lf 927825091356950552) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906709733) (lf 9298140911126400680014) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 12819333208) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414155484147122316) (lf 927841589735833654) (lf 103365233803302) (lf 8117414155484147122316)) (node (lf 1900745) (lf 1080949679992504348) (lf 1900745) (lf 1900745)) (node (lf 62129722662957) (lf 134155384815624) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391789) (lf 122610311200856) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 666609714423037964) (lf 4764803079)) (node (lf 1908903) (lf 1080987066810892384) (lf 129749620555832) (lf 1908903)) (node (lf 103366625961301253300994070) (lf 1008906378532012084) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147507) (lf 122606552907812) (lf 8121147507) (lf 8121147507))) (node (node (lf 7600842263877932630150) (lf 927848735286345744) (lf 9002758786880050085908) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 1080943082922835984) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 9150593969139103825978) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 1098983323848310826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107210760) (lf 13423108140) (lf 9002812838871671652388) (lf 84628054252200188107210760)) (node (lf 532543) (lf 927825091357048856) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 9298240000213807661152) (lf 16577798375) (lf 16577798375)) (node (lf 3252619) (lf 122609103093828) (lf 3252619) (lf 3252619))) (node (node (lf 1826977) (lf 981886984287633466) (lf 1062942977796014122) (lf 1826977)) (node (lf 14832722061) (lf 8043708243428550230044) (lf 14832722061) (lf 14832722061)) (node (lf 7584211047) (lf 122604942295052) (lf 7584211047) (lf 7584211047)) (node (lf 3424567) (lf 1062977062656868447) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496839159812) (lf 3482023) (lf 747674507715854348) (lf 1188963496839159812)) (node (lf 8633913991695749628042) (lf 684626311687372816) (lf 990900782289879110) (lf 8633913991695749628042)) (node (lf 1549304248956297240) (lf 136352864600116) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2039929) (lf 1062939679261450276) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 819744752580083736) (lf 81368424316948) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 9150566924451595370512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 827427) (lf 1117015860944044096) (lf 827427) (lf 827427)) (node (lf 1056887) (lf 1004423675128807474) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 109962841055278) (lf 1098981674178215972) (lf 12550643867)) (node (lf 1630403) (lf 9150512885654113337368) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 90166329114632) (lf 16175145191) (lf 16175145191)) (node (lf 3178773) (lf 134153237332036) (lf 3178773) (lf 3178773))) (node (node (lf 2214797329) (lf 123158389325888) (lf 9003074050948594499626) (lf 2214797329)) (node (lf 131405532717255) (lf 837769590141796396) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 860277698713649172) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178821) (lf 765693303332175880) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 93464394285064) (lf 1138823)) (node (lf 1400995) (lf 131954818703472) (lf 1098976173398622258) (lf 1400995)) (node (lf 12470512451469747699730) (lf 1135020364117164076) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 1004418175557320724) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 103363488808972) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 819734300642869264) (lf 120952453791812) (lf 131403384971431)) (node (lf 68725718605853) (lf 1135043453861691444) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 1062940778773078054) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657349) (lf 89620667007004) (lf 1098959680724205588) (lf 86321931657349)) (node (lf 11511308765289750364184) (lf 927825091356885016) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8929278100447367282850) (lf 1135030264822464608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 127558314950712) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 123158389325876) (lf 9003056033251550101540) (lf 88521223348365)) (node (lf 118211393151111) (lf 981870486713892892) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 6376062984) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 1044946171204460618) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 129754989428744) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 1008923975214694486) (lf 120952453627960) (lf 10847144912193109418018)) (node (lf 14765670548) (lf 927851486078681134) (lf 14765670548) (lf 14765670548)) (node (lf 13724918087124272316468) (lf 765702102982148132) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239495) (lf 783715955024183312) (lf 6272631656766815633428) (lf 3154239495)) (node (lf 92487031319405306755432466) (lf 1080943082922737680) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101304989) (lf 8855446061760190873654) (lf 15101304989) (lf 15101304989)) (node (lf 68727732084845) (lf 1004411579963850794) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 1116982328255512604) (lf 8560054952304818077732) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 1080947480969248792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676901) (lf 9150666037728258162766) (lf 15906676901) (lf 15906676901)) (node (lf 8657838145) (lf 127556168155240) (lf 8657838145) (lf 8657838145))) (node (node (lf 516129) (lf 1008913531129298998) (lf 1098981674312433702) (lf 516129)) (node (lf 12175256455500754599946) (lf 9297978754052024352796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 860277698176778252) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408175) (lf 129755190755416) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3260777) (lf 9002677717688710758412) (lf 13355835527)) (node (lf 32438747504683) (lf 1135030262339436640) (lf 1062977062656868408) (lf 32438747504683)) (node (lf 1108007568553951430) (lf 13422297140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798647) (lf 1004413778584485924) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973577) (lf 1008895936393117712) (lf 765693306419363860) (lf 1140973577)) (node (lf 64325255864357) (lf 981894679593959440) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827023) (lf 119860189937728) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 105015978377266) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268885140) (lf 119857706909740) (lf 945846087204667428) (lf 10268885140)) (node (lf 1564859) (lf 1134990677303099416) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 12818571320) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 12818513988) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 1116994973108994106) (lf 103365502238762) (lf 1826971)) (node (lf 14765605004) (lf 9150593952646429409308) (lf 14765605004) (lf 14765605004)) (node (lf 7449960495) (lf 76972190007308) (lf 7449960495) (lf 7449960495)) (node (lf 3391803) (lf 1099005867393450088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885804043) (lf 3309941) (lf 846770197829599244) (lf 2885804043)) (node (lf 59926403915789) (lf 900803498021683216) (lf 945866985039347786) (lf 59926403915789)) (node (lf 67626072694859) (lf 1008919572671742004) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 1004396186532397094) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 89620398735384) (lf 1044916484390191124) (lf 14161191059)) (node (lf 855784546461073558) (lf 9298239956233342550032) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942147) (lf 981897981886939214) (lf 942147) (lf 942147)) (node (lf 1007727) (lf 1098983324385181746) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 963865988708352046) (lf 1044925280483311652) (lf 12550627467)) (node (lf 178125514752004) (lf 8265123213309972791320) (lf 178125514752004) (lf 178125514752004)) (node (lf 136905372803301) (lf 105014769303560) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 1004418178912763974) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 136352529055808) (lf 945853783786061874) (lf 6509830161)) (node (lf 1071978770998050958) (lf 1080963973643681836) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584194665) (lf 1004393986301149204) (lf 7584194665) (lf 7584194665)) (node (lf 3293509) (lf 81369766199304) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 90163711868936) (lf 286725)) (node (lf 10805780625) (lf 113263121031246) (lf 1098976173398360114) (lf 10805780625)) (node (lf 7583948817) (lf 136347495432236) (lf 7583948817) (lf 7583948817)) (node (lf 16175177961) (lf 81368088772628) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476770955) (lf 3449251) (lf 846774595876175884) (lf 11476770955)) (node (lf 25841409253391) (lf 8855121781696298680336) (lf 127555966140504) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 1008923970718318644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643491687329514818043960) (lf 105015978278950) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 909830488754569236) (lf 14161436819)) (node (lf 35737953558581) (lf 702645109048705048) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 981902379933450326) (lf 1876163) (lf 1876163)) (node (lf 909407) (lf 6375899192) (lf 909407) (lf 909407))) (node (node (lf 51129237069845) (lf 1116988376039227438) (lf 8707755005684329529380) (lf 51129237069845)) (node (lf 47834057990151) (lf 9150593950447406153752) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803273) (lf 12819333128) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391773) (lf 1062958370959122502) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3539287) (lf 1098976173398310920) (lf 1335435)) (node (lf 10773348927599370608674) (lf 963883583041880142) (lf 108864268189752) (lf 10773348927599370608674)) (node (lf 16309248211) (lf 1008926169741606956) (lf 16309248211) (lf 16309248211)) (node (lf 16577880243) (lf 1044940126843371540) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 3539327) (lf 1044938477039058956) (lf 10537246859)) (node (lf 16174669969) (lf 1080943082922672144) (lf 909835982286176326) (lf 16174669969)) (node (lf 15101305051) (lf 1080963973643763766) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 860285396771553322) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 837759151358033948) (lf 747687701855387684) (lf 1237015)) (node (lf 11584834533905444192282) (lf 1116976278525018136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047258149) (lf 8265105228598277226574) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 12819333188) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 138551552344116) (lf 103365233541158) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 6715398554930970476572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 127550328922120) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 122609640079442) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 111056580591624) (lf 11074117765)) (node (lf 15503581351) (lf 1135024766928781398) (lf 108857557303352) (lf 15503581351)) (node (lf 1761367) (lf 8265069182209072152622) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 105014366765092) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745239183) (lf 89619861864464) (lf 738671708655091732) (lf 11745239183)) (node (lf 1089973376620322978) (lf 8264961079325340647440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810589) (lf 927851486883987514) (lf 1810589) (lf 1810589)) (node (lf 14020102025499227619436) (lf 122606955724842) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48929945346069) (lf 10939170860) (lf 7305712384087305895972) (lf 48929945346069)) (node (lf 12685099164) (lf 7600878297068635340824) (lf 12685099164) (lf 12685099164)) (node (lf 7986815079) (lf 9150566962934502342742) (lf 7986815079) (lf 7986815079)) (node (lf 17249018081) (lf 134153036005471) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 102265520652346) (lf 103365501976618) (lf 188431)) (node (lf 15772278987) (lf 927851484870721564) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 860285394758287372) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195187) (lf 134155384815704) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 738667309266403340) (lf 13745036271623)) (node (lf 102816082649227) (lf 1135039058432458864) (lf 120958896275524) (lf 102816082649227)) (node (lf 66526963769431) (lf 136347495432244) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 990882084351082532) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1135014318145765392) (lf 801722102096216084) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 7896134284241535614992) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709958095008) (lf 963883575726948416) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445872513900345131228) (lf 891817741525762098) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107144219) (lf 138549404860460) (lf 1098968476816965668) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1080973871933161496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642341) (lf 105012755791880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 122610311200836) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 13423370304) (lf 1044928579018194986) (lf 1826959)) (node (lf 1695823) (lf 100059182432300) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1044912086343999500) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 765688905285599240) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 1044925280483049480) (lf 155659)) (node (lf 1335331) (lf 119860190797914) (lf 1062952878098710578) (lf 1335331)) (node (lf 184725470298128) (lf 123158724870188) (lf 184725470298128) (lf 184725470298128)) (node (lf 1990771) (lf 122608164175892) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 3219847) (lf 891789696731381772) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 702640710196887568) (lf 1062970470955843676) (lf 11142328850567594852366)) (node (lf 8191345281055680184474) (lf 1008926169741606964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 1004411579695415334) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496389) (lf 1008895936929988632) (lf 1098981673104474132) (lf 15944596496389)) (node (lf 66524816023607) (lf 8855139800492854706200) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 1135024767264325718) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 122609640030264) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875818004) (lf 10939269172) (lf 990882084149723172) (lf 10478164982626875818004)) (node (lf 12027736550504384708614) (lf 9298275989428408090648) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063176) (lf 108864469516296) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359007) (lf 1099000917913403462) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 127550328602632) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1080977171206242382) (lf 120958896275512) (lf 15369281669)) (node (lf 133605361344659) (lf 1117024657037197356) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 1062972117538930708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 119857706909763) (lf 9002902897670079692812) (lf 10537246853)) (node (lf 32439284441139) (lf 819734300642934800) (lf 9002956974950468698186) (lf 32439284441139)) (node (lf 16980353243) (lf 1008916279908368438) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 105015978311722) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893331) (lf 927831143905607708) (lf 6567806592340562624548) (lf 10268893331)) (node (lf 103916399648939) (lf 819738698689445912) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 8265123242996786741326) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 122608835592262) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 107214598045750) (lf 1062940778772758566) (lf 8117288054694580748428)) (node (lf 15570903238) (lf 927827290380206108) (lf 15570903238) (lf 15570903238)) (node (lf 9224444023324234301610) (lf 129757338238984) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 1098993765584724050) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 134148203937800) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 115454627168312) (lf 8486322024707295297670)) (node (lf 48934106488855) (lf 837769590141796404) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 122608164306980) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222791) (lf 109960827002896) (lf 747678905762365460) (lf 11745222791)) (node (lf 31339638579237) (lf 109960826978320) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 8265069188806141919290) (lf 794719) (lf 794719)) (node (lf 14020102025498824900700) (lf 1044957720505810986) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 48932092846101) (lf 102265520603180) (lf 8117369123332002562084) (lf 48932092846101)) (node (lf 138551150198940) (lf 9297978751853001097240) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798631) (lf 9150666044325327929434) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 122608834625604) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 927843788759089210) (lf 93464394399786) (lf 1319063)) (node (lf 129207314800843) (lf 1117002669220626460) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 105015978065932) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424565) (lf 1062972122370768988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188959098322862084) (lf 3408241) (lf 8560027917512914272268) (lf 1188959098322862084)) (node (lf 1053944579064422562) (lf 1135043458626453624) (lf 909835988997062726) (lf 1053944579064422562)) (node (lf 1549304248956297302) (lf 119860189937716) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781943) (lf 1044957720103157796) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 783715955561054232) (lf 8707664924895688933396) (lf 5570207763)) (node (lf 30239992635415) (lf 8265105194513416765456) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 1117005965339246656) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 1004418177570586674) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85232590957988797898440714) (lf 95668450885678) (lf 990895283121127460) (lf 85232590957988797898440714)) (node (lf 581699) (lf 8043708241229526974488) (lf 581699) (lf 581699)) (node (lf 1621361844068098150) (lf 81370235961352) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293453) (lf 129755190755396) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 119857706909760) (lf 1062942977796276266) (lf 2214830097)) (node (lf 43435743043599) (lf 123151745187884) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 1062972117002059788) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 76971719622664) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 103365233393672) (lf 1204357)) (node (lf 417827) (lf 131954818023459) (lf 9002902918560800620594) (lf 417827)) (node (lf 50033618214931) (lf 1008919572671741996) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 1004411578487455764) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944059559947) (lf 3441021) (lf 1044912086343680012) (lf 15944059559947)) (node (lf 16040452267) (lf 8264843985735028801552) (lf 108857557303364) (lf 16040452267)) (node (lf 1810525) (lf 1117015860944044084) (lf 1810525) (lf 1810525)) (node (lf 136905708437736) (lf 1004423674323501094) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10182836931262867980292) (lf 1116999920173121560) (lf 1098959680724041748) (lf 10182836931262867980292)) (node (lf 66524279119897) (lf 819738698689380376) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 1135026966287581274) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 120952655151160) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 117660831105076) (lf 8707854084876131860516) (lf 103914386186389)) (node (lf 127008023060679) (lf 109961632120860) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960523) (lf 115455096930312) (lf 7449960523) (lf 7449960523)) (node (lf 3522847) (lf 990902975072010314) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 12617187336) (lf 4630585349)) (node (lf 56628003266567) (lf 1135020368882270286) (lf 108856349327416) (lf 56628003266567)) (node (lf 16443400341) (lf 8043600166933097791534) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867061) (lf 860278799299035172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 1062926485121859596) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 963849490866274320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 139103053766813) (lf 8265069186607118663734) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 93464864260138) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 7748398213060121411620) (lf 12282159251)) (node (lf 138001394393259) (lf 963853888912785432) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443580645) (lf 8855446074954330406990) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 120959098388572) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615890572) (lf 963877534855512118) (lf 990895283255345190) (lf 8117414157133615890572)) (node (lf 1663051) (lf 1116978477548339228) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 860268902083624972) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 127556167467096) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 846758103201513484) (lf 2617368583)) (node (lf 1908901) (lf 1080987068958376032) (lf 134148203937848) (lf 1908901)) (node (lf 103367511432038939215151126) (lf 1080963973643681844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 891817740586237988) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 963877532305375248) (lf 765693304271880212) (lf 1187857)) (node (lf 64324987412517) (lf 1116971880478670864) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843423) (lf 9150666026733141884986) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 1099000916034355242) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87971199107220) (lf 13423370284) (lf 103365099323428) (lf 87971199107220)) (node (lf 516155) (lf 1008889885857677336) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 9298276029010826690656) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 115461539381316) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 1008908582051905594) (lf 1098971775351849002) (lf 1269911)) (node (lf 15906463885) (lf 8265069172313467502620) (lf 15906463885) (lf 15906463885)) (node (lf 7584211023) (lf 1004411577950584844) (lf 7584211023) (lf 7584211023)) (node (lf 3506487) (lf 1062977070374420584) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1138699) (lf 3506545) (lf 846767998806310924) (lf 1138699)) (node (lf 24741897609229) (lf 6715299469142098378768) (lf 1044943977818423366) (lf 24741897609229)) (node (lf 1794139) (lf 138551887888436) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 1098983323445657636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 878301993096364056) (lf 891794094777892884) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9150593946049359642640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 1117024657037197376) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 1044940128856637490) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 109962840268846) (lf 891802890871013412) (lf 14698127515)) (node (lf 1663171) (lf 9298086838244058185752) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 122606552645640) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195157) (lf 134148203995204) (lf 3195157) (lf 3195157))) (node (node (lf 4362346521) (lf 131952334995520) (lf 103366038847538) (lf 4362346521)) (node (lf 113813078204559) (lf 100059853537324) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211053) (lf 738671709124853780) (lf 7584211053) (lf 7584211053)) (node (lf 3195205) (lf 81367618715656) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 1062942977795899400) (lf 1204359)) (node (lf 1466531) (lf 136352864952440) (lf 9003001997752602951730) (lf 1466531)) (node (lf 12470512453668770955282) (lf 981902372551442476) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 105013293285396) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 891816089708183564) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 79169132527632) (lf 127550328864836) (lf 131403384971407)) (node (lf 68725987057693) (lf 9150422830154240180278) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615731) (lf 1062972118746890278) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537345173) (lf 85766403620892) (lf 8707908119275567382548) (lf 10537345173)) (node (lf 1531963) (lf 963853888912719896) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1117024662405972080) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 129757338239032) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 131952334995508) (lf 9003074047650059616292) (lf 103914654638229)) (node (lf 127007486173319) (lf 1008892084880769052) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 14965997576) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 1044957722653294666) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 134153036005384) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1008923977362178134) (lf 127550328700984) (lf 10847144907794593103878)) (node (lf 134155184259220) (lf 1008916279371497518) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936101522781798452) (lf 1004396186398179364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301723143) (lf 89619861766160) (lf 6567779561946705330196) (lf 5301723143)) (node (lf 102816619585683) (lf 1116971880478572560) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980386013) (lf 9150593966940080570422) (lf 16980386013) (lf 16980386013)) (node (lf 68727732019293) (lf 909832139498405930) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429905047) (lf 1116999920441557020) (lf 9002776810074652622884) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 1116976278525083672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547813) (lf 9298239990318203011150) (lf 16443547813) (lf 16443547813)) (node (lf 17249050873) (lf 127558315638888) (lf 17249050873) (lf 17249050873))) (node (node (lf 778273) (lf 1116992774085738550) (lf 1062940778773020710) (lf 778273)) (node (lf 12175328513094792527882) (lf 109961632284700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 738667311078342668) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3457327) (lf 129749620613208) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 6125057699778824273932) (lf 11208417415)) (node (lf 25841543503883) (lf 1135030264486920288) (lf 1099008059235991608) (lf 25841543503883)) (node (lf 999917328870719638) (lf 113254932676660) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 1004418176631062564) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1080953530431176720) (lf 8560054943508725055508) (lf 1140957193)) (node (lf 64325255864341) (lf 1008916277358231568) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843297) (lf 123158724870208) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 122608164421682) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10738671766) (lf 123156241842220) (lf 90165859516452) (lf 10738671766)) (node (lf 1564855) (lf 927851484602286104) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 12818571332) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 6376063044) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1116999922454822970) (lf 990895283523780650) (lf 1237135)) (node (lf 15839346828) (lf 9298275991627431346204) (lf 15839346828) (lf 15839346828)) (node (lf 7449731119) (lf 122604942458892) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 1099008064269221996) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2885902347) (lf 3252619) (lf 765688908372852748) (lf 2885902347)) (node (lf 1351139264859291684) (lf 7600743184681767469072) (lf 111063291592778) (lf 1351139264859291684)) (node (lf 67626072694811) (lf 1080977167783411764) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528305946681) (lf 860285396503117862) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013723795) (lf 107212584779800) (lf 1062930883168108564) (lf 12013723795)) (node (lf 1107989974220161190) (lf 9298275985030361579536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106994141370981130044981282) (lf 1008919579651211342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 1099000916571226162) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 981880387217866798) (lf 1062939679261229092) (lf 14698111115)) (node (lf 1459221259480481796) (lf 8855419023669752184856) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 105015306240008) (lf 16175145189) (lf 16175145189)) (node (lf 3424537) (lf 122608834773062) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 138549404860480) (lf 97862440910898) (lf 6510092321)) (node (lf 1071978770998018190) (lf 1116992771199516716) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 860280997248581652) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 1062930883167813640) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p36036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435c0a691ce965f2d0c5978b3118a20c6462c4b31861a0c446334b2f96862cfc597830f16614e260248124a70f1c543858698a70b1cb43645383826a1182406c3710b3620349be437f807a0dfa9c0c1cd26ff075c0ac537d842a02041324231843208c29bdc62108794c76295859506da085403c803d26391ff642287fca6f307340eb815ea6ef14fc328477b908a1dea9bac60b0c0a1c9a118c04704614dce29d86e10ca14dc63ff877d8fca1df2126c71b0e2e0934150536f8bb20d6c05b828e86d31cbc1aa81ff06d14db63988366a6d70db41bfc52b06fd4da69a5873f0e4d4d9e1ba84dd09b60ea29b2c151029a43d29b1c08104c51f1644687c4a6c3081c952c0c901d105860b085310a5a4a920b0d17f0a5246020aec15d039e05829afc10708610bd61ac82f4a6bb00dc1bf806d26b71d443fb52b386aa4aca9acc03706fd4d5e1ba805d01a60ea29aac4db25ae00bc0b881e8a6a71f9c3ddc8a10f754d460e981e501d14d3e4248787912a1e1a9a6c13502bd4d2e35586a90a394d262d285f0a68f059c24343fd89ba034c1fe53398d62109c24853378fde2136427884ca643011407c802ea62b1a9c0b6832aa6270d7435b93118bc21c9a927c4d7097a13a2433c64b0dd506de3168107059106d60da81cd036d216e27f93390b7d1e9616c80ed022d1db6293822a8ec7154402c838e8eb74b143abc06f0eab1e6c3a8c88f0ec51d3e3a8874f24a61e843ad87fd247614e41b6915f00864c523a8c74f24a648ec29c915f0086084429b92570a6a495428f85090a064b14115827926224c823a7d02d0e9e457c10893452626495c2b1851f0a12141491d85410ea208ac17082d721f648b48ff80fb05960cbc8e78229212a06942e683508ea340b491d93450eda49341b8851f0f421d6c3fe83808e9f40b491d93450eda49341b8851f0a7a49541bf87f90eaa219c2c9874f0eae16ea3a7c51f2626495c81693450eda493429e925524760dc41bf87f50e9e21443fb875110b64d1c109854b266e18cc2b64757a6921d5a34dc6af0e4d1a5e34d870d0d2d1d5e29e9255205a48ec9a2876d249a0dc428f837f0fea1d3c42887a52626495c284850504a21d5c8d5856500a6090499b82e90c26493c16491fea693084c9a3c25123551d5e28f902d268a1db4926837124760dfc3fd875710f61fdc3a8885b26264b8492b5345806e48ea3b6c76d06da48ea98bc7410dcd1db63b6923a8f3b4c9c3ce476da626495c28f93150fee1fe43fe87510eaa1d6c42d88670f421db492893170a7a495436285fd25ea16ea98bd31324ae158c28f85090a0a457c2a0821104560f5c17082d7212a43ec91691ff045203ec165832f239d1db698a87f70ea22054256876d205a141c28183d107a60f541f39255212a037c2fe840e8edb40b428f8089212a00c491d836d07021fe43aa876d205a022484a8093239e4c5c03b9340a6871b142df534180624cfe06f809ea67b1fe42fe875510ce16f21bdc36d06f54cee27f933990c62234428533786e2164c27f524f8c22184c927810723fd4cd6108803b04fa08b2999c5930b794cc607d802e87070db41c1532f816206540ce81e8a65b0dfc2df93298ff24c9e43f8866a6430b5c99491cea6274c8429f915f2476010c28f932725891ebe98987aea64f4c9c29f915f2476010c108853b24aa147c28485070a063c4478a827d04f242548e7922d04e209cc14a832f23fe08ac16a90fb008a069497480b125a64cae103815ea65309cc916832f23fd4c9e29f915f2476010c1b6851f06fe14fc8af853b24aa4c4491d80430a3e4c963fe875b26471e8496253218f421d6c3fe853f22be48ec021836d26294c7e3ab887b0c7d4c7613287af0e9e1fd41c1531b8ce204fc18053198a12141419782caa62f09ec13b92550a7a457a98ac51f070520264049313911a1fd2988c27904fa473c0439094a61f20244468798845300f410a82770a6608a2986c52f00820e0a985c53105c208b2984c671027e1182983c1f30396138c3c788a1108d4c1608b93038f3e1de64358778a603072c41a88950f214bfe346868f0e4d4bf604380b0a5f7135c27652f98c7a13e42b652f78d6e0cf297ac4f70ad54bce043829304e14ba6092802501f2039c05840f981f203dc0f446f1a5d21e921fec5ef07f91bbe377870b0de14b3610f92cca5e304cc0ab47ad89ba0ff23afc75f0f594bbe4468808a5db14fc96d48018e9e2002003c0070002152c11f52eb90024ba64468858a5cf22343d748218eae2082972c54907194b8e3a8885aa5c315b427c86388f931d5c3e4480d877e20343d852df9012223443147a7911e1e9a406c75b10194b7644687a4a5b7086411852d98a9615b296bc139027a00ba96ac13b026e00ba969c131025e00ba968c6ad02ee1242967c4d9078a0ff2654c7db114222425adc35506d12d3604c80e296872d345ad831706162d0a5adcb4d19520c245ad4b4d862a0c1c1898b4ca59b03ec31182c8a597073c0eb81b2a5930804099815ea58f07440ec81b2a58b084411452bf84361434160824ea57b4afc95e52c3a10e419416b90aaa57f4afc8ba82cf24214b06389870b02ea0cfa95fc2d305ba450a95ed15723ee0b5c91a52bba46217f491952b980b6017c0f452b78e221c2c0c08490a56b04cc0ae437d86da0df2959c1ff06cd) (ReplayFast.packedGroup 6 0x60435c8492a8230e441ff940f8e3a118aa06c1f128171cec5ad540984164beaa03c36109ba0ff439383c70c3a1472a02c6fd0659500e2e8828ea803136c21092d08987130c9f553ff96b60a0c9fec7b70fd94fee39e8b5aa7f3173432786e6a69f4d3c0c853f78e9a1dd408a53f581924f5a9f9c165032121e63f88878a7e31d343fa53ef841613aa9f6c20b09754fae10284ea8f031e043f753e9841213aa9f3c5df05214f9641087faa7c71a8c24253e199260edc43a53df83be057a9eec4e30d964f6e4358848a7b3082497d530b8bca4f5c98587ac8f271ff43c953ab82ee324a9b6c08b01261eb29b1c11b005d4d760e58850a6b314bc9e2534784024f3a9a1c0a7005d4cbe3188444a65b179430653118722118a985cc93076e4c1e3518874a5e71cbc974c49f09c54b96083862d05954b8636485290d95314602292e8914f011499748a5899e4c1a451c36d2659228629192e08c2b084c30a489f86da4d723adc0350eb5225629493428977135c25d4893806e3142447c6ab26212036040880c911b086c9d5485786b6215a443c35526d921fe1b6935890f7166c9b1487589a24d1a433c36f25c9213e01f930a8edb08443b647a580821e92422c73f10cd20e610e92f2856f085c15b422584220892147c35b051d099610a826484c7085413143c386e20f0a1c4c36f07110e3e1b7838e85ef0d6417b42418426090211ec213047908fe109823e8477084c11d429186b60a42145c35b05150efe1b883be86530d5c194428d86b60a32115c2110455089e1088226845b084411642bd842e0af215cc21705710d9e1aa836686cb0d541b2436386aa0d8a3f9c04106f910761b9841c87170dbc1c5438d86de0e3220cc3730831106e1b9841a89071344241448789a2121a240c4d109011e3e3f9878e8fe31fcc3f847e38fe61f8a3e1c7f30f85072e42781ca8f17213c3c54811909e20423f2c84f10711dce42787728f03213c3c040118fca00423d1c7e50f451dc63f287708ed31f943b447cb8fca1f2a3acc8450eb1210e42288428edf21143b7487390ea21ca3dfc8750f7d1ede43a87b68f9f221c3e74823910e208a435c895112520d644a88348fbb22543ee47cd912a1f323dac8950f691e5e45087968ebb22843ae4833914220ca3edc8a10fb51f4645087d090ab21ac43d484190d62102417c86b105d1f6643587d882df21fc0b7483f90fe20fa40bc87f102d202e43f880a9057223c4154815911e20523cac88d0f291d36446874c903b223440e4709914e1c22429c8a30e11214645287088f2f227c38444ff90a613fa3cac85109fd1e4e42a84fe83971e540e5478f8f2e072a3c1c79303951d763c781ca82df1e0c0b740118eba00423acc75900211d4e3a980108e9b1d34008432786ae0c9a195c35706550cb61ab832c890b1344242445789a6115a22ac4d308a91166269845887e713541f943bd86e20ef21e0c37107810eee1b883ba883f0dcc20f44e3899e138a9e0c21d278113a60ff84e8a7670d749d944ed89ae13b29c1c4db27054e8610e93a0a73b0d749ce5395815a4e52959c73d25654df62cd937c849b033c126535f8c5a4d7a986c36d26194cd62969334a49f0814927531586ae4c523b1c36f0ec54ce626c9338a5ef0d7497b52d1896e4b42150c3610541100626e840084db08741364271843a09c2137c21d04dd123626c848c87a30ddc1e843fb89ba0fea1fcc4dd07f10ffe26e83fe85ff0d7c17f430386be0c0a182c35f06090d0e1ae8342867b0d7419e433b86ba0cea127c21b049d09ce10e8272858b087c16242c9843e0b22218c37908610e9e1ba83a688cb136c232446389b6118a230c4db08c10bf61af82fc86030d7c18042cd843e0b32163c21f058d0b2e10f82ca84eb087413a43a986ea0ea21d2c37507490e861ba83a087470dd41d1445d89b6117222fc4db08bd4f5e2f292ce892b136424a449189b21242247c4d9091d124e26c849289cf135c27344e589ae1392275c4d709d54efe1ba93bea72708749c9530989b64c220dbc21f036d4c6e1af931aa7ab14dc32853d382a64f46425877f910e1dfa5a6c1ef01322d340e1818ca79f047c0ac47918f22072a9e6c04107054f2e0778380a7931f5c412c84f10491f5644387d4a78f1ae464953c58c7a0e0c43ec7fd10f94f0e0768380a7830a540458270a77f018c2b083a8a77b033c065802ea7770d7c3338133060113a6267873d09c512ee25d84e8a77330bc9dbc40318354ed60f88165031d1e363f9878ca74707fc9d153b38d5e0cf29d8c5e30bc214729d7c35f02660bf2442c88711094eb67fc8feb031640e29d5c29304dd4ea638687150dcd0e061b68041022a4dc41c053a786f211029d2c4db0cda0e5c23153a3899e1cf4271933716b54e861bb85ad0a394e7e02292fc867f0d7419f455f8abe156c39342bb842e0aea9cec6af067d4c463a09310a737152402a856d00e24e6642f8767908a1d9a42bc0b7052118562a7861505e213fc120875f10ad4e56101834509964e521a0c35d06814e5e1ae86af06814e560ba81b2a72716b40498272a7231cac31b86c8a71f14942b6538d8bda17a428e4473889211ca9c5c21500f20992276c74909d94c7613d931ca0b311ac2348d1a98b331640a8814d20a9316684a814b20b1314629283808ed74b9c3b54b31a032)) (q (ReplayFast.packedGroup 6 0x138c9ed86c8879b0f342108715092152ce1bc8377091d520e12e936f193a0cb29a1c62326e504be26381d7026204bca0c946526850f36210848f08c20f3496b547d879a05fc249546982be057409092d2a8c3007c0925441878a5102a27c78b031d5106385870f27c3124c9d5c1d90f59334e35286a319a54c1ea248190a56f1e2c3f04c9d8fba1ef23c1c77f0f05325ea25818e992701140584c8b83b2124a640d2e309fd319e0c0947d256d2fce04f8bb78ee21ffa55fc56d13474b8c3fb480d84064a92240c481101a080c5db8bf3015a268696380e8890320345db8c991e6e325c55f848119163272240cabf134207442408c66934320345db8c991e6e325c55f840519022fcc4d189a1260e02bc0538c67275612064068bb719323cdc64b81fd27f61fa443587ef0fca1cbc2028c810bca4f5c3d68c93093212029d5c1d901a24d8c0d85307993220345db8f37192e2fcc9d590a501be40e279bc20528d1326664c8f37157e4c1c640946710194c1e4068203176e100c2738c969e6f2edc4068409192e31d610284e6976f131c406c80d28c22edc64b8c5b8416139a5dbcf37193a51845db8c6703e22fcc983809527f61fbc3c58c7519321d042e586ed29061abc9f98c5a98eb319c5db880d260e029405580951e6e327439e946103e2100c63a8c810192513ca56849b19260f14a1187ad0e1e52d2983cf37193a51845db8c6703e22fcc9fd87ef0fca4c1c64c87410b961bb41f094830d3a1ab49f05307a8c22edc2018c81260e126ca205307880632046338bb703e24fec3f7878b0fca51841ee83b7078a324c0b3818f0906042c209843c9e6f2edc63381f128661fbc3c58bf328c2127c79b93a31e761cf440689a313424c1c04a80e701ca02ac05294ad032640e40b1814d03d24b4c59f5307901a4c1c640840329654c1e5db8c6703e250cc3f787e5093e518498383dca9771dfc3f58366a8c31314a3054b98b5a1eb2a30cbb718ce07c464e94330fd221ac3f7878b0fca1cc424b84ad19264c2e0b386a3031e1b24242810b0c62104c220480d901a4c2c55f8bf313462684a308c990e82172c37686ef0e2e183429b8575269551862048c970e861392a11c6ad28454c2e4068abf097e325c2048c9919171d04a30480d993a2afc9858c8b192e203464c93c78e921392406d30b1916325c5db8c6703e250cc3f7878b0fca101c640880d012a4f1c24e8c9328e30f1427384e5039a1c2c24953c783e24c1c0c893f302ce51c49e38c5a901b101c640930b176e203424e9441992630d61e283dc901b101c640930b176e319c0f894330fce1eec3f787e50e622fcc98390a507fa4a041f08099186a16c49b7947b0d4a2032985cc8b0972325a645cbb718ce07c4a1987ef0fca21341aa84cf0812101424f84e9193231d4640930b0bca4c1c05983f90722322ca5b8c93095a51041ed54b78fca059c35181cb089a1212a5ac9a31342126ca418c9307ae05ec1fd8395005d52ce1548c98a963158c1da544d84e209b42d6944ca95f14f496d54ad96b652ae0c894a98f161fbaa53c4c507c95296a2d8382a94705c40b9802ea8e3058c0b39470a94305d49cb549f84ba1eeca49549d82e2046c0d8549b8e1a1c5437654998ee221a2a4bc6690e4d52563138726a927177c147549180924b6aa47c56d291b4b8c3cd548b8d6e0d02a44c42109221c5423053ab97e6125c24c93ab0365521e35684ab0dd952163a184baa9072fcc24b849b0dda1ab4649548182ca1a94196547d836e0cfaa34c74909d550862d1826e97e751a4154946928422fcc64b924f8e92493aa1bc73128f52fce55f942103fa10146408c6727f61fbc3f387e90fca1f6c4359437193a132c5f95437a8421aec1a4817528fa50dca3e8c670e7a508424c86a30d961204a3fc5b107b551f62639420a8f72d6c365947990d61fa2a3bc7e509092fcea108bf3068a316ca34946d19260a94353816d186a097419654758b160ed2214d3d7078a0344066848f085200baa39c82308b151c62498c92a8d35084a13946889871d0c2615469993251a464b546f823e0572a36c6ad28d705dca115469a84210242018abf1902519e10180ad254951960578123035d50861a89421192e518e3a184bf09c9513e0b381651926316c356944e90cb4b8c432542186a2508464c82a90e822afca30c40518ea32042e5945f8b164cb2a10d42106a14fb63a193eca8bb08aca2dc7a30ffd51661b3878102a9515e96a8302a8ab1ae424a545382660c02a28c5050591513e1e2944d8302124aa25c7870f2151263c6889ca88f05b4353832ca0ff41fc13e91eea80b1eec3ed9405051d511632386e689030edc1e28c930d46120436484130c62131c21d544382da121aa20c607076950fe15f82fca60f0edc1e29307192550f60e881df02b150ee0998302a87309bc13693930b86029c1f0543799261ae4a11543582560552a19c73116b550c60bb8492a85f16c41f2542d8ac20e9aa15c1d901d150a60b3849d0d46121aa13c205097a139aa12c7e5113550865db8c67281a1fbc3c5840319021314a10849b19261ab41e2849303020d1aa10cbb718ce07c41a386af2842058c0b38c9328470f1424954218322063c04a810b07ca507e3708444a83b14b413e933528371e742df54198402047c0d75417878a0ff2a0ac3c52827) (q (ReplayFast.packedGroup 6 0x1e7a6e1ce9b04fa370aa8bc6e1069154561ae835f058e183c311863d1d414f269e4845888af11ac22b551386ae1a943cb5511aa22544c67f840715bd544e204840315b154465708d01080a3462a87c043264a0deaa4ac62b2929543635286caaa171d249f755098c8e193c9c6550783a21eb2a82c0ad040606caa81c0350a620b743aac0710eaa08aaa80c053006e01c4a7fd35b06f953f61c28563075d53ee0c086b9092153de39f864b0d294f6e39793daa9d31d1c34a53eb8186031401744bd897a1d1c9f554e784125212a62c1650d4a0caaa5cc74725f50bde32f812d05ed520e12e9480a8e7127c0c844578256196422b4b1d88062c72a03c53307051e264398788a643021c10e9320a7f7196c1888682a79f40c40a690fea773347c2018d02a72b100c5e6534f83e6059c24d934f09c54ade0f992b6a6c70c44094865b05ed4cc62198494a0b32d9482c8d089aa7126424f8b9c9a9f04fc2324b1389322c4a686c1f902a933566688d0d08da2d82668c46708d22da2082c6590d090406082810103d13336210845c993307dc398831306cd31361ae817503d12bee0ba834095eb05dc1e58492959b131c05783e4955b2bfc2028d4094c72e3c24c8b8088ab080409793ce864f07641c283f708aa104c24742c3898e5194a62802e82e31ce42db86a309321b2a025c17114c61024193804b098633341cf94e715d60b0c57d946d15ea120456b8acd0e7207fc5ad94f30fce2ab43ed85ef07fa530c9c98ac91897090c1504afb91c623842658afa94c70b0c2618ccd064e2bac265839f0096296c52c8a6315f71abc1a28175273a1bb437786230e1e0ffc3d68393078e4ee2531c4c3199a0c9c0b88af715d651b46a682c319aa05b4a418cf5090217bc1fe81fb28164e4c3f382a10fb6090ca618cbe858705c42618ccd064e2baca3694e7019a034406994e90bb20b0c998840914b6501c0ec84cb14c50b0e0ec80b3099623844718af505862b34531c34519324e72161c25d051e1ef43ee862682e3130c666832715d651b426594e714c629946a98afb1a9e07f40b881d903a2033406880d3189a0b0c96381b1015e4d8a161c345189505c666684c3064e2bac57d84cb29ce0e7c02583e528da353c5328a630996029c0578cd107fa53ac1e38395072600bc0b89395068a4e7437782c32773193c28e53958bde09cc1508d3d84aa0ed266bd4730fd533462618d5303fa313462494a11897335ca798cf6989309c42f394b8864f012c26580ad07c9012e66684c30b62012c57582031a7a31246168d39015a4e541518cd501d2312c12e80b3292633d43de87bb09021cec3da87dd0fce09fca05836503720b3c1934c499a7a130c6668aeb04064ee420180ad272a03a41518cd10166312412e8cef0bb24fec1474d3d8986333457582031aa630bc69e80ad272a0a8c66b80e9189a0974059949319ee4fee3dd81ff0fce4fea575caeb1aa62bec2028d3c95d72bac20484071a712bae57b840315d553ae2f780d307fd539ea738c2e873f2b8c1cf8d1ea80f102466a8d4d02da520a998ca590812298a43ec87d0c7132660e892c7036202bc998462784ba511a08ec0a707920f72025cccd29d653dc2f780d307fa0ffc1bb83d3079217340258345294206d4149949102390e7e2048d1a823b0d140da8175273a03ec10f8ccd023a048c017411d873e0e542c78258809717341fe83c90b420f4c1bb80d30bde0d8426e93930542086c1238245048609449a5851d280e326436d87270c4e19a4312804b02e204740d781cf021104760cf80f8809700bc0258197033e04740a081e8993306d464c94f9a97e4af2a03c5cd07fa0ddc9a585ef0dae501aa7bd4eb199a203415554f1865a53c45ad54f583fe53ce12e86a702da4fec19694f18fba1fa2a75d4ed29d553be04387b6a9db0f5c1fe54eb999a02b415554e99896102455654e7985a10245544abf957e0e0a3dbc5a304e11ece2ec825d05021ecc3db87bb0fda0a3c0dd940a999b0aa466654e5a6a60a3aa50c3452941527e0ff93fa999b1d0415294e5199a2b5c5548aad03fe539ca6e8aeb0b1603042e584cb0c1a1c5c376834527f62b34a4f87e6a9cf53946668ad703fe0a945568aa911c623843a085e50b9618342ba857f2696132ca3686ed15ea0d149fd8acd0fce0974353816d0fb60cb2666c5cb29ca1014152874129d253aca7694e7199a1abc1a284cb0dd953b6671945f19dd3336666945f19a153ae621945f189153a6609945f1835539e05b94e503fa1d0412e93fb0fce1eec3ed828f0dfa1744196860d02da162c68a94dd28db12cca3654e589860a943a08af719ea30b462581fb016e346c2c594e51a72172c265860d0e3a1c5c376834519aa120412e94930f7a1eec3ee87e716b60d8c3798313060e0ca45c38cbf055a514aa72c7410bca538e2e5860ca9c3097414087b30f6e1eec3f6828f0dee2d6aa6fcd1b29bb2b8c2028d02a9b705d49ce54d9860e2b229b7c1fb26de1cec3dd94d78fce0d9aa6ad47d030251341a0548399aa30b462586a729054ade0b286a709360cb495b8190a9a70464090802e98cf1c2c63354d188421182a67c53b0ca153360298240a99716ac13954c98d461b2aa63d2b7031d53160b8811b035d530e1579314a9830abc19554bf81f60b12a5ec13f08c552d609a8462a7b7) (ReplayFast.packedGroup 6 0x4d046b98ecd0a4e35e4aa48d932b423d2a6c9c54900aa55b2432c8652ad603646b98d791b2609e4abd8ea69b273f4c6b98ecd0a4e4b146c98eba90cb03646bc954910ca55ec7734ebf844e1e763ce85bc90cb03646b98ecd0a4e35e46be885910023afc43285932af63baa75fcecd0a9216c46b98d7904f255ccaa18ebf1f0701547c14d8f8b7a55d44344d7d8a92357e2fe856a904f0d84155422980de4e642b540d99b1e03641148d671af2550c6b982771af908a66b98d8f01b235e4aa1838f1d9a149c11495a0871f374413b8eb481b3363c7e98d731d9a149c1088d792a920d4cab792c50f321e843cd88010ece1ff497195a11abe3d2c6e8958506de1524ac19595071e01bc2b681f502561d3406c80f101ea1e3c4138456aadf3f4c6b98ecd0a4e4b147e98d731d9a149c3d087fd26830e0c6c44dab8d0215b26c7cfd31b1e36ac75dcd891d9a35e4aa48f4b0a9235cc29380552ade4b126d5cd8f1fa635cc7668527258a364e6b98ecd0a4e52926c7cfd3268235e4aa18d731d9a149caa483830fea4bbc1148d8f1afa09e46d583d71b2637ae040859b07d20efa114c7ff0f4635e4aa18fd31ae63b3429382212ab655246f5876d1d763b6413c8228a68335e4aa18d731d9a149c110955b2a923d2c75a82791ede0f5c76c8f510eda02042cd83e92b3e1e627e9cd731f3700d40218d889f070fa41c64ecdaab635e4aa48f831ae6088438d835d0e4a079438981d303b60d846d280352b4e56a47668fd307b20f5c76c8f6909d6124c2008f9b075e56841f48c3d19fa33646638cff0ffe07fc3d194f304593b366b9955b1af24d0413c8ecca683556c6d295a91ed256843ff87a3268235caad3d5a92ab63794ad38d732ab635e413b8ecdaa863b32ad4d55b1ae60884ac355a7aab635cc6d28035258a556c3d087fd1ed256866b9803507054d0601a92c49caf1dbc9a04d73ab42395c6b98e50ab4b569401b80311ba156966c4803d1acd568e2a4856a90cb14842a485fd0ad621942de55a184a235e272bcd7904a2395aacfd2ef077d56166c480551e95395e728955b1af2395c1288e6a9caf14946bc954907061fdc97182511cae391cac29528ab3b03bc08a559b85ba0b84704559982a2540a6b9c043006e35caacbcca10622338aacac07900f63ad4ab58f50ab270b741155591806e0e0c9ad806eab1f20043fa8382ab1b00dc3ff87f70ed24b8c0388311271d562e3b48070ab134b9c132554386ba0d7c1b0826f2a8609b2ac3d5870a4e149472855879ed214cc73555858d023982ac1c05500e1559e01f814b0ea93e2e28986509db30d74abd8ed92b063dd4a8b8f269db355ec76c8e411c8e0d741698e771e5b545c7254ed99db23e2cab39531008655247965567808655243708f2d9e7a3cb41c18deb1b0d3e2e02195491f163f642a48db100aa559c1c14ed9aaf60b5c16e8ed8ab07394416b8ee0ab03010ca2e557f80aa052c038557d829635caabdc35d06be0d8416382c50a1a007c127557986ba0d7c7ba951b1dc155de03c809eaaeb1e8c96255738e360d74392835f06c255cc28585af049e0074136557386ba0d8413c826f1af955c63d087fd26d555be3cc87a10f3620043b392e32adb219c03784070ad537ae01a854900aa0d843ff87f70ed24b8c037856b01ae17cc155422986ba1db411482d51bd638b46fd8f40aad70d741b095698b5a024c13a55678ffe1fdc3b487a325c601c43b6856d062e3c82ab2c82510a1558e01a82d70ed95586640856caabf52342b5555d8b2a1e5274dc63d1d361db2aadc2551af155662cd83bea9af1f44a6b555788da350aa99c52305b254caaaac8211009523e293948f0ed9554e2348d4caaa314c416b822a95ef11ac2368aee95e72bcc544846915ed553e26a80c10395553653b830f14f54c0e07682d5260554ce3099532aa971d643d0554986be0d84aa3c56100c6093aaa2c03f05b6052c98155438a160074127545da8ba0e0aa9dc533008654eaaa0d4a9031d54fe0a88070aa7b01ec3d0876f014154eea52822caa7315241c455378102166c1e055358dca06ac1a655338cf618f2a8ac35d06be0b36083862d05993a1e99385be9d070d741b0952e9c6f0d741b094209bf706941a34d799d0e37eca8a8d791c6e07841ae871303a6076c1af87212a6254cc12b81571d060d1c59781af0dc61a4aa99c71b06ba1c4c11883470a7e06ac373551586ba54541a48e86aa2b35e471b95151d0d546e31182c6aa2b3a841ae81d303b61b94a994ea18a7a08c26fdce871bf63a2e1ae83469bf737ec1ae8d791c6e012438d871325b614f474381a90dce0d2273fc079014137ee6bc8e371b8701249764d799b8635e401a95350f424b142998e8a9b87545473f951b05ae3a8474382d51bf60d741a38349034a1b846e155359af200d43fe94071d1554ce0d78346aa630d741a4552f810e09b2981c11526061db2a96c055071d54ae01f8115260608aaa94c549271d546ea8e951aaa4f010ca0355258aae0e9aa91c61b01ea1072a8ec1e103a6057aa8dce8306be2cbca8e858d2a3554860a78114aa3f2cec59c8499168154761af8e83165e1c4c3908698aa370d7ca8ccc5316660c3462e551586ba0d7c16382c5297e188c0758dfb1d420b8401f853104561e843cf877b10aa0454a8a81430cea2cbc7414e9b90aa)))) (q (q (ReplayFast.packedGroup 6 0x370c3734b0588ce2e02531cb050e321c4453186e71fba3c7426b8b2916422cea594c2df2b9e38aa590c4dd166a172c2018b3c94c71c4438f8b050d263f747e584d709b22c845318b29093218dc59c4b299e3a078c38f8b4106160b745a78cfb1cdd2c865c48b3b0c6e2e1a582cb0516412c2e5858b2916fa127c5c14b29893612745c44b219f96227c26b84d916762ce424c8b410c962cfc2338fba960b3c747e584d709b22c14ae995d11cde0b6c1678f3f1c563be40d2862301f637a4165832f1d9e09dc5918b2109322ca2ae8cfcb160a574c78e853f1b865742ae9c89f09ae136458595d31cde14fc1188de90316524471555d39e3a078c26d871f09ba5752582cf1d1f96227c0f184db0e3e1374ae98b051cde575616d82cf1c563be49668fbb086e57541814b059e3a078c38f853f046237a46e18e2b0316192c588830b19f62c12aebcef92b8639baae9d5d31e7d57569df8fad08923e12ae9c3451e3a078c38f864b0c9e191c59795d10602046c16555d183aa077471581af04625742a49c0c12925574616d8e6eab9f1c6438886310dce573616e94e5ab6e39ba9b8c1e303aa057a67dc25106052bc69b8811295df20ac3fb489f913e0ed426b84dd09b62b6c684840519f5227e154889e95cf03042ef94e4913f079c26d81d509ba227c5778ae71a5210140748af095cf079c26d81d509ba100c20480e915cd2bbe0f384d709b6075426e8d271a96101c0748aee913f135c26d889f076a342244fc4db09ba57347e583d907aa3f5c7b68f9f0a56573c201840919f6227c1d755cf89b61374694840507d23e1444fd3bf1b523a64029889eab9b13847dd55c98e760d92adac1ff0e7a1a8c24c88871bbf51e43644dd79bd214946ef95b52b920e0c3ff87f725c61da46f484db09ba35acae693bf2b7a375aae6cd6b1bd2135c26d84dd1b8a152c029856b00e201bc236846b2b97101c69355c9806e35aaadad5b51bd1571e07e8430ab6b0db4ada885f0ffa224c6b555c588d6321aae1c0fb271157061bc935eab7f0b8411555bd8fee4b8caddc7ff0ed21fd44008d92ab73375c9df8dc4ab6f14f4a4855b58a4a136c26e95291bae4efc96c8dc4ab671cbc367547b8d7206041a0542d8e621a8ca3d46198c321a9415e539580c650b2589d395178d2c2e5858b13161956c63a286988d371d0434d55af934615aaad6c5251b5550ae0e6942a95ef1d1c9f74af395ee2bcaad5c20b297156a602c823eab4f0f9c1df55a184fa213a80fc277203d567e1e084fb083d4c8e3b79322ab37155c1d255878a2609caac2c32f272555f63a286912af71c74306533ba676550aab9c67b08dd55be356848caadb0a4c3db555b8a4e4b12aa4c07b013d550e2fe85bcaa6b152c029823eaa2f0cbc1654f8380f63e0a9c5c54900aa0e327c1c593077d3d2e2a48f829df7107caaa88669d77165413d938a9d4f152ca664e0d8efa04526a7c6711a9d380e1da83a09bff00ec01a8fec9b974f941c14dc78f4e1e6a6dbc35d03523d2a6b3cdbd00d63aec6b38edd294a0b547064d679d7636f40358e030a66010c1ae8d671d065294a8b8dfe9acf371c6db8dcb01da0b546b34e319c8e1a12716c35d2a69380ea528e311c060b8477e4dff9bfe38b416a8efa9bff14cc02183830ffe1e8c7538dff04f23f4a753c2d528ba3a9aa52c5332b01517613c8f9a9d7736f403580d91dc237447088ebb1ebb0bac7824ebb9eba3c9c01f82d501da4d047ba8ebb04561e843bd8115029e3c1275dc35d0a5a561c7b786e11d7602b41a653418a62184c11582bb0f8a1e627efc1f1295938c616b82d51c613cb607a8f2c9fa714cc02192c49f3714cca874f4b8dc60d2a796c61b083d3bae0a680709c8f1fc44454dbd80d639446de8e469cef19d42b64e418e6e1a1444587f106cd37d639b836680fb084c03e8057002136f66de852b0a5e39cc73b835d1e5936f67208dbd1bea0d746fd8e4a9c83390407682d12afa0e023afc75f0ffd01ae0358eeb1b7a54541ae835f297e0b1c3118e4b06ba0d1c0d584429e431ba41ec86ea9dd70d741af82c5058e005c28292da9db30d741af951a9d9b052c1c0406b855a01ac29985312af1359e11587a10ef604540a58d6680d701ac6bc8ed91d993b9e2ca85bc9db3010c76c82e104561e843fe930c9db3010ca2e835d06be0b6c16386231e413b361ae835f2a36010c718959b28b909d6029959080d735e413a82ad1ed237447088ed51d9a035c1568ed5007e0364782822b0f421d9c6c48053029601aa76ac2e12af13b3675d8f6f06c23a0c1558eb50be609e42ca8ebe9d770d8430382aa9c13060c0584d7986ba0d7ca5f4d7380a601c213ac35d06be52fc13a4d6d8cfa18f213acd7304ea010c1b680d90a9635b402988930fea1ffc3fb92dd0f464b8c120876d271e0c2c70442759ae609d402194a50ed909d66b980432a2a0d741af836105c20b1416380250a26188c13a8ed51e8a5294962827906923f7c37284429ae70ab41ae835f1ae652fcabc82e11c2135cea8a8f5706e6374406c854b04260d741af8361058a52fc16380251c22183c289803f04ea1db475a87990f2a16542cd8f6f07ae3d4244ac27d258921962ca889481b335cc7cd886501b235e475d957b1df53aee6b98ecd0a4e0884aad8d791db21db43cc87a10f3620043b387fd25c6) (ReplayFast.packedGroup 6 0x3be627b856c9d9f136c26e854b0a923a6674693bf1e9d39be06f95909c57136c26e8e95277e3dfa706c3b11a2137a629284f90a9615246d4843b007a136c26c84dd06f24d7c1c187fb10aa18e431e86c51bd24efc7c48ee92b6e0b5c72c4de99d3e3a04adb82d71c7136a626d84dd1d4a4efc7c74d6589b61364ae34c9789b613742a58549191f3a5c9df8f8097bb168c2e74b3f9c3a21d4702422d8a4e00ec116487588f23cb241dc623106f03ec16544158cea4e3a0c2c36d06fe09f40c2423d8a4e0e0c0c2c03b0a4e4c920a4c09507b9015e0c2823d1bd2052402b8e2b0872370c73782771d9e2c141ee4057906e015a0a4cf6d02923e6c737414980ae10540a48bdc906f20dc7dd414982923db411e8de9007a061402b843708723eb47e58fbb06fa1fd43ff87fb103a1dc442080a10946003c234841a882b05247b6823d1bd200f40c280570286060c20a8e2b086e4e247d680fb1df20df49f28f2c882b052402b84d709b613640888fbb190a11a4647414982923f2c0c2883b1f7505267b6823d1bd200f40a4837d0ffe1df40c284db09b211e47d6837926be10dc3108ef91c5610c4076818b002e3c7408b41499eda08f46f4803d030a136c26c84dd1f3e2c14767807902923eb421b8621086638ac2188fcb031600941be83d10ffe16843b88fd704f602820a4c23d1bd23e7c5828ecf00f208547b6803d06da061402b8d65099a10547e584391c563eec0a4814701de0f4c7eb936b0fea1ffc3a6877100f200f413d931d0142027c0b686a710ea02d49804415847a37a45828ecf00f23db401e837d0fea1ffc3b88b3f1c5610547eb852b04f61654050849d1145105611e8de9160a3b3c03c8f6d007a015c0a184d909ba168420a83d101420054012818302492cfe11e8de900f208547b6803d06da015c0c580ef013a1d340338da8847b3eec0c2823d1f9620ee21c8c96847b061402b814309b2137474c87f5103a08f441d8c97086e01147d684491f0a2cfc092483b80ae383441d4f1d85aa4bb4737423d9d321fd440e80570286325c022823d1c1a049211ec185086e3eb407580fb04793a667b6837d06f6010c2958e6f1d423f5a64bce2b106e015a5eecfbb107738ac41bc14d1b51186602c8551071908f677c861b0839085e2368d2a830b3db47dd8185008238ac01e8de91fba1c4438f86911e3a19fc2408e0d107506167ee852f07061fec42a86190c22061410b823d0c79085e7ee8619042e06123d2c27b1cfd085e02b86110a5e0e0c3fa881d01de4f4c20e41859fba085c0c28fba842f38ac7ee86190c22554c29783830ff621543ff87710fea20741b680571aca1c4426b84cd0e3e137431c863d0f4a3f2c41b8fd71e7e06a47dd86911d3203ac07d841d1df204ac23482171a722f7405d81ed02ce325a74cc52f00ae050c0929389008a39bc6f4827d2a1d20ee02b814305a60b74aeb48379c563f74ae68f1c8fc706a41a847a589b2137423c849d0d8a3e7c7eb8b0507ae16841e88ecf1bd201dc20a80a08c33554c7ee852f07061fec42a87f50f8a1ffc02b8d650e22135c26d84cd0e3e13647d6837926be3be4309807d1c5603f421a84311f761a447e585050c3218e431e849d09321b1416b8bdd1fae573c73746199fba015c235846d1d32135c26d8c8680fb184c3be852f06da0b643d280ed0c7e18f40f681670c320af415d849d090a04a441b883b0faa1f8c3c7936300fa5202aa9c0570e22135c26d871f09b23eec34894e52aa6351aa72c4d709b613642359556a7a711ac7dd53b9825607e4234872f27a6138a410c593103e208440587fb0782000c9b54057a6e2015a74cc2d7292239ba706c1a51e7d2e265a7843a90cb09ec4324b7d8a2610c25bbce0d0ffd2c1626c84dd14c7024c2d683d0913f188c165441584ee53921f8d3b91a35015e02b8fba847b0b7c78e40bf803a02c202bca63098e2ddc24b889f1aca1c44266871f1eda015c7ee8b050d2214bc35180bf047a1cbc2338b11122e0dec0b381f30ff6215420a863d16fa3eb4220844d0896042c0c7878510661d743cb83f1090d2df626d84d926be10d477c82d91c55105626d84d9082a184c7d6935f1df108f602b8fdd0e3e1c4434884d7170e061633f8f1c80af3db45318b77092e227c6b284d709b6133426c84dd0c6210e42198e2b1f5a01040778449089a112c7c293bf1d322e243f987f50ffe1fec3fc92dd0efa1dc44179327022a015c5b88b7d08ea1a8c3959391112e224444287970d06177c2a6830b0479015e7b6804114c6136c26c84dd00ae3e7c1e983d51c063f5c6f4850b0a560f440498ecf04f61654abb84090b79015e0f98b770e5e137426d93bf1d32084c0778f6d00820db453184971aca13341db95d31bd201ec0c2874d00ae1d7444883df0b621b3aae9c4dd09b64efc74c82131eda0db4531889f0e461c4426c83d90c1a380c7eb85430a56164c3ca841516de100c5bf4b898082044c3bc87fb0fe502fe26b84dd171102ee05d80bf0e992e265b8846716e92c1626b84d916fa227c388871f1f761a445824b7794c6131426b84dd16ee2e24202840315160aa45c655d1a8f21b1aae7c1d503ba56dc75081aeaa3f14fc1184b83865e0d225c0c4d709b2547a5a7c4db09b2570259fc025003e03ec9b38ef90a163cb41e884791f3d2ca619783469643)) (q (ReplayFast.packedGroup 6 0x2f161ab8a6c9643164c3ca4a6d9bae375242dc2150a4255723e1c7190e221f0c42d8b2110b61f0c1ab8a6d178a378c6f786c51b8637ca5e2c04925da2bfc7a48bc50d8a37bc57f8f42978b378c57f8f3a94db216c024835700ae1c4438f92ed0d2629b47e88f190cfa094478c81e30e3e0c0c74b8cc305d63bd45dec0fb28a25242536c7110e3e0124976869300ae078c53694910a3e09441818aff1be637546e28d6b0a96014c43f8dcd0cfa56346614aff834a0d42556c2c9068529b6388871f00924bb4349805714da3c0c02b84d703ba13747a4867d1aae3504a82840515fd29b602492ed09b229b46a88aad1e0529b602492ed1e06135c536849b1aae2ab633e8f4894db078c38f8bc517be0c3c67d8bbc93470c4c432d4bb02a5216e71287c31c5e216c71a86c50e321c4437383571b76015c38f84dd10ca268c24d8a6d015a382c349867d155929b671a80570e221c7c70586930cfa2f7a4d1ce3500ae1c4438f84d91c161a4c33e8d5090cb38d402b871109ae1c7c70586930cfa355a42dc3572a3e36ea3e1c3572b6e3a846dd45f58552173a27cc52506f61fec3fb885525c64be21abc4d909ba306c6a983570b420f4400a84f9264a17d4adb8d768beb037c26e805709b64cdcadb8e5507061fd43ff87f710021da49718d9300de396402993bf1c7113e6a578df886af0d5c6d78c1b160a380402b8fb51c290d5e6d78d531836015c1ab8b051c7e165413d85211caa00f4613435780ae36bc2908c1b160a13e421a885b06ae3ae47678f5b042a09ec2ca837326750d5e02b8c1b1b5e13e43e18357160a10e42fa8ed68bf70544a8045f58a4200f41c187f725c619ec2fe857086af015c6d78521007a306c27c83830ff24c9c3ff87710fea4b9c1b6885b092e1c44266871f09b2085403c827b0b2a10e47548ebb013e228c73f85bd0f2a1a441ab831f19a605940f785f50bf6151c0c7878d8f1a1c2242dc4350a422c1427d860f10b600f41c187f525ce2194308861b08723bfc76b80fb1d760c7c16548658a4200f41c187f9264e2c14761827b2a851f0e21a87c31f4e184421c8fc690b710d47ad861108723de23e1cf61160a3b1c1b68521042a16541bf87f50f2a1e4e2a585491c5513f64d1938e89f3015c582886509f23ae401e852109b613741c187f725c62afca94854b1d7a4efc73e44f990ca015c29082150f2613f427c860f1aca1f0c7698f5a8f8713e4290803d157d1e4e43280570a421c64388871f0f861b9c348885b0f2637a464b485b8b2a09ec10a85211d9e3d9c7bc86c514da216a3e1c595042a148499e8d650f86555a769ced310b215b23e1c59504f601e429084cd007a557c2a285470a96325c1c188a3263a1fd43ff86c30d7e0d5c97387710e12098cabb87c310ad4cf62ca82150a42136426e850d0a2618841e8801d26ce555caaf854b0a924cf2aafc5210f25555e7ad8ecf06e6558299ec2511d1d1e4e1b68595042a1e4c1bf4fb58b2a09ec01e8eb38a42309e99e838290cb2c1402b8c270cf63b1c7b08fb506da2194994837e984f2c1402b8c271d8e3d847e3827b007a165433a852111463aa435d860f26ed309e02b86811e32015c5828dc3184d3aa62ca82150a420db41c187f50ff21e5499385650b79309e2908f791dae00f41c1827b0b2a1ffc45187711cfe060c6134daf80ae36bc74dc5251ee536be6d780572aae1fdc9718e9b0ada3f043408f1e9aa7306c02b8ea91aa63aca74dc4db09ba152c2a48e9a9d67149c5828eb300764b143d087fd2aaf0e0c7b95553804a04927ebc0530eb53b4e2ca92e70f2a3aec30d8611063e3b9441d8f789aa7306c7548ed300ae16545828eb30a4e550c01d85271fad309e26b84d9093a354c6134ed398363aa45828eb31da53f5e43487a311293b4e02b8527160a543c75c4eb384fa09dc7694ea98076306c7eb827700ae149c5828eb907061ffc3d18eb30e221c7c756822b05ba0b3c76b8ea927a7188c7eec69926e53f5e01d80570a4e3f743ff83831fad3f7601d80570a4e55d27ebc4d9183613742d083d100ee00ec02b852726463b3c01d8527013e3f5caaf92c49faf135c26e84070812305a30cc3e90c313e7e3408aea9b5f00c46d74e9b9f124efc74f4c1b983602541ef4c1b9f3e052460d93252b6e3a6a7d6c4f90c793a6e7d68e9b00ae4cdc21a8e5f1fba06a437284391c9239ec7eb8f3f0c224f14169834f065e390a7eece4f1f5b10e413b8e9b00ae4cdc1c187f725c63eb479f9529271e152c6d44fad8ff6215402b9337086a1c4438f86931fba3ccc7d68f029fbb06a4372834f1e7e120416e82d71d5a0cbc76d4e9b80ae4cdc21a8f5b1fba395421c8f791ec2184433d8e9b05ba3c227eec2211fb94cde29385250a4639546e18f78a64b00f40188d8c983705247cf8439012a015c0f3871109ae075438f84dd0d2603a479f8c1b185a10145544fddab6e39527ebc4db09ba395473d8e5f1cba38fc1b68525007a18441c182150b361fd43ca8fcb8a9615247ddce39277e39627d6c61105ba35b2274c1ff0e7a0d9c99b84e89cdf014c7374f9f9c2a015c7108f850a4a00f41c187f725c656b47054f8589b613742a585491bfa4efc70b4f6d89b213741f48cfc9e7f3cfc33e867b1e293cfe7e386811e493c7626d84dd0a96152474893bf1ef5105e20b83870e99) (q (ReplayFast.packedGroup 6 0x3d9c1d884d709b613846844e018c4619426f7c03f260a08aa6ebc1a5273d35ee29d85a31ba933ee16d822a992f14ec9b986e10a26173a5efc7950b22325a449c893070529b61978087052609b2449c7f725c635f22b4c32f069d1056012801701610bde019957e828b05142928df2828b334c2b18bdf1b821f0c01984db09ba37cc1b688930ffe1df42b493bf028a350417b853f086638ac74b814d14d905166f9836d19a6224c3fd88550ac62f7c6e087c31bae35ec6a984151b5254cc0a244158ad237cc1b68cd311261ffc3b4877d0ac62f7c6e087c31bae00cc715814d022610542868cfa9af737cc1b68cd311261ffc3be856317be37043e18dd700660bdc31184151bde044a20accd317be37042b187c31be60db444987ff0efa137426d8569277e380429f87f725c600cc0888a6d1d2e35ec5ef8dc10e321b8c20a93769c03375c6f7838085ef36a45ef8dc119a6158c3e182f71bdf052c5e242f79be6158c5ef8dc10f86375c1c082df178905161b688930fea20743e282d91d9a0e040a282f694db375c089818b046229b22b4cdf306da334c44987f725c6158c5ef8dc10f86042c38c81e309ae136c0ea84dd1c5605641d8814d16c22d7c5b28467080615a26e0c4db09ba3eea5efc52709b613642b18def167e2f7c6a0837926be10dc6a98da91be60b5cac04bdf8ac637bc1ab8a6d19a600d429382110e320dcc7018da90c2238047478dc10f2a1e645ef822a9b83164464b8dc11ef538067018da90c220dcc6f7856306ae29b4293821119a61c6426d84dd277e38041eb8e911c5e1e542c8859b1cfa021c1398e3f0f421ff470d4e5d868a1baa71fccd32ac6354c1978d7a9c5f334c3fa8e1b912637ca700ce031b5218441b985631bde0d5c536852704221c6474f8e1b0f2a21647004e1b8b22164c64b8e909c070dcc6f98def0ac6334c293871909b6137444980030fee4b8c70093bf1abe3e22700c5270e32357c74f4df389b6137474c42f78c360aec20e82f70cbe4f226ebc0ef01da375c6a0862d1aa535ee26d84dd1af537be6698bc51bd3149c16d95450016559a6ebc4db09b203ac07784311a81375637085ce9b8b06946494dc18b3620e475e4dbb807e56fa6a8c0ef2a411c662a585490e32334a3c9c43108811c662a585490f26354c5e28d510ac60b3c16887188f271e4c2a4854b0a86078c38884db03aa1c7c26e8563178a057c34c81511b761a045b48da90c4637049df83b09b83078c38f8e8f06064d9c00f82c89aa7136c26e8d529b7735442b182dd05be1c663e187189b5f1d443bb4d91807e04526bdcf2f277e3a226b5c7f9264e16ea6a8c5631aa21f0c38c84ef2b023b3a6abc043278935462a58549178a38ac340871f0ac61c4434c81e309b6075426c84dd0216053c0ad89171aa203bc0768d4126be354e77493bf1d0135462a4854b1c562f140a784ef07023b3a6a0c4db09ba3a4c9df8f7c99f74d9c026807099a7136c26e8d91277e35ea5efc2dd178b136c26e8f0b277e3a12536c4db09ba56e2403c0530ada1bc411f471989b613747e54003967e1f0c1ab8057086e000c72f8dc107ae10e472e8e551cd214941bd87f5103a21d438c8e428f4f021c1384719967e4b34311883b06ae1f0c6e0871903c6077438f83030f4e0d043e3c5a310711e9e388871f1fb9000e59f87110e3e000c3d384391e320b3c77a93d31e751e9e00180570a4e2cfc1ab8a6d07ae1f1c3d38f5500860e0c3fb92e31e1a3c7429382cf0ada3bb4798867526851f1e21b87110e3e1a6478782cf1dde4d0c79947a788f2015c29384d709b6136426e83b51a2233f43d383a3009a13847b08d9f080a56423d3c47909c23db47bf40058ed2201a001cb3f06ae015c3d38bc51baa19d421b84391eb63d9c1eb8f5508f23b3c293856d10b22184977881d0f4608ac00180052b3d1e9e5e28bdf167e015c293843703c61c7c7678f5b1d1a0c0c78492cd1dca186c07a82eb05761f1c3e487a70f3e0904000822a8eab00d402987549987135c26d8c1b9836571459d4c1b88ce11b459b4bdf967e10dc5e28f5b09ba136c9df8bc5167e0d5c6ea8f091e9e0f5c7aa805708723d9c23c8f6109b6136434084491a8d2f1602b85272b012cfe3e1835700ae36ec6fc8bc51c5e2f7c59f80571f0a1f0c6fc85271c2a010c1c187f725c639da59fc3d71c363854293804307061fd440e83d91c4a306c3108623167d306e9b98e0e97bf38d41ab8dbb178a38bc02b87c31bf238545ef83d71c360dc429382111f0a010c1c187f50ffe1e543d185910b363804043827304560b5c60d8e04992f136426e8c2781120f425e2c7c31bf2015c5e28e1498370cbc7074bc58a4e3e1402183830fee4b8c6af47c3978a011c97687c297bf136c26c86110c263874ae08e048f8729845e287c30e461c441ec8e2f0c1a325a530cbc50f860f6402b87c3178a306c388871f14c2370c3498c2717be3c7c7f0867d09fa0dea613c057178a1f0c60d8a610e221c7c3498bdf184d325e388871f0d26015c79f83b50bfa347a5efc7230e22183402b84db09ba150c2a48e0307562f7a613c5fd06f61fdc9718f3f0ad1298639187110c1a0f5402b8c1b086a1c7c7b98ecf1e123d6c7aa85fd06e6164c21c86931ef219f43088a610f2a21642b44c1b8a423a6a5efcf891f1e3dfc2fe867b1a3d) (ReplayFast.packedGroup 6 0x1fbab10c40316bd3c8638b870f1e41587e47f8311135d2fde1848bf6ac3b255c4aa851cac3704cc995561983e20d9ab0bc50d0a2617c2b0ac3130901584e32892bcac2305f4138560f8b9613143734e318632326431b8e30ac1b108c230560b8b961b9ab04c1a90dcd581e2098456ac0b109c1e2848cac07011409256018b3a173aaffc21b043e0bfaafec5a70f4d57ee38b870f2bf3131437546858d0a138aa63d4c502ca531aafbc5530b1d57a61c895e89d3f17ac74f55f58fd61f3c17255f3abe21472432c31303ee044443255f186f20dd422e55ef843e0de4316851cabdb163434c496192be258428e53d3861e4f4aaf5c62d08811bd696b84628d17108c9c146878d161bd434355e988461172276c20909d9212e0f98a90909312cc249468590962124442886b0d0a1bec9c855e7811609c2a24c6a302ce1b24a24818ea8b304aca2c55e5910a21acaefc6372bbd578eaf18319062a2c52af1cb19062e2faa25bc4b728615786197826eabbb196ca8955cd827e0c12551c40908062a8a763cec72b9a57748ce4005800a01baaefc6c70df61a12ad9c86b2b65577616c82e122a1576e387871d0d2557660e68490aa9f553c68c4ebd84063af2aebc49f09d1575625c84e4aba7075c18255cf82523d5222cc65908b1573676390c8a8cb0154a3295a2ab8f11b467147838f06054aae2c313061a2f9aadfc13f060556e61a286ecab531544ad455ad839e118aad0c1cf25f530866108c24aaaf040caab559f83e2221aabfc8350fd14c8e01d93232aed4d7e0b3930729914c3e98783c08f1b133c3c6935e98ff31fc55e8405192955d626383e295872b0c1858ab0aa9b06ac1a84ac9959255341888317155d2b26564848106122a22ab3d5670902315c1888b3caacf559c18b830b1695559e66083091715558e5ac831719ed51660fb9458aac306ac1ed555f89661b9aaaed35b00e9535e2a595350de31bc42b54cf38e6e07dca6b4ced99da1014679475386ce391c344416f82de1d4aaabc3310595553e2368d1eaa8b12b4210843aaa871cac31b8684aa6711b461554bd8cb604a49ae40bf802602fa5ffd4bd17fe0c1c6034b1f9646119c58f4c2188da11ac6104c25964e30b42348c24a8670114a19543588d650d225fc4c1097e0d42a90cc1306323002a6bd4d726c51dae7c2876b2aed5356019900aa97b0c2c18a8bf6a95b06ac222547382a607040c6547181f60b22a35c0f9024951969cc806ea8a30154ac85433834a049401280b0a847090c18153f9848650ea9e9c65b0d1130662028c18a79b4d6c43f42bd8c6e0c5491a429d853a17c2003c54b0ad6216442f92dd0ffa001c1c141178c2603b415e40a1ab5e0e0a007c117001e02829e4c8810d092afe2928abe9d7f14b475f48a38a56228a6b6c5231ad9357e2908d5ea6830b5c9a053c58a42550a981c03f26054e3e16d9566a6bf07cca3953438d725352097c1cf025d3b4e2a98ed29d13126c74448958076225267dc03f19f5375629d8dd4a67b14949e6469b86ba1a6a99dc2112b414cde01e83829afb14846be532586b6553a982c4c728c94be626293f89f0b09ec7c24ecd82763b32968c0352ab537fe0218dfea55b12e42734af5896a2bd2955c1f128654a9e25994229fc308249a64fdd896a51aa1bfc36d06fd21ee10a887a909f08444274a61821629827e5c4d925a13eee10f821d1f6b0d241a88f8f82ea0d0a7c4c52510fd3e1603c859504c53df629783829343080c4d04f7b879203341fd4f738ce252f27b6c5530aaa1c9a7a1c4b11e853d5632d82f49e8710847984f339a222b742028cfc9e6305dc2484f2fa55a4aac23c92a69e3b0b6c16f90129ddb0f441ed43a380c20e8a76bc1d7039e06ba769c59d0a6a1472767c05d03d13b361248302818b080c06281e89d8f3b1c91082e121d93b1e16b82d522413b0ea4a82ca9d7b137406481e8921707dc0a949099212242c28e4eb983e207ec0fb8a709c7f119c71f481f907e207a521ca4308d22962754c2af05c93a7e2f3851c9d3712a4a384e998e2e1eb2749c1f30e7a52b2748c08704e53a3e38787170dcd3a3639f86909d13059c73e4e8183e6063a73ec1f3032139de187830d170d38fe39a810489f319f416e84f89c5f184c15d4e0389ae13646888bc9093e345a449c81d083901b60218382800705141c285631c0601b43e18b3f000610dc1d5871f0ac61c4434c85251c5e39947e08043112538be391871109ae13742b1860d1c5e1a041f84e2f8e461c442b1860d09b63c3c78f84490bfa342a6b0c4031811334607780ed1ddd1c0624287010eb9240626d84d909071884218406d80da0e1c6cf814b1e290e1e0a7814d1b0901b608581d503c605640a283850ac60ec4701852500820e0c3ff87690efa1fd438884d709b61c7c26c84dd16c22d8c5af8b6512020e1c7178e3f00da03bc7d3869919a101b61c3836f022602ec3a681f302ce0ee4241806d1b3d120e266844f0892358498084829c7f042c0ea81e302b2135c5b284dd16be01041c187ff0ed210cc6d1806d880a01b2717c10b09b6136424b849b087a044c31080eb0861380e0a2838503c6135c26d81d509b2158c7b08e03021636341d88159029a2d845b18b65089233447ad864b08662dac24c8f669c371264a164e039ec205141c28563167e10dc7ad84490872))))) (q (q (q (ReplayFast.packedGroup 6 0x58160fd87372cde0d9a9f3c1ef0132064278ac6b12c093c4635783429df7161c30647818236048c9de468981824f9a30bcf151e2207a223dc73d03fe0d9c3f588850cb21a2409587810632196439e81ff099e0d5420185f909d20d9c3f587e70efe208c3cb890b08b2115c30b847b01de015477d478186321e02b81c7eb1046116420295a325d6219a331c5350b1d198633186610a395c062d18e90adff19642358688adfb199434856fb8cca5be61c893112def077c1ff56f58b0e56c23c0cd0d0f024aca22cc12b08d61162b6dc2ab01a617bcb6d83fcade71e04b3156f18aee16049a556ef8e7e1b9ab76c39129d55bae18c92b280eb1b940d7407380ea000403956e98e8e1392b73c5a107a15b962ae8726adc73db42c756e18e8e13aab6fc21b05415b766398ab3080e31aab6dd3930541120e2228483087944560fd8b5aa1b7445413c90daadab0ddc28a85070b9e0f6a4abd6d507f125564aa8957005d5b66280850b0b9d5b5e3398726adab0e9c02e87acada707bc04c935eada31cc46ef8c98ad9f167c2e756cd89921bbab65c7170e161832a78c4c50ddd15f63258e8c8ae715f42b9934a8377097439d85d92d960a3c0dd81c329e15b2e3de87bb0fba1f9c19681b928155b262ba857f26955b1e0018056ad8b0824a5c554b8422014c112d54b04495b0e1ba96c2ad6700cc1c1429d8b4e0a72b06c5332d65516e2d8945a952307d454855cf8cd25832adfc3112b9d12ee10484baa9b700dc7be48958a5a225225bc6ad096d52de33895be95eb1ad457a4c25868a536a20bc4d1296d0dbe1b78416879b52cc1e64429a96610a2610cd191a26126c5e64b1f984a308458f56c38ab21472b60c27d2261466e39a84e2a17316ec521d32906f5243e4878a431229243e85c890f08d628f285cc46d08ce2422854d6bf2151407e8cd901f21715afe801906504f241f2801c27d20055af62018a18ad77154c2f856b987223dca952d39307b947be0aa878106c5479e0eb8490a16f20fc3fc506da0da42da8eac20b2549156e32d8682853b156c14e5139a2c609e48e94d61982235846075099a3ce09e48be507fa2ca426413b91d4a00709ec8994fe7a0063f9a836d07f227209ec836500384f609f480150b7a3de42dc13b9192ac4358845b347b18102556204fc09f0f615ade851916d04ee4772b5ac52f23395ace295852523355ac6293852d0a664a82b57c03726b13cb68d78279234120864108f2cad5b184c31f54f38c2218fa8f9c809077d2d465b28b1b16a62d4459694f316c53f9e7f382791fc92d1e1878b46a03f09dc8f94ff19fe2407c808475780a61d5a83fc27920fd5aae029852d0ead5aa6863814b22bd1d5e01a875704554d261fa9348a22344440a5923aad4f4b4c0af555d90fe00dcaae56a584fa506ab51c03f1ff55a86296822aa8b714ac0b0476da07a4a448b9926b006e3e24a2d876cad3f406413c9006ac87472413c9158961b2c34b21569d82ca3f7a651c31119455a6e92e827d22c55a663ef87bf2925593e0fb83192cc5590eb279642acc3429c13e9170a15342a48f1827722e5587e12e94929cef07fc0fb8b64969339dcb30831916915486a908b1aabe7587caf9569782ce126c740569580aa58fab49c5272645598e39d8366ac3f598c18c961ead2332c42018caaad1f086c10c8258ad1b337c670840319b1268605684cb13415a2e2368cdead1321cc2ff568787b203a2b42c14d21e55a0e1e283fa90f31cec2ff88792815584605280ab25a94c8e13b9322a73b4eccb08939cad0309dc8c7567f839e077c074567d981e11b458d567b86ea0ec2b3cc37507592c36b2781f703e22c32083c107088159de3518167093a1212b30ce77197d57ceb308916990314ec700497392e63202345c68b2be51a1e31b8687193159d631b95b4ace7101466c46879c8e1a1aaa1ce472a8559c615788530fba531202cc05904814ba6395846d25d15896b129480832704440c9566f9c8e0412548c1f703da2a42b33d0f323ee0b548ab54d9acce2d4a56bd4d92cde2b5c18b8a7aacdf0c4c18a8a88a9b31204558831914e92b0ea6c8ac315ad5366a6c8315061e2abaa6cd4d9090156b6ad692fa8ea7196c1878752acdb12e41ed547383da0444a394793895a1e4aaf4c71d2bd23a7a579c14315e559ae07e843aacd34b9441d843c80cb0e540325667862e3172b32c1cf0605511638b870f2889027e3b7809eacc7587c18788f6acc327f418689c0ac4358845b24d4b88da11ac6a5565f8ab20ea2b2ed2dd1d4d596e31182c8acb303241fd47538e6e1d4ab2bc0350eae0892b2ac42508c1594e6708d1f06322d9ab27c1ff2c9d5946076874cac9f07cc0fc8b06ac9b31dc638849918dd592e7b98cd4aac7558c6325649a46a43cc16c91f6ac8f0444b1956458f9a1fa282ccb650632346a66accd520b11bd6af886f4ac872d5c0f68bc0ac830c6418a8b32ac7f1494ac856278c46589ab1eca212c7728542338a08ac330c5465954a98e6e1cec68f4193ac3252a40c9563988ce336ab1bc64f1d1d58d62959590ac6707c4b0c94a9031952ae0f894ab2c314dde3119376ac63169c138562f811e07a2b16c43d088a1884328562b86f210eab14c43b01fa0492b13d5ef08815896654950cac47049c18246858c6e1cd434248a58936059c4524825904a) (ReplayFast.packedGroup 6 0x207e1e3851c90370fe41fd871d08cb077c232481987f20fec38b8c8a902f12342478717275520260c094548d6b1ac435a851c8f1317943d644a18e82582a245c0c907fd11c6afb858f0aae0ffa20cc5550cd2147203bc0770836106433d85fd0a46122c417885d0ae1106620d80771ebe148c4374077883601dc2918f7110da3efa113c047016101de20d852309aa1344267847107b20f5c2228045044e3d7c7c98fb306f63ebc3fa87fb01ae4bbc42083bd094601dc70442278a461354267886d09163d4c7b28829105a4bbc40b883f083210341138eb701ae2022238c41b0a46128423887891031128620d852309423d7c6ee8faf01be3672250c3d30b42106c291811709aa1344267886d09163d944168817107e102c25085f30d76173a40cc52309a2133c1ee84ad097211c44368db31a220e2c7a644719ebe37742388f929013060c97e47cb89aa134c2678d2b2dd2349a3c4c8050915147e2d0851c88e300f42388809070513e630187268833135426880810b360f0a1c5c4d509a2134c2678d43072234ba116c7450c19089e26884cf0945045e11684190836045c11383d31ea5089e29e8e530a3e089c23883d91ba5089e40787a307b2374c01d95931e0d045e11684190836140c28f84d5099e3dc41c584f90f32204c206840b01ae17f47b585391ca60f547a98e33101e1f2c79481ab044e09e475b8e91273e0c7c1978e131dc6439c08b42279e0e0b7411344f9a5de38cc1ea8f52871710646e984191ee2106c28284d5099e0e2c206881b0ee21e8c27c85391ca609f401d9335267655dc16b8e131d6e3ca477180fb2a2d13e620c841b099e13541c5840d103220bc7b58f5f0917134c267957287171064245422d8832106c7b2822d1ed60e2c6e985351ee21354267848b09f21032245c0df1b150e2e20c822d1ed614d41ed84191b16106420d8f65045a3dac29a8f71103e3d6436285391ca600d4794838b04f23adc9c9832f1dc60b5cb5087a110863e321c5c0891ee2140c26a84cf07160f4460e8c1709161d0c373438b89a2134c1e2838b181a0e4460f446f8b2a506a1ddc39107590e2e281851f09aa134c7a694eb00aa1e9c1c58eb71006165413c8e86845b106420d8f650a3e135426884d3099e1e247b8853d1ca63d7c33d846f105220c4416882f25de1e8c40b883f10ba103425183bb1ba6026411682dd1e0d0eee26a84d107ae3d4c77c83ba8f13135426785fd081613e640c88411f19106620d851f083213e4436878890df3e8c26a84cf0bfa102a27cc51f10da14f473184f91e2521b626984cf0cf60dec577846e8f131354267837b0fee205420585fd1f7d11c626a84d11d45106620d84710a6a14e443787f50ffe1e2497787a3083236b46ba8e3300863ddc6ca8d9707aa10d46b4933b1add106624b87f7102a1fd497792dd09aa133c4368e33081a037c20c8dbf07aa396a20cc0d70fea4bbc719851f006e1064a8794a504f20b8443b8dd9086a36e243bc87707aa386243bc8770112021c7604877834e324a436c5030e0e135426881c90df239b46f88fdb01be37b47d085ff077a0eec4368009010213dc3dd8ed1051e20e411f8e9c90df147c43f8dad1aea010c9b547898ff621043c48dad1f1a36823c4c51f0ff6210438384d1038a06fc37c84cf10de21dc7368fcd1be23f6c25180df031a1e242ff48778ff621043fa92ef1c663e347d78e231f2e035c06f8de11e7202246e2486f8ff621044378f8d109e399a437ce6d109f0b84a5244718a3e1c1c26a84d1038a06fc37c84cf1b4e11c47e4887f1f5e1fd43ff87fb0fee037c97787a3108220546f38f8d0946102c7368fd50bfe21dc437878b0f6a0f5c0c68f9d109e0ef4040828088e3147c01b84191f56134c26784351c520e0c3fd882f08e23ee2736cfc51faa14f4736441987064f9420c4fa19f9a37b41ea8fa09f8b14d429c8e749f5f1354267840d1f475c141bd44198c2213442698418903f134426986111f1a207c20c4f8d89a2133c7c64f7789a2134c3088f7726d53e3636284a09eef4f9420c4f47903a20a2402c82f1009106e20d8f769e47020c04487ac9c6713542688593077511c60a684709b67135426995388837106c71984d3099e3f143f987fb105e11c40a68db29d4701ec1de441b88363dda73cc7492659106e26a84d31e4639e42998db308363e3402a838b10021fd443f4df189aa133cb85441b9e4639e46d98f471d46018c1ba821b09aa134426795270fea1fdc977881d102a103406f8df1008a106c017807701120ef47d1441b89a2134c07580fd08363ebab85d5272e0a10327edc4d5099e5c2a791cdb304ae3f6c7918f89299a09447514f4780a65c9c06b80df1be214cc01b83830ffe1da4038814328663d1ab93c53304e95c962a58ea7062215b2b91c61b05755c863408570ab1b00c403754cd8a96014c3fa958d25ba53329b6c539292205723dbc5e526da1edab8fc409080e31f2b8ec6430c923a7ab8dc35f0cce1c9ab8bc0632e2d541ea8384e6ae33082427357118e1e0ffa95cd2b9049d439eb8882e105ae439ab8bc56107495c5631b8c12ae2719b423154cb866e532ab88d0c505b24512b87d495058d18a631486250e4d5c3633487270c521192b85d5272e0a102a654cca906595c2665486c8ae0f1044b82c8170ff159be30f861d0e4d)) (q (ReplayFast.packedGroup 6 0x134c69384d11a5e10849848cb70ac61ad431886ff0df209342168d3927f6220444187d110d656fc2668181199e0abc63e44cd945a28ac35a8491092e12bc3648d3a885b1084266866529a235740eb92ff0b4a12521c4c3b5102d05ee0bf817a865713542678465075a33fa126c30d19d5072623284d509a2133c69784b10392119426a84d1099e34bc2698d2707ca09342168cce849b134c26784d508ca349c515807709a234bc30f881f145a2bd428e866d0b6205dc37f84cd038a06fc37c824d065606cc0e98ceb071234ec36b86ad0b961c9c69b8c17271a06ec623438980ee18c437f81bf0df2307c363432b82ee067c98283cc849b16c431881af036a3b5c10086e116e233ac69d86c7112222743ed87f106560d9c156830d060232da0e4c07708ca135426884cf03061bfc0e281bf039202540568c1715d209342d883db071214b413c888b199e4e4c1968ec91d6e1f843b980e310fe42dc251488b89a6133c26a8d2709a234bc216c6b91e850e26267818309a2547c7338e531c9a06946fb8041094642dc9b5424d899e13542328a2b00ee1344697861f103e28b457a851d0712547c26a84cf182e02bc05384d11a5e2bd40bb8a2d1456134c6938e7507ae50c42479413085a333c139802f1c7a093412e8c46871301dc23284d509a2133c697861f02ee207c5168a2b09a6349c57a851d07120f5c421c421091d0e262328f710a86134c26784d51a4e33fca9383970fea3e1c4008388903f01dc40f881690634c1c364481788ca13542678cfe88cb119440b84ad288120a618c87058e0a57446fa4465902e13444148465108620c45bc886d89725c62418c70d1062106c5b1831919b9210e40b8bd509a2133c269841b1a85119640b84d109a6133c2328d4308363442232c4d109a621b4683886d00ee119440fc5370769119626984d1147228ec40b84650e1e4ab425c8843103e541a436c81700ee13440e286f908363374445886c8e0b01dc3188705037e1be42fe8bd2911714ec25c8c6f18ea5c641f28bc916c60254b23486d902e106c2688a0b0e1a57c4232870f0972541c27383c703a2109c28e4831826a0824b8c815b086a4e0a414c8171052134426984cf1a861d1c6a348299052205c38784d1099e3534b7d8d109053205c26887470836345240dc4b918b5119640b84650e861d1c40d80770c461c3431886ff09a206fc37c84d3105235246788d4710625c6424b886d061e514c65d486d8d9251e46fa483189a613446a38cf11a9201dc3188705037e1be45bc8831076a158c341888b0fe2221a418c4d309a2341a414c81708ca01dc310870d1061119640d80770c42205c387870d09a2134c2678d431a8a119240dc0770c42205c387870b078a0fe443687ac88cb11941ff4817903612b440b481b902e28f4aea807709a2133c2198d451051205e51e95d509a2133c40b8d45147a01dc40d86211051206eaea8a3d102e13442678d2b103629245258e9f07fe077c1e38cfc9a5701dc26884cf0a6e383240dd5d5099e134440b8a49149628f403b8d2b1ad2206c1fc86211d3d35a6aea881709a2133c51e8d4587223442695c0770a760f6a40bca3d078a108440b4d09878a4f8251ecd2b2baa133c2698a3d147e13446a180771a123c541e283db0a763a7c9d583ce9a13134426784d31a860f1426884cf09a6350c40c83931a110f3e35a851d079e124a695d5d509a6133c26884ad1a852de626884d319e20c645bc4d25878a0f6a30fc61f0c423cc260fc89d0fe22d6a0c9c31303252f4e1b3851f9c8e1a0a213c5eb07360ffa1c5c3770a76147a08bd66f0c4218740f0846080ef0e2c08b842700ee045c1c5870d094e53440e784e688371c3c38696f880ef045c1c584d509a601dc20d87471d3634aa383c4a709cd106e08b8427071501de08b838b00ee106c38384d5038a06fc37c84d3183e339c25394632e32139463a8d2d16da1d245e983191a520d9c3f788790f161b140c7810b0889307e08b8e9b0715109e25384e4822f0e2c6928c1f075a0de46a28c1f0716045c26984cf07220e4c51e86b5084e3a7c28e83cf0f5a0764256849282f705ec0174d458716133c26a84d32a8a349a692c4ad0875322e1e584b30b8a0f6a60fc4d5099e33fc1c58c1f0842322a67ed7130a39322e26984cf1a11307e1c583c5071612b440b4c1d83ae077c74c849490db07641fb84949053117c22e81df0e3a0ffa1c5c4cf09a221b452484d51a5e134c6a18a4b1052045c60e838b2bd25bdc22f4c1d90da2f5626884cf1a2121de387869490df1d1caea486d905212e421d483188c2073c956482989a2134c414883110da518c6a4486d9052134c268883119e201dc20d8707037e57543a48d4510da1b1443c486d89a620c4268841b105257543a38d4709723ecc33f8f16906320c441483ad07221354268886d28c634d2436c4d51062106c03b8829075a0e4426892ad04122dbca138bd519d21c1c0e281bf097257543a38749088a34cc698810b063237d443c87ef0d8a513a421c4d509a2134c0e781d1274a349441fc3930bd60ffa418c829022e20b425c84e509ce1c3438781cf06f2135426884d31a0e33f4505842308c61eb41cd881e905b0744956482989a2133c68884cf09a2292426a8d2f09a6350c1bc8117071657a41ff81df2e264c4438e866907f2) (q (ReplayFast.packedGroup 6 0x11bc96242379bb600f41098ec50a5608dc0c18e8b1e6908de13d835d1cfe1dc479a88690e0a1aec1a442139e6a0d841ae956902d23f0c2d88e83042608dc37183e2842705a47e1836106ba55a4741821303a6076c0d786e3069108de1ae834c84273e440b48fc31b6e3ec421b8fa508f220820b4c52b06da0d741af8361046e3b14ab48f910b263a0c6ed803d06fe01ec3fa87ff0ff64bbc3be885507823e0c0b48e1f04260b647788f35058e144caf04213903a164c06c82131ac60d4c11c8ef12a2a3e9430880ef083a53cc23e836f0f2a18f408a865908b21b042a6956484731f14109861301da1e543a682391c5d05a606c82131ac60d4c6bc8ef10c261e542a7854d1b36014c00880f502d22cac31e863f0e561af4362947710a12cae0f081e503a6076c1698616846f2cac73082371de2184c2958b6f070600dc6cd4b6f8b2a14ac1b680d904261fd43ca854b04ae3eda11bc5950a560db406c82131af254540358e1f1f4a00f403c837f01de18443fa874d25ce1e5411b8f8496570d741af82792a760b8416b8e1f297e3bc257ac2af23ed2ba626d9496947b080c0d849ab8a764b6a4a6c73102ce12747ef494980a658fa045c26d011658ba445c6670d311f260fb94ba8f5703d4b9147a98af2160c28e4759807a0e0c38dcbb701390e3e1ee96e707c90dc62998527247d0b3629296b4857349cc1f4927e856f142c281858e856b0874b6f42b3862a18dc17242b18b1256c2120c667060108961208e5105620adc15c959500760acc70882251dc255e417082cc844b03641af82d506e208945f342b38482394415c803b2b2a0adc15880d906ba0d7ca5f8ee106e2089415a8be6844b084c15982af046a2524112437186be0d845f082af17c50ae6120835d1ba2359c6fd8f26856f0ac41208e510e361c4c0e981db06be0d8415b8f271ba2359c0d28e8305723ad413c825d1ede2e9c4458e2d1ec6124c2758c37093630e2166c35f06ba0b347ab83730482394406c806b00765654077954b1b110ac612082b11ace0adc7088e5106ba2fa416a8ed485630ac41208e5106ba0d7c15c94bf17d20ad477042b981b20adc0358f5d1dc10ac61ae835f17ea0adc03582b0856f0904728809504fa0e3c71b8f6e856b0b3c78242b19dc23c141208e5106ba0d7c1678c4e8483036451e8ee104ae3da46c48f050a96014c17582410f521f2415882b5056e0ae407686131c22370c7ba42b5856a3c1451e8ee105a6547c7ba42b1856a036412b8f690a9628f47708f0505d6362402982410f521f24158951f1eea0b4c71742b581b2095c7b4854b147a3b8478282eb1b12014c12087ab15d2084c1af8dd12b4a56544d582b10eb20dc44a68f5104ba55ac75a42b181b2095c7b48a3d1dc23c1415882b501da38446e18f750cfa148c15d49ab9ba25654ad280d904ae3da42a58a3d1dc23c141758d8900a609043d5821306ba1c4c1af872113561d640768e111b863dd4349867d193d28f651e8f0495d3036438d835d0e263c1451e8ee105d63c9c57495b71b860d24b04834695d3362478281e103a60d7c1b08e1102ae052c5954a3d81b20d741af82cd00d63b646bc8f572b2a3dd4708837301de00e416f8d890426014c0a593f68f3b14b43ce88949473152c2b5488b87ae3742444c1f703f62a12440c46d0fd62214411877f0632102439a845902565bfc71f8d0d0a460154b8147058b2a16fa15dc54b05d615b442c92dd0f8a090400582ba8c3f368c44080571ece3e243fb92e30ffe1da43fa92dd1002149430f8e690f8600cc3828d9300e20514b928f18910704546d780709103187c12b8e688c3f187c7b34829880e305a40fcd650875205e06f93228f972fcc43f461f8c3e3e6a382c4db09ba014c02a8c8e8dff21fc3ff8771267d187e10886ff1ece0db402185331b461f2c7cc88171bc61c141ab807b0c3e21fc40f93f0902f205c3e583da903f014cb6382551d2d205e40b94ef050a368c7b3853300860a4c74b8053294a21fc3fa87ff25ba1da411d807106123c6240bc7cb1f32368c7b3853300860db410884db09ba3b2c13b80810b363cec6f1870710fe0fa43fa87ff1f021da49df8e9700a65294ac880710e9a035c0a1810d286638923e5cb051d9609e413b8fcf07ae378a382c6ff04fa09dc7e78ecb1e76168c37086208dff3f4437f87048e0f47cca934705a94a3d9a37fc2dd1e311be616b94a48c4314d430385ce8c3f03bc0768ef5169e3ea2266c731062a221c3f595e50fd1119653b8a79055e29d2216c043008242fa1cbc5b10c190e2624f81f327b50cae36386fd0bfd093632686450a3907161b085ed0e4d06fe2ab83a082ff18849c1407782fe071425c84d508ca13440bf8ce900ee18c437f81bf0df25c642728b6f0e8e1d243a18d331a6220a469a41c582fe1c1c0e28209084205fc126846500ee18c437f84d5037e1be42698ce71a5a2db425384e50f961d2418c87051a5109363a181c9895613920e2c707039a129c248870b09c905fe232807709aa134c2678d27103e07245eb832b102e0e641cb83890ac6135426884cf1a5e28b451586b509a6349c31881c5037e1be42109309196e05fc5b8824d0c8a573c63e8d3903ae04449fd93391112125ca27417f884228b4515817f092210e40ae417f82fe534c9c0424d899e13545158a2d0a3a) (ReplayFast.packedGroup 6 0x27c6b3c899293db02647ef49eb84fa45b24e6c0430a6627324f3c27d212927366e58874935f06a409249718cce0bfa1f8d65907e124ae3fa9336901f05d419d43c38a664cda008c011101e0f0a3c7d1ff05ae495a1c4c0350a5a363a15cd4cd1f11088e1bb83de804759e401680230052006c1ba899312a60ae494b904122f600d44aa822324761144189831527360e2494f44bf88821b8c21e438984aa24ac91d42b9acf2254c1ba82b9230626bc4b8899307121144189892b062a09543c791908713254c8af42b18cce0ac215cd67907120aa4468837506ee34e45038405057228543a484bf09c90e26b3c8a1d071233c41518a07080e23421c4d679143a254c4b889af0712264c29989790bb22724468961b08a224140fb831306c61f9c3dd959100a6013c14849c981ae0aaa1c4c9930a3200b41ba89b305920e2490a89c92b060c248ff49c98ed21ffca93438993260b3c16a90fb13260b5c16792571366264c15789cd1a9a0b5416b82cf0a3214cc283837506ee0de421c83831e5e1ffc3b489c9144a19443518d3314120e2408f8d2f120a285424c93b8871300b400d892d024a0e246868a149393146401682c90036309409281432b0526be806902d06ee411c1bc90492cf2264c28c802d05b60b741678ffd209e4094165831f1a9a11e421c904a92e300dc021900c92a7141c00d92da92570c4c1838315120a26cc11c8a2091ff0b74a5248c9a79a01c2429c7150e161a522a8c4792a6d01662a880588f1f14949cd445190a627d43c7845114020ddc45289eb1af235a2452c37506ee5962429c45114024fb43c7c1bd0556114450085cb1add114e225848488a31e3c4fc845313ea114449583771a7227ac20288c9015a131c1ee48478b0e0eaa3c7c45313ea1e3c1ba8377080634b23c7c4091191114e228892b0d76130465d4451908e06f44b8835b08a227f4698872b114a114c4fa878f11fe214c3ee948312a523fe26884d513e23a6c4f5478f8f1e07ac22992ad13e91e3e423837906ee272440489f102ce11444fe872b1a6206f44b8835b114a1344384845313ea36243c789af13da04ac43688fe935f049c6ae484786ee0de43528cfc88a7229422889fd0e5634c40de897106b60ddc1bc84cf03e6127c22984e3108e2134428951319f922960de897106ea0ddc2e885df07f227aa229c46708da27b469488fe88a336240de897106b6358c4fa84cf0e5e07cc24f8d3313da35d44f881670d46114c20b89e7114a27ac2ef8851089611449808484914b0dd41bb9659075623242c3840913f1114e0b38d3313da07cc26781bd12e20d6c27188a5108e04b441989af090a199c2298797056217644fc4d89837a25c41ba8377016e030469688c89aeb358c4fa837506ee0de440484ad091a52cc38b81d9080227ac24f81830d760dd41bb834b24ea0fa49404d6383061d1c25c93d91a8534e61ba837719cd34b6b2c89ea837b35d46b18a01037a34b44fc8cf113d6141c28a837506ee254c1a685cf0b6e49e41f49284837b35d46b18a011a5a27e43968cf113d6175c26a892b0a0e14541bb8379101227c40b386a3093a254c2e785b72992226c448878b07be025473e935f13ea06f40f6879711fe34c4b6289fc9a5b0a9c6964d359a6a34e44a14d759ade35d44fa8cf113d635e62e5840313f135d69f68d2c9adf0ddc6b4c4c507b5358e69682a71a5a358c28a85070b9e0ddc05695749ac734b41bb80ad09960f726aec37506f2117a6a6c37706f227344048a0e9a9316dca864d479a8e296c39c8a649a8f1ccc39a8a569a8b146428383790ca210ea69ccd3914bd350e016801b06f2049421e4d398936294a69bd199229e0b4c8b04d359a6a127424f8a4a9a6b24e424c89349a671994af84d3186ea0de432d8659135e353c4f64d2d854a34b2697c5190a0e12f43284d2d919233c44f5840713f134ae2c6967a9a530dd41bc8d27826a117a686c2092dc1341e325962a99e317bc6784cfd93921a8c40489f099e30dd41bb80d3080133a60eb81cf0361339e2f283f8999f05dca594cbba49e5b5264fd18124860b6c88b4c8f98e211b4599440fae0a103a63ec09107a10f3625683cc98b7127c44395b30fd116762ce859f0e4d313e16e928a988f199ca7b4c19954e30646154be18a063e2a5a5cb4b17c20c341848c6498730b6ca524c3782722dba60bc6652ca92fd638e870f0d312fceb58960d22fe14848be4be98c86192428e4be3aa662c925f0cb3d060e2d625ead51f29592d2e62b8b4b0626329a5e9c1a52c052ede6e18696974f14942a580a096f310145b9478981921e225b7c66508c12cae9df83ac90d313141a84821849a5bf215dc61305a60aea382c6712b9913f627e8f888df31d0c27546c18a9636aa31fc1512b0518f6029953e88df158498d824e86df024c2d6827086a71434282858e82b3077c0e8812102b108e6333943a846f12749af42138bca0e741ff4169a6f6194203ac22502d23ef411b809504263cd41ae81d303b60d1c03a8348842705a47de95b7042508de10981691f7a3a846ed421382d23ef479a82130dc254c2109cfc31cc2084c37c8ef08427545476c835d06be52fc220416986ba0d7c0b48fc30426546c7784213846e05a47e182132a3e3982109c237012a08846b382131d8a09e4021852b06ba3cd40d2834b0d76)))) (q (q (ReplayFast.packedGroup 6 0x105c15983c1098a28942568a0f0d46131c49681670972111cb1e8469120a07cc39780bb055a4eec4d9812d0322125c1bb83df1a7216c450384050d96234444d82a7264a25e21e0c4b9078106460c883ee837b0d541ad81bd13050fbe1ba83ad1439064625c819107830dd41d68a1486b3175c2ec8a2d19e2260a0c8c2b301760ab40c884090e7211a4233849706ea0ddc45a88e32776131426384ad1186239c45c88db06b204b40f986a302ce100c46a83fb07f202cc2e8879083230acc2348467088e59e448284c5098e12b44968a0f26c211441a88191140d0ace1e08d331a520acc25c83ef11d611b4263893887df131c49f42b386ea57c438e837706f2117c0ef840103ae1c5424a82b30ca634a469984c509720fbc226844b1a8e113c52d8a3308062992227c1ed06ea0ddc200835908da0c445258a2d14ae297c26881670bae1a8ca5e879701821f9c25d8982889b28542368a2088970dd41bb84178756181c1ef43ef86ea0ddc4888907120a0eac1ef84030c0e244a1e1c7870fd2527a1e0c3c30972088eb3c963c81771c0405d89f90176088c26384c51285088e05d822309720fbc20b803d0fa201ec24b84c7127212b41be89350fea1ffc351845125de1dc40ff809d286e10147c143bd9a5624b205dc0bb0e0212e4b3c963a817712e4380849706ee0de405d83bd147e28ec0f98809095e274c52386a5298a1cbca6387db021622449d386310d910ef605d8223089a105c1ba83790fa201ec1f7803d06fa1fd43fd92ef103a21541e083bd09e213ec2cb859908960fa4938444b83e6134c24b84490896107c79580ef01e6063c882878508721e5c93d872f0c710fbe1ba837907dd11362568a4a87df498c2249260817702ec52d8d2b142902ee05d870107de289c1ba8377089a596446b444d881234e452043ef844602ec228849706ea0ddc1f780b307f60eb4503441786ea0de484f844921410fbe39e835503e6059c5ad84d106ea0de43f787e70396113c226927087d7550488a43c39a5628221b5c58d075502ee3808223092e131405d845103230dd40c88a45080629044238a0883231cf41aa81f302ce13441ba83790fa20fa4938844d08fa0faa05dc16706d60dd451f88b114be1a8c228835503e21f443eb878b0fca105c0c78191090a0fbc01c80ef22d6498405d87f507851f5e3f792aa8f2313440e5879110a220d422943eb8fa20dd41bc83e907d60fb493881cb089621423e8c37506ee0de4937844924f91c061ba837706f2353caf8845f1a6634a432987150e3a049c0eb81df092a1004af982b305ea1f5c3e887e70e02245c5278a33098e24fc0f68167264a26240de959f098a29ba380c37506f2353c6998d292be61c0423688f111d7131c47548f19a5211b41ba837908be077c1bb95f10e3a100448381d70e2a12544868653024e0acc17a87d10fce1f5c0f98167264a12ec47847018e0257c4329837506f2353c6998d2908be57cc09382b305ea1f443f387d703be0ddc38e840103ae1c5424a8911149628b4263893903da059c25d932513051c06af8870d06ea0de4ad0845e897737d40de42b386ea0de46948d331a9e23dc4e0846d097226f2111c379044634cc69489af05661b8c22042b38a32141c1bc86510881088e28c8507044619d415993a70dc61942159c22303520acc49884670e010ace4f882b304450d2e8b391d704ee426a159c01b035200b4092810b092e114418a873703e20d9c3f587ef0f9e1e2c1598a01188e119c25d834b14a5311e1bb8379276a28044e98809147512ee24b86dd097612bc49c8a4b140307c40b3818e93fb1a8c39886c886970ddc1bc880909620d2a132c5190a0e145428789091476291c35196d0844727c428c802d098e088c1648265148a311c1a8426584ca1ebe371835084cb146401682cb065e0c7c1bb83790f5e27f422492af216246348f58265253527f61ba8377255242bc94c918904ca47a23d7c37506ee1ebc4fe853105ba491484791cb246e01ec99b82770b3656243fa49fd86ea45dc89a9069263a461c4fac6e506a11ebe1bb837908921ebc16e9179231641ac89b852f266e1fd49778dea8f5f0ddc1bc924b22ba424c8e6923904cb01ec13b859b04ca1ebca93422393e20dd41bc8223140227f421c89f505ba33f24fac37506f2486c2249216844713144f884c7148a145428789f50a0e14644848d2d08721a5c28a8621044534b669696c5147d34b69d386e3148e18c49dd89b7126207cc11185b108a20c1c62d4a0186ea0de450089fd05b633f68fd844923f927f61ba8379229611248a349f593e214642838143135e4e9c31886e30ca227d42638469028626bc4fe8a0102221c02500c37506f243ac22490e893fb050c4d793a70a321b8c3188497005a0ddc1bc82cb10122804088893513fa250a500c37906ee146401682cb1012050c4d793a70a0e1b8c32882c90cce18c424b8a011272292c52f8a1503da5124b7a872d14ad28060a189af274e146428386e30ca200b416486670c621d1c34c8a010b1a2892500c45119320c4cafa49af805a006c4d749f593e2125c28c802d06ee0de44fa82c90596311c4048a47147627f635196d108a127d64f889f513f3131c49849f5828600b400d818302220494872831308a120ce37286208e0312e449c444f9066134c224844f0e01) (ReplayFast.packedGroup 6 0x86410e8945015a42a22dac21d043217a489991730b2a087c8a1821b225239344a290a9012a25bc1aa88ab004e145c00c892101624024029809f13164e749f6896d13020c8c39e86b9293e26143f385b50bee18543cb46b9843a251410c90a90032009c31cc2a90161027e4b78731129a25fc0c0896d2d3a027c24f89808bd308744a282192152009c00c86b901621ae44a288bd0c7226142f4827912de087c92789810e7a527c3f4886b080a25ec2f289750b161834385874125823f744c5896d12fe1264a8646b98c72197e15489848c73087c4a285e904f2483c10e8219215217cc15580ad0be60aac4b7873b128a09e404a892103e250343f4886b0642262c11b897f030225b4352809f08022602190c96f281a1fbc3c581f1043e145c9ce896d064225a416a818c8bd308744a28219215202544b7821f0a2e086c8d191c323c618e42f9873b0b6e0aac4c580d7273a02b480d896d12425aac0b285e88c7308748f1852d0436468c4c289750b16478400391d88bd3165c16a96328ba302b426188bd081226022ccc0952d39165e4b7821b06260c5418388ef130e08e44b54519893a27f228ac58d04b1143e2b182588a0f026483b908b05d6421a27fc72d0b6e1b1a278c72d1a91107625c843e8303060420e44e392da248406b84f113164aac3f787e70f161f6c9da803909c513c604a896d12424fb44c0949f0fde1f9c3c587db276a13fc28389850b9613c44a24507880625ec9b088ef022225a2278c96d1242059410c84f104ee13148cb44f1843a47c4278832c89ff059410c821d128a09ec13e832d227613c635384b312fd138e0f886a5290250dc13d876a813f07c45ad87e70fb61fbc3c5816501ae4fb44c586a5290212ec7ef9437276a09ec7c280790072027a25dc20b092e139a24ac5e90541121636786f30d9911f6299875688a715ac1bd845189ee35aa227cd1d17961274688444d80822bc41c1444b8e62377c1b2444783e607c40f78ad2883b087c10e86b90685105e0f881ef118d100624f86ca87df106c99643c19d720d8a1dec1f72de6242a1bcd15f24aa09e48e74377ad3e40c21bacfe71fe10dae3a282aa86b31d1caf642f58cce0c0a159c72f09c5099605b944b27cd088e01b88c8837b1a8434f84fe81eb1c5437540bb837232a2016c1f72cc500a69e8919a8047093c12c401b804600b400d8379005202ec694843d0216049401480bb1a66351405d8d291a660dd41bc8d4f0052146401682c9087630943188b2f06ea0de405d845f2be2049c3298d331a9e03d44e0848113be0abc0de82f481eb03d41ba83790176117c69481271a9e11b447b88f3044623ea07ac37506f202ec22f81cf005257c438684eb024e34a46998d4f005a006c4888a5b137a0c4421d843d0c62042c96680f514be04944ce8c2513b2088e1578f55037b1f4c3e68ea881eb00a405d8d330d76351205dc02906f202ec07a82230566343449c843b087a0f04318810b14be06f469a8a4b04ca1e2c44d89fd08a109965008450837b088c01480bb056634340de8a5706f20ddc2468589270d06f6111802901760acc68683c114be26740de80f5127209942698519005a0ddc1bc83590e5a0dac404848d13b20b2c34e93bb137a197cb38436b844600a405d82b31a1a0f0452f872d06b203d449c8379087618c40de826509a634d452581670d464e1444d88910fca114c3cb422389be088c07a83bd00520de41b583c1087610f4318810b07de28941b5802906f210ec318843d02160fbc1e083750802211c53444018812100c47388a5146d0fbe24d81f30e5e51221e0c0291a0d0dae1e0836b0e7a11421e0c0292c550dae32580bb00520de421e83c106d6127c6958a24878359e4507436b821618c41bb8379101252cc246883b02c61a749dd8e810f0a1e2c3ed889b0d92269c4f194c11389099607a80bb00520ddc1bc8931087610f4318810b132e099451f81f30566192c523849f0e5e512451d880913a620eca6393bb055e26da159c0bb044609961bc80290876146428382092dc2521432840f5817600a41bc811f087902ee01480bb01ea28fc13284c3197509960148d4281eb00a46a1802901ea11342618d4481eb11440148ccf06ee0de421d84bd0c62192c4888a4b133a297c2238c990d461fa4435947f0d8d02ee1ba80bb01ea0dac22540f580520de421d86310a32141c28a850f121211b45228d430c96333c5238997147612641328450817702ec5044029883a1004b3c8029078202ee23489048053107425c96792c7602ec28c802d028600a44ce8451056606ac20b89bd05920c1c07a42b3817612e422880291272025426284ad14be25345254029805212e420e96792c7a02ec228809503fe1cf415983670fde1e2c26384ad125a3a2450742b385620fba014d6790052287420488d106ea0ddc2019659140d00a625c899d14ae02ec04a8497098e1314256893914be292c396816700520acca5584508567586c1598450889b24442358a5a8897119c2348916888f1cf43988a5e883b0dd41bc845f039e57c438692fb075a34a4699844d120900a6014801b0161105e0d381a325e11006b3c8a0887df264c18389b281eb0dd41bc91f7244e48ac239844901ea186c7a3841c85670c1c4de40bb92a602ea153c47515de0df20c8c58d0d2d02ee1ba83770322)) (q (ReplayFast.packedGroup 6 0x50b2178c2f1043e087419e870b067605d40c0880f09c6125c9f782ef8802127c17744e3843e087419d81750bea02541788265101e1cc40b1833d0d3a06047ef86cb0552138a365c731286e1b2c0ff81f7113a24dc47487f12d8a0d94187893c8beb17d4178c7d704ca203c398821f043a0cec0e6833d0e161a740ba81810432009c00c80b110165afc3f4886b0d96125c27582f1080324cc24c893685e31b2c20082ef893a2922132c21f043a0cec0b181750ed6060440787d7000e0d6c013821b003227bc4d6892909a2127417888c70162105c04c826520ee0bbc84342f1843e087419d81751252203c0c089ef093a13443b589ad067a1a743eb8219043617d41788757101e1f5c10e878d23c616dc15489f68f1b001c40787d706b6087c14482a913ee1cb42db86cb241e202444842f1843e087419d8175012a24a4407818113de12743b589ad039a058c19e870b0d3a001c1ad821b07b213ac90591df236e27cc17882890e5e1e322fac7d70432142428b821d0bea42a2407c7d7000e27fc10f821d105a09744f0818106761dac0ba8a5102c6270c4a084d103e22694183880f0fde0d8a416c9ff043e086c10e91a32386471c17589c30f0a4ebc53583191231203e003835b043e086c10e830723ee469c8e382ef050e072a406d49f222a2372405c731222a4aac45b47d7928e25444b3880b123a4aac3f4886b043e086410d92bd0fae18c44b88519129625744068181129d202e405894f12a2087c10d89470fae20344b8894a901b0c1c57a480b843e0874407480985e21e5a3ebc51b043e086428496128fa7202c3d847d18ca6588a3e6c9e1093227523c8c2d9131d1e1e3a495d48f0b087c10d89708ed7087c10d821d067a0cec38a95d28eaf468c894827923751c06003821b043a09748d146cf84ba2592366c927013223122fbc64b0d2d145686582d122a50c8610c821b0a29001e0038321054617dc3668405054a237a366c09f054a28ba190c321000e0a9452a82a30bed1b2619182ef05e24d7205ad50d285a02d235ccf11068d1a6e39891148cbf1d04a7145f78642001c04f85f70b6b16d446e45f78642001c04f85d18812101c51545b58806234a2ccc9f70e7a299c4ed89630a12145c2e78219043a0d3449d90a9093e16622cbc21f043a3e3a271c4e31276299c4a68a4c89c71cec271894114a2059c7ef44e38b6e24744a6895c878707ecb314321abaa087410d80070e1e20b415042b583a24bea05ac8d90302231204fc0d30bde0ad2003c09f12420c8405a896f000e0f0c4c093a3092e126c4bf83dd07ca0f142e5897b080626121e1d4630641001e190800728c62602003c00711de0c842368469130e25f433294f6800f001c19080b529ce26044c282ab08064d844bd4007864225bc276898109c2527c3f787e5000e131419085cb0e8202d41f0861f27521b9c74783b70d361a74356896d288625fa003c3210b9602d400386e307c9027e19085d10786261405a82ab101a027a1e1c321099602d42e583e486430c844bf81810692001a190c32113160f0c24c942713010f0e4c586a312de1cc42cb8b5b0fd221ac0038945285a16c42db8985078625a47dd93910e2e261c77d89748787001c3858fba864324844c58007069a06044bf894512de1cc40b3849d13da22f42cb942d0b6e197a05ac597000e0c8405a84e303020d3205ac019004e0c84058896f27da26041e18019004e0c8405893ed1302248404a80b5000d0c862da83210ba3130c4c04321815a22f42da8321080a25ec2e88409130917463a085e50c1a162c4ba45b5815a22f400381ab0642165c27185b513021014692897a8b6b493c74d8985080e25ea2cbc96f03fe07c44c094271241138e4c5897f12de02544a284e30b6e26142cb894d1241165e4bf896f0e62001c0d281ab015a493c45e8981222a12643f4886b265e27f2271c96f0e62025411b8921015a50b424c8981249e0aaa190c095000e25bc2d8832113161cc42718921069a07c40c0823712fd138e4b783210a12145c2e785b1015a493c45e898103f6262c003896f06923eec0c0869d12fe12ee24c94368643172c4c283210ba22482190c96f0b96261400386db07b2025401380190306503405887ef27de1e2c4c080b59d1225fc0c08346813f100c4bd4007928a25bc0138019000e16c42da892103e202d404a80b107b20f5c25d84e3013e26044bf89691316527c35685970fd61fbc3f48849091a2114442878b0f6a058c2108987050606344be82e11c7d02d64b785b5124207c4003894506420aac45e85f30c0e02642e5898b25561fbc3b980b48643086425d89810bee262c4b485970642455c2cb8945043a185613b91c68643001c2e589850b6a248410f8219043a41f48328321210d138e10f8517097626042fb898b273a25bca4f87ef0f1616d4490849b09c63a2225dc96f0b6a24840f880070b62142428b84bb27da262c2e7942d2a1612a44bf45f792de527c3f4886b0e7a16d449080070b62087c10e809f093e1004271869d067916d600385090a2e16d42fa85b50986260415485b5130a100ca33897a8bd309dc80d40b58432086c8329077214e152c293856b29ae216407192dd016a08fa2dac2ab000e181c1da8974800f086410d85e922e644a42da82ab0be625d42c591710a42001c8b445b58b6a) (q (ReplayFast.packedGroup 6 0x49c17e41b98d921cf44a8409b81e2087c10e80112766001c10c8027003209744eb809b04f206e405888c52152083c20489da841f172c00841b98552087c10e80112766249c003821f043a00449d989db0bb207cc4e388790ac60ed44e5409b843e087400893b3000e0974493825f013602540dc949f138d06e610f821d00224ecc3f787e90f161ed4744828313aa16c435684b30dda1d04a2089db0806273a04dc21f0432450c10d9129043a00449d98927115a083c85490650d9a026404d85cb13b6271ca4f87ef08061e2c4e7942b20124a9c029958d13aa1d84b28969681e303c44af81b901e2087c10e800704320bc406b82a912a224744b185d9281a470c89987e70f760a3c05e91c720360b3cb2b42f1800e254448e88bb02ca02dca4f94050fcd09860038235850a0aaa0dcc0f1043e087400893b3129d03c610f821d00224ecc00382190372275c4e380f1293e44cc06b87e70f760aa44ed85d9051e02f480d803500de1da43ff952723b106e610e821902ea44cc10f91c301e206e48e382cf133506e610e82a90436468c06b80070372025495b901b00a608d452689ef0f6658d48ec4235843a004425981bb84c2477a0dcc21d0552004410c90a9037627dc11a89ef0372100c4f44235843a087c8e1816500221a9c24d832d23be1f8436f878b23ca1e44b4b41bb843a0aa410c96bf03e6059400880070436527ca7a87e70fb60cb437e8235037206ec5264235800e527c3f387bb29260aa410c821b145e06ee2878878837312cc61a4175843a0864899821f2386471c167892282d7172c854412d843a41f404c88c681e3006401380b1043a00440038285043202ee85485cb05550046003821f0432009c107821d00321f5c4078175017604b40dc80b12d7e0c9c17781bb05e211dc398880b04ba1c0435287e70fd2470c899907d0f761f6c435803b2926520c19686c7115224bc0e180f102d64d041e2828f046a476c2ee8010864f142428b87d7043a086400c8027025a06e405890a90b9e1824aea41b9903604b405d8175101e1f5c00382f104ba0aa40dc42f1924e127c4eb41bb9252127c4f941b9825a05d440787d70a12145c10e85cf23c616dc2cc8a54825b142428b81b90b9e0aa400387d7025a097410e85090a2e06e42e7924f017606ec178821d0432001c3eb812d04ba44cc28b81b90c42478429385090b9e493c2d8821f2386203c35287010176125c1078731101a1f9c3f487db0f6a21ac313832d05021b1c078816b012a00ec16b9341258e08ac11a93d70f3222bc3a642f18fae001c096825d043a142428b81b90b9e493c2d882192266087c8e1880f0d4a0994398880d0fce1fa43dd886b29261b1c16b899484cb27cc463840513d106e60038285043a1f5c10c90a9015a04b412e82ab249e02ec0dc81bb84c227ca0dcc0070fae04b412e821d050a086485480ad23c60aac927880f01761b0c2d98095043e470c3528701101a1fbc3f387730f761f6ca498627065a070c0dc80f102d606ec130c4e123b906ee10e82192266083c52488b311ba28ac07183c5006a014c00891da825b05d44e3880f0176125c28485170376173c92789d706d21f343f5817710465414462812d258e4f5c20289ce825b125c10f821b07ae1014247849309c2273c21087150e2e4f5c1fc89d103be0c9c182812d135106ee3eb800702ea02ec24b82850432087485480ad118a0aac92789d70f9a101469289ce817705d440787d7000e0a1410c821d017606ec4e382610b6216dcb5f89db249e02b44eb88c5274610144e789cb0b160fbc99689d106d6119c4ee4261800e1f5c178825f04c205d40dd89c70176203c10c85090a2e09948b7928f04ee173c852924f07ae02b44eb926725022314202870684cb130413242f182ea06ec4e380bb101e142428b821d23be478c2e7924f04cb12d44eb89d503fe50b20ddc0bb0fae001c10c85090a2e087412e87012266477c0dd91e30b9e17cc8ec86210a6647842a595af2a4d06ee10e8219000e1f5c12e9133043e470c0c1880f2d7e16e40d390d901da0b546f740bb82ea203c3eb80070432009c10e801904ca24a4493825d0d4a06ec49d80bb0c725afa05dc6a50e62543405d943684cb09940ba880f0fae001c19d89c704ba0594a4187e10fbe1f6c3c587bf11224f9c27888c713ee4fd4178433b84ca203c3eb800704324aac3f387e90f761f6c3da94830676100413c84ad22dd10063eb8007101e4aac3f387e90fb6520c43581f102ea087c10c802700321214318840101621b34961898c8803203ca1b86fd02ea087c10c85090a2e0aa42e789db22e6483c43c82d70ac61db219dc26502ea1f5c00385090a2e08748ef9493139e0cec8f182810b9e4fd4366433b82ea203c3eb8219004e087400c85b72d7e276c05883d50f1109963eb880f02ea099400389291266249c351825d0c4e05b40dd87e10fbe1f6c49d87e50f7e1f9c243949310160edc3c4892e84cb05d440787d7000e086410e826513de2754398825d2c4a5a7413e913284cb05d440787d7000e1a8c0b38265138e0974a4187e10fbe1f6c3c587e50f7e22449f3848709e2231c1db89f70f120bc6a4989e884cb059c40787d70432087439881f108023f7a0bac80f0fae087c10c821d03020cec3b5817504ca0bc44dc892503e212744a68401a006) (ReplayFast.packedGroup 6 0x1e1419482af0b310e5e927800703f602dc03b801106b6087c10c80270a2e0d2421481810d3a1c2c38b83d1098e0e5c20285df14ba2844398869b0b161fbc3f387e90c1a0f743b987bb0f2e21ac2d88095034a1a242a786c701c618c431b90e709fa3b1a1cbc1fb145628d45148499285a280c2c58396882f009c00c80b100220d441a380270a2e06041e885cb098a0f82182c2910182004410f821d133e2654202899b249e0d44179c347290a073478842658f0e0992148c2f3118e0a4447288d30182237c18281ff249e2372182c8bb118e1cc40b288c50302165c46c88bf0d3a1c2c38b80b5092e126479b88dc816b231c3988b5b0fd221ac05a93910b6223842c4860c85e7231c14888e511a6004400388b7082e22ec1a68181101623643f3849d129a1744a16429191a6030446f80270a2e1d04a3188dd0b9613141ed83d1030212ac462864b11c21cd413281ff11760596003825d15ce2d6a060c5b502ca234c060946311c9030600385d90e5a087c10e94272baa4ab445b870b039a03041a188c482cb001c2ec8077080e518c51a872d13d244543f39463146a05944378a3082cb087c10d821d2baa4ab4386870b039a073c1828343136a57744e740c182ca001c06084d5043e086c20b88c716b61fbc3f393250f76544c09382910ca60bcc18288c08d630974b4c94828ba31eec13d94928b6b17442da442f8d6210bc79848578a6a173a428c0611d9d21262c085770a39211e24e96d2908b0344017483582ce4f8cabf959e800300040058114883f03bc20f4571894e13ac0e794d08adf15c4277856e905b00cc77548218ab25b92215c2550541042621586230211083e2638177041e0f1405783dc901f0c54aa188868037006c5f4480d803620823d4c01b0f51093600d824c879f006c1e746b580361ad220cc01b083105ee00d817a8f03006c3c048098036528a3f0c01b2d911f7e00d96f08ae7006c2b94661803619823ebc01b28ad1f4600d971c8f9b006cb5347c1803658423dfc01b2bd11ece00d8e9e8f27006c7694791803654223c6c01b27d5115600d84548f13006ca6942c380360b0a3b6c01b26411dae00d938c825f006c0974701803651a237ec01b27611bde00d93688d9f006c9aa46cd80364d2a365c01b25a91b2600d92d28d87006c96b402f803600ba28ec01b0a391216a3c84848c73306c24045f580364bfc2d5824c8bbb146c28485170a22243a0dcc21f043606e44d645bb94065af450845999376230420289b48a1f126c749450783ee47ba278cf2d224d138e26383e489a3266c24c8998899f00f41be44c1800e279450894f514150bb628282ec896707ec1b3446f80c611ba08bc4db022d12ae356955e890f149cac944299f760042109c0d1042510063568848859b14cc16643ef8a4e33ea098c13126550dae0ff888886d312b478a433b810e532a193c01b050a001c9de407d89a201f2191c79308890bc639595de85db1434b134289893a5122107c4ad0851064e0fb819283931cc471841bb83da4ba2032c0d100c905ae1868cf281771cdc9e9409b8a5616ea008c1bb01360044261821d043e001c10780bb04ba470c10d91a302d6132c2e5949b238e0bfc17589ba8377001c10780bb04ba0874008809b099606ea05dc16b0176072445d8289080a2562144c16b00221d042e5932d050f142428b851b0a22162cb0e416b84c2026c056809b02d64b1c130820301d1083e003828503920aac0088741041e026c10e821f2766132c3768717046b197c2c589ca8393026c4d0801082eb0aa44b1416b8022132404d412d81921eb205dc09b249e257a04dc21f043a00449d9809b124e001c48e825d02e9026e096821d0022001c1428219004e006404d88bb016202ea04dc09b27da0042096c0d7043e087400893b30432009c00c8235016204b40b5894e825b0724096809b05da059c268800703de02dc10f821d00224ecc1ad82870eba072c14487e70f821f844a5911506c64c5437b82eb10ad0a1e10f821b05e2252c382895b02560a1a178c129050f539c47641c981ae009c00c81c901620a1c008821f043a4ecc10d89a90a0e253a143c12d05da08d404d801112ba172c14342ed81ae009c00c80b105e1072609681ef01ae026c10f821d00224ecc00380270436006438280b103920bb414484d31d62274412e895a85db00443a182ed05e225744ad84ab02564fa447642f183de001c05b8219043a0264b5f94e085db00443a1821f043a4ecc4ea89d1095604ac9f488f8839300443a1821f043a4ecc0b281c913a90a2600380b706b6087c10d875d03961f9c3e091150dee1cdc14789710d9e2772143c743290d08d600380d7046904b606b812c84bf27ec3c289ac825b087c10e80112766271c0038027003202c44a8825d025906e69d788fc81e3527c9a982908137026c4af891d03e6087c10e80112766253c0b280f104be087c10e80112766253c10c91430646001c10d9129050e0a240dc894b12a2133c003835b043e086c39e949f0fde1f9c0e587d10f2d06e600382870512133c1ad81b884bf026c4af891d03e6087c10e80112766253c0b280f104be086c7cd91b284bf133c10f821d00224ecc4a7800706b60a24143825f1296254439e949f0d921fbc0e582ed23ed097e0038287043e086c267800706b62544a4f87ef0396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c9df83030e463b6c40fd5c1259a10ea391cf091e161ef46c2855726ce01343918f0d092e0f6c01b837d0fea207426a82ad10ea3c3c21b8d651e4a144c34e82571c911c8e58283d71d5a3c7c12b945d1c91135624b84db09b21374241801f09aa3c2c26bc557075113567848e0b0fe61ffc3b4804103ba079c0f181d50c2e0e1cac18d8480b31c7c26d84d703ba079c0f181d500b2185c391815b19aa53dc705849709b2593412b8e4905aa135476d4723903e016478581dd03ce078c0ea861704aa3a1438f83030e221c8c34a8437259a3c3c76d888988921f74aaa95228e4701640ee81e703c60754454861680b3095402c888911421c7c39194f711511c8e26b84d90e46047c5b18b6509322daa454c1e309ae136c0ea815f19a9228638f81e30606135c26d814319aa53dc26b84db09b259341848caf08d232b2444c0591112053c0a88d7091131c7c26d84d700b207540f1815b19aa53dc24b84d91702095c4448df905a213547214889892e075426b871f09b6078c0ad8cd529ee13645c082db059e381426ad5c10879016612a881f1112125c0f184d703aa077426c8f7f1d2a22a40ad88a104ae399402c8fc10c0e165c58581af015a2f7426a40599c420b6c01f84db09b25a843cc87a125ba1dec02c82eb1de657047d380ef0b2e0452450c71f29ee22a40ea81e302b6095418188a09153095c12a871f03c60c0c732889d1f8e0b7429895811ec122960f381e303aa077430b889d1cc922860f381e309ae136c0ea81dd19aa2cbc30b489da59a22467b08ef30a660b3cac0459783ce078c0ea81dd0b2d222629b84970a0a123a443c4db09b2137400e801f106b2df41e8481f89b613740df480f85aa5602405c57b0a391f7622487628f7b125c26c84dd0aae4d9c00e838e8e47135c26c844f1c06126c24c8bd08d3b14bc1bd87fb10aa1a746c08d532a0256440a180d728663b7a34ec69d0d76188237cc497088a3a9473d8f791b6a14ccac8950101ae050ca198f488d3b14c416b96ac8d23125c1ed46278c22184c3138e5e8d0f125c21f4627969e390a2e8c53f0c4616d6164801725b516666c08f891dc9165e30b8d9f0296388229cc05705725b1a27cc52f1aad135639181e708560aaa194c1f7065113460ff84670cb2203a260d315193a1a2225dd4910a7229820a2c0530289123e40f844488531d9c41643218a46149c73d42ef898a192c9d44291862e1a1a143c60909f1098685d827723e9097e2e185c90a3908d62e285cd0cc1085e681846d16bd06e60dc8b7508ce2db20dcc469042d06060d092fc82cb0334068878882c703ec5e940c18cf60dec3fd87f710aa4b8c45040b5816a22fc0b280b5018226944c781630e761cdc4cf84810bca162432f4163928e004410f821d222a1fbc3f3878b0fb606e4491834701320604788899902c6073474489ed1336125c37c41b9928e001c0088345131a189ca36899882cb059405a88be82cb1aec05a80c1002209840b281b9046a0d340c082ee846b08d40c084d0846b1794a3a84970042144412f823484cb10841d3425f878a05dc2478421074e0fe20dcc2610d7602d40608011037206041a441b9931e26640fd942d0b6206e211ac02b0042009c00c89550982272a0dcc5b5265a162c4c84165a49e004435d8350816b09840b2821f043602d411a825f04ca06e418a8915275e26fa132c2e90616135212fc5890d2d08d618b83090626097a05ac2610b6a03042f2823500220a1c30685990a36142428b85110b96493c1a480b512c108d62cc82350b2e1c54008834504c216d406085e502ca493c148860d0b62099405ac59900220d1413085b50182179430680b50b6206042cc8011068a165c34e81fd076a279450584bb14450a46130821f0436158c2c4858b05fe28441488a1f0c6e288a11ac00704c203042f2801106920c8412e823486430594190426594ba099431b869114b102d613085b5118e004447284290692493c34e818111ba23640ff80b48b6b1c2c3a08428816b030413085e5093202d22ccc01104c20d440b283470d5e1d04b07455ba0c6426c16b90848a9f0b8487244d5937e0c1c4fd44178cca1a521cbc27b233d0ca609589a28643087c10c821d238244c416b91d6860b12e422242f388d65162157c2012832047c9bf41e5893a20d20b2c1e5055e21bc1908164855f079431880c100221d142c4932d0b621b844378265055e23943c283510692231c46084c7282a0c1cada88d8855f18c406087450b124cb42d880110dc221bc13281fd01821d1499680110b620d441a484c7282a0ed45058a231c362792132c8dd14ba27cc21487310d361a74ae841e58c62004428d821f0a1208749b986510da61b641328007050a0794155416582ca28620f2c0c10a36087c010821b0a22179430685630b1607943828a110523279439e949f0fd6221450f89b1062a156a0f2c4dd074e0ffc0ef81e505fa5b5a132c4c305e505964668409142103060b280c104ca27da0b2c2910182146c015850900320594517840514aa509c25c95d510de5c643a18651024a11120b2c417249e0a440038305016e00441cb834502ca256451589cf293e097450187e70b161eeca01865e82cb105c0088291060a0e5c1a2924f000e07ec28d85090a2e1444202896113ae09740b294930de61cdc3de804b0fba) (ReplayFast.packedGroup 6 0x5140018edb0c461c7c0f180eb2d8e08cc181876481d705140018edb00b2187c29b80eb098a3802075c14509b2136c0018edb2b823c3c0758e0b03ba079c0f181d50c2e19d478482571c9214cc6c283872d661fec41784732a022f1225dc2570f85000e0a28f0309760b5416c814503ce078c0ea81dd1e4a392400180570c2e183c1298e848c1f05146c280590c3e10cc78780530c1e2224785460f828a3614a8f8dcd115a3c2400989ab01be58d478f4003828a016430f82d91e4a10cc78782d51c92079c0f181d503ba000c3078f0b1112185a307c1452a3e373401c853f0ac6051402c861f0dc6079c0f1871109b607540ee871f09ba185c34c86510a1a3c241d48525070636141c3804d2b161ffa2ccca851502119c54444bb828a382c0a28599097639222e8c01328c1166616b80590c3e10e40a28f2489f301641ec861e864329dc1838a7a828b0c8412b832100ae29843e182df09f25b1c7bc933d0ffe1da439181451b6913e638f81e304660c0c1908a610e2207540ad86991685123e72f84491b810c8627c859900b2187c2e88e7b091e370421a8e5f03c61c4426d81d50e3e0c8434a84490cfe057c6bb815116f5174627c848f05ba36a41908f790a66010c1c187ff0ed218fc6da44f9891e5b1c29b80590c3e10cc0f184db03aa1374075869102b61b8c27c93bf0c1e388470e8df91c2e35c4167844902a21744702460f891e5b1c07580590c3e1a4437181d503c6056c29b843309b60b6c1688e651cbe3704721838708921746700858d16c113e66fe82db1c71123e02c861f03c61c7c119830309f21664219848f05b60b3c59f8e211c3a381431182c9003e385445685330086385cac787dc891f1c7c0f18233060613e434880590c3e166437184331cca397c6fc814f05a2390c31182c9003e174429b88ad1c02396433a848e8ba313e46fc8e550082399402b87190d022afa2ccc5991cf60b7c6fc459985b60b7471a44f98e3e03ac38886950e3e078c119830326e22d0a247c7dd100a11ca226c15f02c503ae02c84390c3d016622680eb00b25b1c1198a6104b103ae24b80eb08750c867e382dd1cc903ae02c844d14c20c84247887502160d5c0758143169e03f495e8bd31b91123e1908059089a298424b8e491e4a10ec16b85d08643016402b8f3f089a298424b83211c923c94784848f0c1e13e2190c44d00b2015c79f8a6106421c6424b848f0c1e15b402c844d14c2015c190885f10ba1ff442a837b1ada3de2226c0eb00b22cfc226814f0b2d113602c8b3f00ae125c26d84d91e12149421e844509062d3c00b8edb25da203c72440eb81d6113402c80570b324c0c76d810b09b2136cae087bc8b3303ac38f81e300b21a1cb6382330606015c226852704221c6459f8357086e4b346e68f091e1e3b6c1b6806d139a186c3fa8bdf1e1903ae38f81e300b21a1cb6382330606015c226871901d62cfc2cc92cd11221a0424082cf1dca010c55f40eb8e3e078c02c86872d8e08cc1818057089a149c67d82db2a561e84075877b12023344311869c8d0f1de4226849709b6136440f82dd059e1a1c77f481f80b2015c22687790e3e1c4434985272b023de433e84808ef3016402b844d0a4e3c24792804300da1ffc3d187792aa23b6a3bcc49717111a1eae0843a8ba32d3c76d444d889a363422680590ba201043e18d768ba311346bb805900ae14941c187ff0efa113424b8a610f861744b6384430d0e2d3c6c045d180b2298424b82330ba21112343c0ed022a0b4416c8f248ba31c7c0f1830300b21f0c02b852507061ffc3be844d0d0e062c2e8877901da04541688d848ef3547c6e445d18e3e078c18185d08ecb0b2400b92ec8d0f044c07580ed01de2404b2d8eee8a730b649e1444d80b211343e186871caa00dc29c468780b2015c343844d167e1c640f1871f006a149c29c87650466014c18180712a061da47bc88611b5622723b2cdf32d8e0154a818f788a73016402b86870e3214e47c484fd2a021ffc33e87648d0f016402b8f091f1200dca8087ff0d0e2f123b2cda90d0f1da4ac1459980b21c4438f8698889b042c40f8687169e016402b85991e123b6c29280ed089a0e040c582d905aa3734792951f1c911666085881f0d0e2d3c019805900ae05143b287690ef21ffc2cc888781da0b4408a4145806601c417b81448d0f01643438f0f0a723d6a40fc10b08261ef624b843c8e473c943918e348f5700ec1154723829636d237cc6f9008200dc6b846f99c2a00cc6c6469d9b2203ac1648cd08d23393c70782db1e05135672f959d1bf101660f184db0e3e137426a8723115e01649df88ad0606013440f8691086e095c34e87ab0f7a010ca9387f50f8a221c6cc8d810df2334a443d53f11491ef67b08d8d02a200d403847ab8ec21da43e287ff2a4e37cc7728f5b0df30bac16787aa8d231c8c26a869104ae1a767328e551b8217ec6bb469180b222b424b843b110e1a442478513115e1c7c0f184db09ba4efc181881f009a1ef439184d504421be434e8f612b32363240fc49709b6136440f48af8e46135424b84db09b2120c21e80eb003e2d3c4568f4f1c2e3ba416888ab1efd22b626d84dd09ad22ae0a7804111532ddc3f948a1829e0e0243ac2d3059e39ea26ac4d50e470e1402cc3ad00b1135626a849703c6136c38f84d909ba)) (q (ReplayFast.packedGroup 6 0x1b5c24740a18a4a0282448c5252b5e4cda447c0530a9608a23c9d6170f25223616f9174911356c434b853b0cc1220e07d802e90eb039c07280ee9063059c351883090c7227c16381371009217636686e690b70c2c652485197fe2f9c5f58833861e1202416ca9f153a0c3c55447f38fe62a82415cc8f0901024604880ee904352d4388481f83b6074c0d7481d85b60b7c8ca400f80721dec3b7800e901f33bc1868cb8900b0bd418185550b1d1fce6048405181d1f762988dba8f8b168caf047c384fa164c3ce403380661202075c24d01d51ef62c9930e8f1b33642038ce08ef34ce41e84777883e0b223bacacb198e1014664476d958a10146554765880a30f23a8d673159d1c9e97294132b811c8e16a82db23fd1c7e6398c6b080631c238cc27922b51c466098c0b08ce303a37fc49f09322f2237cd2e30add1bde3c680e88d3b0d7c09980ee8d23037c81f4687884212b4a7d463f82ce1cb424e94c9284a4f8a314c32f25c9189e19382a08c3f0a4c1b7405f80be016c077461b88062a1230bc0370dfd184e29192d88c230ce4077460f832a03ba2fdcf4505ae3b722fac1231dad13be077880909dd167633286988ad315a42cbc59702a205348604597a00e053c7f94569ad524032001c00310a1157e0018820850f000c1434539800617d227ac0032e1d13be001946a89bb000c2ce408b8006022a0e2c0030389136e001970c89b3000c76144d580065b8a25dc0030c51123e001966e88f7000c95c447380065c6a062c003018911360018f6c8893000c9ba441f800652521dcc00318990e36001876c8203000c08043878006229a1c0c003111d0dce001855e83d3000c37b41e780064bfa0f1c003262503e600180f882b7000c628411580061c9a077c00303d103ae330869480fb000c0ca946a80b3000c10d86d10dae17142af851c80af0c6423d403398e2119c636400380ae363402b8d9f022a016430f80031b6a19fc077843500f9000e019804300ae04546cf800300b2187c2198d99280e1ffc3be8d5101d503be02b8db51b3218440f3405780ae04540ad803300060544a528f79022a00cc00194a50a62540c3aa80551be5015e0198003294a3d82019c05700b2187c0198df90872015c6bb8e65022a000c73d86270cfe5abc72a403380ae35dc73280590c3e042c0198433169e078c73d403380ae35dc08a8e6502a23954019810b0006397c26a80ef279617ec3ba84f3091e224a0f3c0571aee363402184d880fb015c6bb86311b1a010ca0387fb10aa1fd43e287ff1ab635c42208413089a184c12984d900fa53920f1ce431bf239540a6825283bb00d4a4741d599b611a45a9411580ae392400194a51e11015e25d81dd03ce015c0f181d506e63c3c30b8d85000600cc1c380ef022a1ddc3a89583105a014c5e2437386e6015c79280590c3e079c0f181d503ba10d45a78e0b1db6185c784838704a714bc29c4057a6e20dcc00181e30e221c7c34a8481165e3cfc181825300ad0dce02c861f0866000c21c815b1b0a35c46c68d990ad2367a0adc0590c3e10e437c84330006079c0f181d503ba056c7878f090c2e382c1c380ef1151056e02c861f08721be4219815b1c3a3d6c7d383730c7a0bdc6a043738ed21ffc3f9415b80b2187c21c86f903aa078c0ad800308e60dcc02985fb1c42165c077888286e707540f180590c3e10e40ad86f908e6136c26e83730c36183c3b087691bfa20043ff93bf0706385c27784492a590dce1b9800300b2187c71085971c5603bc1c08055022a13d427984ef0a561dd47e08801103a1d341e9838d083e0ee47ca461b83aa078c02c861f0872056c23984db09ba183c6fe93bf0c7e385a307c0030ad303bc455447380b2187c21c80031c2a3d840a58d510eee1d44415863d1be6330c23944f98f4e140c11844d9800636349ac8db4889b136c26c8d812b8236621abc035280e4d6c036427384fa3e6a0a2c4c706a103ae21c8d7080db00d46b94003828a3c0c0a280031db603ac79282731c920b8470580fb00da016430f81e30e3e13e418182c90a260d5c4198f1e86af05140758f2504e639241708e0b0e3e000c76d81e309f20c0ca5f831f03aa3c241ab8ead263a11346e644f984aa01b21abc14501d63c941398e4905c2382c0018edb03c61c7c19794bf106e0c0c289888c84e7095c036c14509b2136c0018edb2b823c3c0758f250c220dcc02c861f00ae1c6429182730ad201b472482311b9a2e0c756821506ae3c7c1e98f0d0b363c243ca892a86af05140758f250e32136426d80031db65704787861106e6216c13d859510c64f12036c14501d63c9402b85230e32136426d80031db65704787861106e6016430f821105c20d5c6e68f0909f20f5478f806d0c1e3c322b4c059098a187a139c0eb028a3c940018edb00b2187c2b486e50a82016430f86e51e3e140c02b871909b2136cae08f0f0c220dcc3e18f09261a1fd442d8ead065e4c6401282728c1f2c843fa456980ae051402c861f0c1e1f0c29e8f1f1e12131c38c814509b2136c0018edb2b823c3c0758f250c220dcc98687f510b615a4756460f828a03ac7928e4905c20d5c6e684f90a8103ae0a280031db6016430f81e30e3e188c07596c704660c0c96682c70c1e1a4472486e3065e3ab430d853b1e12517478f461b8e221c7c34c8e008c1f) (q (ReplayFast.packedGroup 6 0x428a510c76b05410c9e19384949407280c5108af9080e34ea510c40308122bb250fc5350aee22da50ec4b907c9285636b86d111dd28462f7965e941f1cac11b4a0b87260f1c28e4a0987fa4efa244c445091211024e9c3fb2d060f544e94a078c3610245bc41998342066407743358e3a0cd2501cafd1aaa101469f4a01805e26a607f89a893ff4e841ed488b8e8e222a349c7210e261a4a4fdd0fd22c60b5490149f98a76137436885ce92d7596c311810301fe25ac1634489891210c24fbc4a915ed27ce5aa8b5908062d5a4f8d68d0e3e0c4cb1045a98b4a16a24f7cc7f2e3e2ad42018aba93d30934aed49e7863258524f2c6d3114d192632481e8820f03ec083461b950e186c53f49e38dbe243226dd40f09b527866058b1b08d6304a461c73f1185277e48b866c91df0d7c47749ddabd60c8a4edc36f07bd27665898bca8cc31cfc33049d78a0a173a0dcc403037127565ec8a99080a2f6a4e9c431087527463d983fe85e71cdc17949cf91ae1f5a4e6cbe3185d01662e6805885e70c6417949cb834a2f52476c1e111d91e4e3008792885717bc21542ed8a260bb24e3c1f325e5271609b943e84bf270c12f41398272305a4e1c2a901690dce119837287d707bc1f547cb806e1f2a4e0c1f318b51e7613e879c80af11ac02b49bfa8f65702495c2a9016a24aa4decebf22b126ee1ef83d1137312b41f249b7860257fc365492f925e086c17e49b596a604445df49b385fa0c0c10f88d68faf57fc3eb49b186262da2463c8c7060e58624d7c4bb08c123165a488c4935b54641838313168926ae00d86949353040c07749a7aa925264999417d804a05f455649a58a2616ac49f811493471b0c230492b8dfa24aa4d0d5c716a5040621e81010905267e6008c13062a2fb24cecc1318020c3c5fc499babc62c9cb0a8c06933348ec7cd915e8cdb19b408a44cd83ee1332410c71110421c5433646618cc2230c36881148ef31de428e4997814602a401749919ee6264249ec6af1279265638b86ec9327080c05680e886cb1cdc1b249118e2a24424c8cb1b181e11a460545e18bc2178c126498fa69a1c4235cc6b906a12636062835093171f0418149898a56290c2de4987a48254ec8b24985acfa304a4c1d63713050dce06c83729307511437e4981833221d24bfcc1518022e5c4a68c0c8dff148c447444f889e1bfc5e8849b1a2d082e10580e88e3700f438d84ce92fb38dc4bc4615a11618548ab497b868205e43bb833c92f3392c6e782771d5d247639793dc818b02b410193512cfe50ac07480c5123925d6a1588f28f831f04b3f44db89b65c4c28e445f8272117a4b7d1ed2d0242ca4b6d1c9211a09dc8ac496b86ba03ba4b4c64b2ddd259e8b8827923c11bc62a586f11d4d25968e3915704f248ca4b1c70d2af52586b83933692bf010c5d3495d84f209f484049598a4e25624add00904f2406a4acc03528c9249e49387cc92ab53fc0374399873200ba4a9c52b0d8a42e24a8c27d20e9253e7f4900704fa40c24a5c27d2481251e63893a318b92516837827b227918461af813f0c224c6a4a1d07f128609ecb604943a0c609e483d4941a4aa279c8af493f8aaa19ca49ec7410dd124ee49c8b69168a0c3c5a945c78b82171c36688ee9273565c1868319196524de5ab968b19e924d65b58b53161225345b14933829e05447fa49318b421eb2497c8d70601237646b945282d72b3c571816b1589236e46e88da925b0cbc16385131d2124ae2d7851c88bf109422f49298a6a244a493c04502b91ade297853328b6467a359c5370da613521a1c3430d661ada492c537091e1942491c315060e2eea490cbc317560c2c5dc46638a6a198cb6c86db0daa135248ec0c3058518fe2db863e90ef1c7443b49198aae5c4a473c35d022a078c47349178e42078423149118b5e106219ac7151221022e19a808a922713742e749118b5e235a487d54f16cd23b607f877688e723b4239490d8a762f842e749098b9a171446b4907891e533a482c5170a12173a480d54726364e5247dc3c90f5923e66728c5d0c6e338a47bc099176923ce10181ae91e30dcc23d48ef91ae0452476c71506660c0216cd16722820b6486048df86c2045433888de91ab459446a90fe91d7167c473c6b30a3919b6574866d0a390c4659d831118a9216e42d8cf491cb2ac453a830d155d231665288c519e9238e0fc8a7a8c5f18bc08084230281238600d95da8d6f1adc28e48df86c2157c9ab48b5916a3ffc0a7904c91bb31647f1814f1fdd236e62c8fe891b3157c1d248d78cde19ac28e459995e616620bdc17b092516a62d4811491ab0b5490248d38b461472468c1150686107c3394335866a03ba0eac1d519bd233636a86db0229231e650830b19c523161888b56916722cc458c151116122fe45f88c5252619fc94348c58cfa1a0494548c38cc21a4a460c099177d22fe91a92310cf648b215dc67d0a460aea042c085016122f629e8bdc91772edc0ae48b9a8a2489a45bc89d0b9d22d60a8814b223522ce7fc814f206d22c60a59108915f40a4b42922c915b40740a590dc915708cc06c841f05f6137428e48a9901228f20c9c73d0325103e295840f10fd06c60ec81d10361229e38a870b0d25068e0d1819b01dd229691a82e121e5227e2a480a08df3536c33d86f90fed227633081e89127) (ReplayFast.packedGroup 6 0xca0abc1190c16181408b82a91d064e7c0ab92f1026a269415287a68233045c100811906a20d1c08b815d0d5e181c15494a71496131498b433d98a60c3c62e411984ae181c47281170b16073c0e881d3040215fc2ba833d215205741f2899f245a10e408b815d0232162c0e781d103a608042bf857504ae239419e86072152182c30282a9016a17cc38894b712321ddc4288591257a261a19ec15d0c16181c30282a9016a025405f841515320e1c1d2808914960cf41ed94f109b210d4256897f257a24440198a6a91cb0a9408b860705520dbc1ef80b5124d04be08f812f02ad0cc619882fc86430c844724753811259b2228c1fb0ea5045e3c381171396293422889cb135b0ed4184d519135a2d4c1848ca088a3272c2284a4d8cce56c2460c8c1159d28963d68a2501a20e9a524cb01061a2e4a4efc36f07b9276e6828ae5080a34724e7cb9f151a10145cc495b92b640f24e5c589022d0ace0fe82b29363277cb2089b1090106fe82c8cde822f51d40df89cf022e14f43048603055202d42e585c3127652dc46b88ef05fe0c0c315949126ee04dc1914117a8ea273c4e59521054a06fc12b811713b5277ea6c8ce293b7295415483df06de294406f8ad6939706fc12b89cf28ea24ec02382a912c61f5c4e585e51e45273e0df825708a3045c2f9845091cf12ac53141bf84b2239ca3a81170c0e06fc152952113b641b20dfc60511ce51d4154857f0aea24ec0df80b513960fe41ff81df06060f1c46b49cb87464164a6e89418632292453e43a38ea2337a0dfd4b7016a0e8c1d38f23002606fc4e748e791ce096249cd13924b9239e08b860711ce25044cc48e78c0e0a9447382a9022e48ec8af8f9b14b62974a979433065e1c8a473c11724591be699483828cd31be4473866916ad239e18b831319e91f86152836e8df312046318319167519a618a8b868b2f2d7418b8cf88007046c0ca8003005d1146929902d2356114491d44f9a46240a491291a708a300dc5d342b187061144050417dac8649020a2d157294a489208bc117028a0aa405a86070b86222208bc1450c0e0ed40be81450c0e0ed449b86090c0616c41548259130a14f427c95b7022e1b94a0f411784420dac1b187e90f6a0a0c66a8597056219a408b86508cd311142208497084250b4688846d1a29165e53e80991612131cb1644f9828a181c12c85f309f21be46e188ae89f340a49129501234d0ac6691846d1a3905162cb814511ce05f4ad882b10cca07564d681d482fb335449b94b70cd105162cb8a9d0b2e096415485f302fa370c37c9433028905f62cb96cb11ce3354a5b8259054a0aa43f0817d028b529c0a283e482fb08c44e584f9044e14140be834691cf165c1da47e1a05248948d388af2a01165e2c4858b19aa24dca5b85970cd324e45a2830f16d1165e2c4858b130a335412b860b054a0aa405a859708be1f844158aed0c161814154866915de131c1ae83e5124a1ddca1992bc8fc316242c58cd50b2e117c154893706d626142ba857f04ae182c30282a5016a20ac1b187e70f76239c3f089df0a260b2446a84c507b60dbc1e38377149a590c5af8b2d2a021a22473c82b055202d4b168ae911ce0d245734ae990561c844928777028a59222cbc5890b16261466a85750afe095c3058605054a0aa405a859715d2239c5778aed8fc22bb2577c2a90cd20d24263943912c92ba638a872108b62ba4576c4c5294e50cc3764ae9924a10ec33481a703522682334c35113424e7c4b2439d873a00ba2cbc2a90b12162c49b836b130a33542ba857f04ae182c30282a5016a20ac33488e715ce0d241a394010fc22d442248a4d1d06165a573d6671e0213d2334c66908b610f422084c50ca11be691a9231244a1be481449af8c8e193c28e49199232147420c89ae959740cc1708ff6956b45141699180955f2abc16e82d320092abe81382cf202526f68fc915905ae490a0dfc3a7037e01741e387ac9223244422e4987930e26244de492ba44a3e6c8ab433d855202d41ae88e70e2a24ac20f833c955b5a6c84b40c7818e082a554cf9b244905fe09a866d09b61c740bf96c2953f28ac9164a6b949e27ac493ca6902ba29ac0438207124d2a765fa822c953317941548f23192514e610e853894ef16543ce4a6fa94e0d42535c21d008a021c74186c9070d29a60e893de81e317640784a6790a65bba135c26b054129965918b1d164929862fe856e94bf113428e4a5d84ae0de252dc25714b352948af4a5791ae0c0a1d1d4b707420e8c2ae830294ab3fbc85a90ad057241e2529cdc72a6918ee2f7863a94a341347f7827b2039293e8b6928904f2477231dc0d30541165e46d863b04fa165a526c63b166209e42cb4a4b887219046494a49880a2d7a042c08506810c9e1348326948f0ec466a4a4591ae0bfa1cbd073072e44fa521c5250a564972520c03700823fda2d5c5a70b56079a51fcb670b6e2daa320c08907b518ee45a93ce89e71904279863a947b16dc3968846947712b4684415b81ca056a391c72321f51c9e393843a946f0a5cb184a358f6604b2519c2a9156528c604c8e88945f031caf34a2d82060d02515cc4f22d922964529156945326a416549a1a116455c13e9232926f268449b4a278e4e0dbca3d4a258f660fe24ebc51313ad288e6728cdf093233724f5d28913d6)))) (q (q (ReplayFast.packedGroup 6 0x296609082a92c425a34186969102420aa4b10830d195d265652c923a928b1c3c4ca480daa4a25122c0c581101915c625384210ae213ac38a95d896f300ec9624b7784a200ca5b8cae301322f3a5b6c4cb03692d766088aa10812303a2f4cfeb0bd240221f1d39307c5056e090815a96af11b49db4b51898a4ea25a7c08718912d261ec8444968f5b645ee8340968b1b6c36a85c50cd915662ac934896872f3c6718d15129a348a532cce1179a344c4a68d20828301840a0488f8bfa223a339c705027e023c077462582420aa4532455d88b615743128672967f1bec341495d8a5a5a9444a46b78abe0e9a0b0c6b702c11e4e1eb8f210f5911ee8e8916104f249621a0c01106810ce629a82a9054615e43c988b6840f405c81f90290576408a098c23301b24bc49c0847a811f023c19c958714510486a37895d040e0484008815f014a02ac364412182ba0d1c1ae8207024225740988a6926f20e3435c80a511052cc61838315198120ce4198c56964f31c462e8c6f0a1e2eb2591cae717b90bbe17794f6964326bc2a04b0b85460dba4fcc7150e1627e24aec2072cfe057a4a2d39504b1238e80f894512ba407a252c18b09490dae1b588e295a70dac58581f515a52c761b790a8962709e48414a27ab82289c9724b0b86d6238c5ab4b0584f24762212c025084a268a57ec58d07692676292837a9223540489648c9922233b420488c891c707f44714777933a1dda57cc4c508892bde33781c495eb3ae45834aa5968e2d52551d24305ae47e2528ca510901237646e815694a32aec2338ab693ab294424048dd915623724e1c4d7075926968b7920b059e48ba444c607111116762ce89d5257a0d7420f480f911a20dc95e45c786be171a345c9a5101d01f60ed807c8b4f16f4345459da9f22232107c9c3041d09ae3a3859c8197032c135442b81a610aa14fc5a7053d220e10f888291a708744694a19816a0aa450c417582ea02d2410c821130918be0ef862e91a30d7446848638c46218a229c52508a5171e3a085c68d671b643594831893a20c2455c21f115501f60e6807c8ba7174c2ea8794931f0b74912471195aa1c4246fc5ef10b623ea388c2ab06c2237c05a8445124e1c440229603014e000c1d6471191be0f742d0871128c618841da471191be0f742d0843b0e220ed41d685350af6263caf792bc8e2348b454f871089e7215427948df95aa12e41da83ad0a6a095446f84c517b9237e15584c50a6a275c3a586212d9e580424a88df165e28b495e814493ab2234a3892bc934b0c64651485b872a2692414cc19154620a4552460593aa181420489d510b61812578d42303be312a577c0152aa5046e091811b005d2bb620a960295d3168442b4a2d859228b416345b58a7a16d2526c5a327811c46240866915ae102452642c581f651c438882c48183148c0604ae78b464e74a104ad584ae0ed2568c2c9058e040c9cb4a9d8466096254cd6b713352a5612182aa91d74234a529062853f0a7caf348a5848652da309c67d0c2522364528a95111a430a2dec70d0b790196124813b00c9212e0fe884a868323ac1a04a9585b60b748874a6ba47a3e6c8b04a5d84aa52da52dc24b060529562bd824b04b129465d5831916052936632831916790ebe1d7954704b11a4634890aa904b20946394a098f661eb2501ca93179a101c5e341e5882607923afd71707fa1d7a4eec10713b9272e93394a522dd231e46389ee934b21141ff499d86ba0b1247dc02f108a23ea488c91115a910c621d89270861106620c94b480070674001498f8c720e444f7491192222b4a02ec05d01a9261e1fa83ac92ff1b4436b84d4924f59ac222491997662a3c2048bb482d705ac53e40fd888a10ec07e9388917728241d7487d806e01047f9475fa72a4c24aa3464198ee317463895d7175906b60ec81d103590b3643e82cd22e244a48b490091d4e1d7c32042cd9bfe0b3445d49118806102456848ed9a4234742018d0491cb4b340db843c9193101c675461b8c362dc42038b84918f280c31b8aea8be317c408a4845819a211245dd2c51f361e6493491b32cba40d243ed0651f36427207ac70d01e9216e2018a94904b2acc2048c708bf717ec72547e19efa14bc43e45f186e617c2388c62b15f50b3616685310a4e4a8a37cc82508b11ba638687150e3a19b21c7c3dd07ea0e3a320c2cd266d0a9e27082a68c0b275454b840717ad16f638a871d0e4219b22bac481166a0c6462f41178df216f2019c033022e15d445d82590aeb1624019c033022e047c2ba44f9806e014c464422798e2346c18a8cde806700cc11385cb294d00ce08b84f9006609642bfd5b702b913e608b803312c650ec27c811900660ed227cc0330be60d4427c4227844e00cc7508258844f0aa42bf803304b21904113457f822e15d401982a915320ed427682591b8615fc45f94de8aff131457f457582ba045a0b2c1650902318c1878c54870f010401b8ff8867b1b34374416590b60c1c18a8cbe82af235ca1d4033822e182c9ec8032825f0594a1e4119918e0cf42404033822e162c08c8033131e095c08b815f026626744cc4033822e046415480b5025e181c12b803307ca0f7c3f08869215100ce08b858b0232095c0ab82a90c16181c30280b502ba057c9bc934d0afe15d409988ed14960d0c1a38a6b29f2) (ReplayFast.packedGroup 6 0x1fc413407583a61c4c21c84eb03c21c8421b846100ea24741af92cd03b6057c2c68f012a3a07520afc1e103a6057c1af81db165e3c0248eca9d01b1076e74181db034a1ae2392d235245e1b1491941578496055a1acc53b06b225fa300c7250e1e1c7430089288f9b04841548a3f16350fee09080b50f990a7e1fc829f07f520b614982588fb355841ef47b783ae076c04547059fae46a2375c40129e1157681982d72041100620083b48a233c6c4a48d82880314d4262812108021cfc36d80110b8a14441ee967f04aa0a8c12b8a5706de2cbc28dc6151255100620085118156144406284c502421eda200c511018a095420085c50a6a1314a1583dd26a20eb421d85572bde1b3428e86eb0976157414b86b88a23095420084c50a22001c00882850a360f749a8855d898a0aa41d6843b269223342c6855c8a3700642628121015a1eda200c4c50fb2087c28d8705105a075cb3f83d7080210c2416c21f05f91f662e285350f82295a3dbd62915f11e6e8dd827d20ed19865fa86608ee317f48b146e9a48217f491f46a5843e55ac0498a008b8f4564b4991c88adb22342404091843626a417c8091005d13ce09082a913e513061c58696819714743b580ca88bb1b8c74643ef8d4a1cbc24c9709288d0cde6728cdd141e2efa18dc6e908b9099e24f891c84c7009400a82670c4d04c698682df09e61fea04ec0df2e4d00ee01d91a5204e014c5109155013a3bf490985332b22529411180df0286422443d92bc813b484c510915521e200fc29983830ffe1e8c67d9206807700ec12a9220807700ec14991c5050a28848aa8527204e481c1518243013a422452f827716f21e643cd92e725c6098c27b856d0cea20b204ec03b05460a9490390270ac60a4c8e2829b1442455404e90f1026209e4908922307b22c046e2921d0d2e5c647918f9e826300ec90382430ac61a5c428409d9442455418d83ee8077409c01d90f104aa488451091551bd2481a01dc1312112297c51091550076095491085270b8e09f413b9223238a55b44e4833715de060c04e87710ffe4cdc90943379dfa04c484485c7098228848aa921104ee471413e922304aa409c4e48337240e488409082ab0d2e17cc14387b71586256433893bf242d171e81392070b8e28848aa825524424b443d08767139d171e09889c921111306510915504fa09dc9119421238911be0ad8aec863b199c746431b8f421ff47c492128263484412a92211442455490384c10636048409881a5273e471413c921d0d2e488c34083d9243e5c6469e84e11a3504c618d8121240e409c12a9221043628848aa90f107de1e843b382f7242e1584aa3813128a60684155870d0e3a0d442e3860c8637481c12a9221144245548138527160243c41f782db02961e843cf87670fb20bdc90b954708de0ba459b831b063a196439b8681271e01cc0288cd722292c0677e887b834a056ca1944c19442455412a9221204e4b443d08767098243c490382db02960bdc58a9217287a4e042b0846f02624efc0d08b4f0d71130612a92210466409c02281a51442455496887990f424b9c9778767160202c49cf8089238a4864a9b87b110f613049be4b0181ae481c4e7c9cf00e5297e03d807914be4862546c0df2ab9297e30f91c4911f037c4474a21a40e409c12b922104a2469415c9212939f054490e482d81be20b24e4c0df204d045e29581168cdb19b435b491fae2a305248dc7410c191bd637a8399884a0e62440c7370d051c668e5871924911e3635795b88e93091c15046e7848a0aaa324c2ab0b830a6412c447f8dce11fc35586a90f51162e10c82ab04a22882269c76b055511fe45386e688bf00eca9e8b7886b709dc8e943598e8214dc36885c10c02224c52f42b5976e0ad2192ccd50f1250f20b7c23301b2086c3244159a7fa09fa0aac78d159d03ce22f8159108900b60168b0101e621b45cf40f3805a2c040908b9280ff0954019406984b608cc145402d805a2e7c4408bb880cf0edc1ef405783ee11ac32c83191c8100b65cb881b151a015c2c5858d005a2e8a02bc05703ea019c3a493c70c1a518c24b84a7172a16c45d2942d1739019e4e7802d805a2e845c889c91736247c48d8b9506321ccc32c846b0bb202dc0fa835b0256134cb27936f0fd61fbc3f3877f1046072c3cb815508ae01fc23f80f3064a019c034816e805b27245cd8b95172e0d644e78737054a2e840168a498fd6208c442845929fa5bfa4e7c86f17450d665cb8b9502860c645248ba30cce0d624e4c9cf13910ad61c8841b056a0ffa4e7cb972baa206c20d8bbb151927263c38ba080af015c4e4812117322e8427689ce9733015c4e48b990242101c54640579602015c38795d49777101c5cc4057973e015c5e28ba0939317945d089c9173e1024546812117762c024e4c70f1392502454649c98bca17bc4e44bb787222eda5e2c2a90bca273a5ddc2a917732e8402bcb9708062e645ca8bb91746015c1dd8b9a97732bf45cb4bb78e1e1c74ad64b93951a10245d08881a8ea2e5a0a9c8812dd500a623681f90052054a4e1c9c30769252e8ac894b21192e26aff82ff0c4614725c3c517004e0f425abc3df06de250a312c2a9024227345ab862497030aa421c83dd07ca16846ea4b7da0a6416c13c905093571cfc11a85c513552dee29885332485)) (q (ReplayFast.packedGroup 6 0x1a2c5528b7481b314b43aa4075859a2a4457a406b923a01ac06c815f06be2ddc6c18827024201d459781852a3e1a4a0c2c35d06be1c841a38b2f0692117440f406b923a2ddc0358827012a4d4203ac35f1b861a4c597406b923a2ddc413815f044a01ac0c28de51dee3c6c03a951f1c4e3f640a58252830b035c1b040d982be061448b8e371b0e08f411280d9013a256406f845f1cd524760af891c92bb2cbc0908ac292b302544bc4917844a057c5bb882701ae361c79e8361929203620c2c959030a2ddc4138d8701ae03644a48224830b061411e809506c2245c739436184fa392a0c2c185047b359c03a8dce830b089401e8959030a08f4739426f8a4a4cda0c2c959044a0d741b0895d0b22165413781851c752576112803d1d6625660af8f3c928f014c06b9634922f08844be8f4082bf245c9a8815e922f025403a82571acd218ea9383830a4a458a42dc1a9087520ae415926a909716f44d1484783e237d2415cb0522d1065605181950d9621d2379c6f3167d202e28e86cd09ba1bb23dbcc3726120b22065c02701951d1629a83b480f714b403d472983b21eda339c0370c79109600b842480430084339407d83b201f21c6c07507190dae56984df06d5008e15480228e3f0114058860f833a01d4307446f80ea11ba317c1ff09be2c34090884a83c3078431742b18a420ac2375c7b31449161e2c38a1e8d3714dc4314003808a000a348c35d12f5136e48b84da8ce7004c42d433d80220cf2320c53b142918fe154802325ee4ecc2e74589a0c63e6c84645118d462b72107cf4315b902ee10784810a2202ea107c2a9156631c41b38c5d0e7a16242d885cb18ee1a6c3f4886b041e31bcb2694c88b131d141b3858926590d9e6388c6b0e3e101451940bb98e21cd459981f905522acc6478675136231741b3815309d210143f58c6d18d622142f2863f0c1a158c12a80bb296e314a31fc4970e825104b26451185522acc6388c8f0cea101463585cb1362317432093a3041e5932286c51117d912262c2880a867f1ccc3968d22859b07b40f781f114f50a5e04c93fe80b3518c02c41798b9a135422689aa80b312e42d188bd10ae1394385805928fa20b4a26405989722f74272870b0e52168c42b83b5255a081401189292dd214ec4eb88bd039a16c4222892708764e7c20983dd06de0d4419f82c905d2090c166805902f22a4c5e78bd10c6e1a420bcc17915c22b9431f8adc82f3026434890a7214619ec5a1405995662eb463b884718dd008e40d82a30b4628bc01180590b9a264c1a8405980462f741b786e529de0f72011c2a30b4605e41388015003a52bc02c88572db2008a02cc5a304e2009400e8015284205e402c821d15ce0b2495f850d295e09644d586eb06a505e610e81790b9a1f042d1821d054609c4a108ae7003a009414b8a5682f301642d188bd10ae275c1da93c1132605e424b82a3024209c4577888d0d2e20ac4a341799252168c9e08993043a1f040bc8b0b07b905e62d193c11c6e039c3e3887502b619cc0bc848892535c049524297a57e147412582c880b335ec29d85a3043a01643108e370da21b5c226851d0c460a8c573405980b214ec5ee8e37112608742d18a151af60a8c5918271004a0b2202ccd7b0a762f7471b8a37052e005459192db0c46016412c48ab8fea2672422cb1d07bd0d6e1ad9162871317f41c447cb96ca29f42048b668f7b1ef439a873719bd1ef668d873d19c51e7666f840919c11d3e13c91d68e2709e486f4511956602645d641ad83620f640d643fb898e06c21d3c53b0b9d076e0ed9123222e1c4c86683fb200214448908713219a1d3c3ff87a3074e4b423a7d1211f12445a288c713219a447488b825520024354880815106ad0e9e38990cd0a22445c0ed91230a560e0ca5287ff0ed21d3c0ed91230e2643348878279074e438a3a7d11d0a22095480090d50c7a4402389d11d0a22445c0ed91230a56400412890d504ae44842fd9100874f20b41d34511a22e00dc80043a7aa5e0e9c880445f8a4a14420edd11708be400412b82512242076c86a445fa22e433429990012202529444682cf00762d2482e80df013a4c8c86a90e305261f121e7d339079d01ee03d88950f7a164c13e845f093a25722fdc6c1273218f2288d59100121f2a1fdc27320b90e9e167832f00750aee29385fd25ea1e720edc2b922010756167803a835f07640e881ae82f74c6c45594b68283101c56740f782760bf2041c083014e370c07b949104ae02d403a8045023e000c34b83b113621d3a041cea1192602241ed8045016a370ca488505082a4e2405f8c930112020c0a0850104ae10d41da817b074e274c5bb951081ef095c7508dc3012a03dc649808907b612b426283b52a9a1a5c45f8b4282f7349c09a8461074a1c74791414189723f849ec84310e1605ea07bc2571b86069c0ea869718ea029c12b80b5008a076c36586c301ee050452341db814e06740d28195034e524428182571d42370c05a8075008a03bca4e8003108a0ec466a95451dd90756053819d008a0fea0e9c1a70ddd01d604a806b044a074c03a81d504ae209c06b80d903b60aec6d882b91fb10aee06c852f0a2235fc15d8da48a2309d406c41db8a2203620eac09500d6076c03a8225012a36f403585fb2949074e06c8233006501d66e1807482bf) (q (ReplayFast.packedGroup 6 0x58c065941303820f2c46b41c18dc659a437086d90026193c47282bf0c46058c065941305460aa410f86d50b521eccb5d83b482c734f4a5b40cb8242120c0b194a680271b8c37086d312d2004c37188e48027193c009407ba53a3e6c8c740138db201ec10f86d311de1b5417d838f0dc61b84b34832f057e0cd400982a90d660964a48848a802701ec36a86e10dc6188cb34832f057e0d1436c86d30cde0bec1c795570c62032c25b821f055a096411092db29222ddc009801509064ad41e7858b03821394192407b8c9e01ec311821f0dfa134a03dc38f0dc61b8403d853f04624b6ca4880171372120a03dc6d9071e1b8c9f7812119aa0aa435986232aae1b8410f864f0f66096417c829d06e621d4836899b00f50e3e98486230db21b4c7b9855f0ce21b5410f86e1027e555c371864f08421e441c087b3116e00741558875071d07060e096dd13620b8c3e787eb078226d44609054838300b44cd8bed1636070460044b780fe1352213c7910ed501ee8af925124aa425403d924c83c72c4458383151605032e213862307f2105416481e3152a0cbc15586d90da62bdc371821f0c9e26bc3c880cb0daa16bc649867109170f2c241444993de2bac18a88c883c7109c36c821f08921b540f185e3135d11261fc86d3082a258c31182c908920bec01943738db21b4c10f837305f616a44d744278c460fe420a82ca87f306c41a2883b25ca12fa1d5c29504d906c632781b10e8213243c6951b099206c43a0878d107633a4311821f2936296c40541b189920f941ed82ab015e4bb405389450986188c10f81b129421e3414a93a10756298ca888a5518cd0eaea2094eb084e5704001843c8363188c41d9393058e06c462542878dbe1b841d592c70da206cc143899305561b4436b81b3022a1b84008879087571b4436b81b3022a0a1c3708011015a1e4415541b383661b7c37083f9258e172c30e871d002214ec368864b0986171448485710b7a24fc1ff83aa83671b7c37083f9096e187438e80110da2080c0d985c50ae2122c63e83dc87f302b41eb85cb0c3a1c7437080110a761b4432584c30b8a24242b885bd07f224fc1d5c3ab2a2112de37086df096e3f2c21b83d7036922c6245895e8ed71bf41554007850a001c3b547838096102418c8315167901de03b8782839701dc0e5475d80ee1d72384c0770e111e5e03b87968dab1b6436981148be3171436d8197033e1b542f88909116126063578e5c88ff1cfc23f41d3834a074a4bfd25b22c20b5c90047f38fe60aa46b0497d8a6e123c28e4827834a004400145718a761b5c2e2855f0a39145e2b8870d104d0ade6ea851700360ada413c70b104d1d1e2de8ccc882f1d1c20b43b9877224724bdd02b1f36401a4bcd6cb262d257ea7582aa800b0fa400248e183de20c244ec4132ced21962fe82b0908f238444e4005a7160154002479b8f36417a28fc7370a3e211a1acc6e100220d622a7c29b055509ee5be827b04fa42f2194c5ed0555070608894a910ca0ca40e08c0b15b60264b1942d985b2153c0ed82d50075153e16b854e8e930d2c17090d704ee41522f6c5ed0e9106562f28d0880d701ac0ca417980d605e2405c06b101525660358ebc812301ac048466180d619821acc06b06b121ee035887a8cdb01ac336431b80d60c6a492c06b1689056e035815a8d6f01ac35b433980d60ce2047c06b011d000e03580028be301ac2f841a380d6068a0bfc06b02fd24760358a288a7301ac29c45ab80d616aa48bc06b1351244e0358912921701ac4fc419980d606622d4c06b0b51161e0358586820301ac08048cd80d62332045c06b011520860358820920f01ac4c046b380d61aca478c06b1249236603589068cc701ac33148b780d62362458c06b11e1224e0358892913b01ac44e489580d622da02fc06b00bd21d6035887489df01ac277455f80d6157a143c06b050d13d603584f489bb01ac26e44d980d6136226ac06b09a912ee03584ba891f01ac247444d80d61132224c06b0891107e035841e83d301ac0f446cf80d61b3a0f3c06b03cd03e603580f8822b01ac08a40ef80d603ba287c1670a1d209ea68842123cd0e0603582a9016a4c5c1c089ae903f0b3c16d90ec8f930b740ed40cd819a046a390c2692bdd1a6634c858301d51c0610487008de71994a6846c782561cf423488648d17282c504401b80d614d4347868d0af2137400d8912853f53ac1b7829e85770aeca4688948c83440c15ccff9006e0ae4886936b0c82430c12b910b04a24344a6690f28c830ae4886852b0c82442c7c487f725c61a2a349c5fd12bd1a2e88482b9221a43cc2fe97208c8343cc458825506ae43421d2c2791dcd0d86750888c85733fe488183a52216149487982b906c222c4aae42b984a243cc15c90d082f705ecaa343a78c820e9a1d2d10304aa095c86890c30a663fe40298223116243ca1b0d0c3074a0d8486843a59ff20e9406f9056874b430ca9385630fee4b8c3fa92ef0a660e1c3e390d90d160284ad18543220a018c1eb91070f620f9c1da83a48d1743641eb910708bb101c3d843619ff23e241c387f525de4b745d395352e4e0a1420380df20ae0f5ca7791070f6243621afc31318010d76855917504fa4a52198c04507c90b3637986c684a7075c198423d8cfa076a112c7c9121506162fe8a3882bf) (ReplayFast.packedGroup 6 0x186a0cbc55d200d03be0cb819f01dd1286021887c807f010401f94d48917129c28b44898a16140c19d447f8e6e1cc46ac427b84f62df4865827721c11176a15849088531c2c27540a381461b2c0cc4427822a0ccc26c41d585ba075220cc44d0abe0ec21f1c88d117e12021e7c81b0972181ca3185350b9e2f7427383cb83a20e96155825509290cee03f858e860f01fc1554181aa561e840058428805343d47fb833b21fa1494183802920aa037c1d24029867643f4292818121fe3fdc43f87f525de4b74183802907960f5c1d290d708ba43e21d2c25104ea433a183c307054600a42f9818121fe0cec87e90c1074a4154a9387f525ba0f2c879825907b22a545a4890b0dc223947da430794824304014833b21fa14947fb95272b7a43dc2f990f304b2018ca5295470556086c1d29055067643f40c090ff079e0d4437083d7060d0f2e7fb94ef0f8e0a14a9a90ce874b060487f8ff7067643f401485f307560274a5290d7219e55b487980931af60c1e18390f8830300a42fe83ca805300a482a83a503020f2e87e833b84ae4304879833b1fed0e967fb802920aa0f2c86b87c70066433c0118a4d0b46021c51b821d074a43f412b8621218201641eb833b0f5a52941b09511112612221e5c02920aa0f8c8608043083209e487f90f307b23fdc19d90fd10c61fdc971856f0cea0f2c222441987c63e6c86043e39fee095c87e8037174e094486743ab80f214cc13b861680533fdc01490fd0756430419d90f2875700a412b90fc8053381c7fb852501be258413787f725c61ffc3b4856f2b1a5574004804f00a211b401481f90eb2062403b4181a1fe060487a85fd04a2433c1d2ca41174d060687a85fd0a42158c86095270ffe1fe43d19327074a435c7fb83e303010e2636b811482af048405a85010a16055a19dc3ab21ae088419d838921fd0cee87a83ab067608847cd94a516921d221d5c07f0676088487a8037075643fc29a8bdd0dca24a4a52832f05b10eae11090f526d609cc3ff90550f46060219dc07f067635ec20c433ba1ae43d419d905504ee3e6a19dd0d721ea00dc19d858d056e43fc13c83aa8677088464b833a88330954867822121ea0cec04e90548797325c37086030c12236219dd0f52182010c87f83ab04f2435c1f183cb06750f8e860852b10fe1fdc971804321fa09642fe8839056215bc28185130d7619d4328433ba1fe43d402183ab04f2435c0438a370a6e0cec36a85550c3a27fa19dc33b03ce14dc0b443cba1ea14ac0d5887f0ffe1e8c3d78181a18243d47e994a504f2060486b43ab87564304ab88fd2875714ac12b90fd1f121fdc971825704a243f40c290ce87134304a2e90f48303223416c8137865e3a44043892d0a260eac1659557123a005c09b887503010c1e11081b503b614c444682d9060e037c82a838921fe17f416190d7065e24b4a9782e905261bc4867438981be2d2482a43399e960fa43e98802860f08840da83b7111a0b6419c90ff060e0f9c1fe87c521ae02042cd870721e90ce601a8221111a0b640ed85fd05760b0c37f905521ae29b48674307844206d401a800521ee08842b181b521ea5c9c8678301876a5c5a161c59b04f20e22125d46f06a1080e01e803700863f920dac1b502c62b2a0dad0071e3a3fca0d9c0df0a5a2de43ad87a10012395a0d8c31719dd05ce1838b168187030c32584c302e6172c2e285cd036202d415588c3046a15e42c681e90bde54420d8c1730b9a1714061864b0362230ca3383388363030cb47821b043e25c42c6830882e7132c061864b0e7e12ac0b980ad28ce06c45c383e08363030c265864b08fd05ce05a847e81872cbc26580c3015e029c05680b50d9605cc0d8870d0e3a526c9d4801305fa09543068a94836302bc05380ad02e6132c3eb89b704aa2a541fc897882e702d42e58909152a1f5a061cb2f018605cc48485c50b9a087c05a967f125d05ce26583e481872cbc26595ff07962cbc0618ad70986132c0d883450cd20aac54a82ff002605cc46685ef0f0623220b9ce8f07c62bc2061c1b3165e06c406195ff0f81030e0b98025002a3b34aff834509960c04a118013059618ac25082ab0406030c27788f283672cbc76695ff0362132c0d981b50546092ca3382c3060225d426588830be20cc2161cb2f036a080c76695ff03ae0b0a125d67f060506d659781b309960aac54a94230bea1f5a0d9cecd0362132c03f81b306061f5c76b804904b106ce03f95ff0996094412581b303ae073c16141b38b961d04aff83010026150442e41b1899600440d992cb036a3b34181811b099605cca8281b1152906cea4d81b301e906c605a87410b961bb4b66949b0d5606c44d7824b05fd066e0cd80a901461b2c43a4249849203da1e7c907026e265a1e5c5cb130601fc32f432b8a02140c2c042cd8e5a0cac44282cd0d062264381968886571cb4438889706550f0609080b50b4e155c20c438f8b9a1714423437398de2c9c0b38bac86bf07ec720433597da0be61af8b1a857f1c5433286b6853b0ffc0ef846284630aa405a88fa84131e7c27d931e838300d4b51416385b61f22065c2090d39004e00986e311ca59a419780cb03821b5433881628383032c3278623043e109a0b1c71d05f600cc1558c4b0c76033e06789c281971b8c4729669057e193c00986e1043e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c368844d088600442e289ae880310040f344438c2e079e0f382a9120a26320f3c601055214d4b6782a310ae079c4eb802308fa2d1c31f8afb039a0764a158a2d2d0e09540ad94b7144e110a23ec2a90a6a163412b847d1226206c3a5447d8e1a502430082a90b1a215c0f389d7101e13a412a812101ae0eb423e844108b618e2274c601055216344eb8ae9025a24140118837018a0484154815b04aa59fc28d82fd057d079e2cf851303ce533a23ed1b524ca45b423e9036896b155c15d441d8aaa0aea112cd1f063233820f6c121136103ce26285c5293503a60908b2e80fb0484154890e805b30140168c2b01e61cd40748b2500fa308c18c96eb14923042079c501185d00b6a318c3101e630bc25e96e9005a301425481ed185103ce602946318621cac03e8c2301d22c94235812b00ae0c6431880f3044907b639880e9164a07b45ad87e910d61fbc3f2878b02ce127428c9677031e18c4209810b08390fae25a941481d321b407441758d162742074c15d023e0484615810b180a00b4a4f87ef0f165a5c614862b055501f603e8b2502422a9c0748c2b284e00b40f794e7091630c46148167093a301439884b707d604d631880f382160c12074c4df00fa2c9409a812102ea03cc5ae407d81d201f460883bb105101f603e8175018903a6a13807d805a07b403e8c31180a03a45fe830d09d230ac328864e89d3127c2744651a5561fbc3f2894d093a50b4a14809509d216c41db83e1185503a603e8c31005a301495587ef0fca04fc3288c2f0de603a2328c07d186200b460292ab0fde21340dd83191856122c98481e51851193e2458c2881d34c2444e8c2880fb2fc4a318c2b005a04440a18c05062613a424b849b18521ab43438421068e1244ab78641039a076403e83c501d220a2315d417105113a6274862b184630442338afd185d18ae27484df02ea14044e68121026a3044079c829072203cca08450195fa3042246c31706950b6616c848d05ba1402312c4972e31032e9bc8a6901951886955957f285118762568d24867b0cf40d5885c8ae7192c98b857312f114e629c83028c370f241ef4339a05248a48e392310672489a284c1d50f1d0cae284832a8463179411842b78c0e0ada2b8c0150ae1169e1a285a68c33004c70043f9850e0fe20e0c043038110960e68728811f076404740218056109200fc01f004101f6022807c83c3073c0f046178dc21002306c4df0c49109e0ea8aa284cf173449241f383e6099a047c1cd011d027e04f88de85f71ddc17d84268a030b4c16f90be891b076c01d82d105b1099605a9511078a2064306850107ba185c38b8fdd091a02fc1324617878a4b3c4ab81d9108518361e283690f6628ec35a96d907b517d618c800488bb108422e455b8ee2459228bc55b03aa145c83945f1876e02541f0c4b907c10fb642689c70fca1e2c0f6969702ce50a40a383ed039516be04186408b4f309415483f91279163e04c82808b170534014458786ea250c0a5827a8b034d5c62545779fd6402413e903c8ae3009404386268adb279c5c7831516810ae616d82b88abb0b7c16e90ca8a7f558c4f38b3d062a2e2a29cd3af0cd620da185c539194e31941858cf68a732cc4419447f96b6502c23f453196220c4c5e1451785a6418211ac577016a0f941ee85a1135618042c34203840637fc805803120cd045639f8235022913be4d289ca813b02744bf44d984420ddc81484d9026e408416a802909d7375c090887a89b3529481544d3822a4e1c29c8694897f199c3eb42bf918a057c201956682df1cfc9ca82bf02de5bf225bc731183e27f2228c35327a90e260e8971086f322fc34b856c85970b2ca6d436d8c82599c16d82d122850b2e3ff87690ce50b0e368838884c7009413182ca857714d419d426d8b1a0c72086c62f088e2f0204ec1d51a6d0016002902c80df5b14a884005813a0014929806f04ae457c91d8533057609548d5810d000a494c03f923b00de0f5c926827510fe035c3fa880125de186413692472a22566ca1380be85770014929825713310276002925304aa46ac04e806f04ae457c91d8999021b5c9c4ca837901ae48b46eb81370e450276002925304aa46ac2c683cf04ae457c04e800524a601bc12b915f247614cc1b6860707ae493412a91ab00a600d410894a52e4e21fc11187f502864b74977826d15d60aeca7791cf010248b43a6887b021a00a215dc28504761144464426da49a0f9c1fe87b1096d027691d80d72e4d01be002925304aa46ac037915f212a027491d406f800a095c9294005800a4954a58806f235609448af82bb212a12fc92682c3239e021c149922d04da0cbc48092471e964bac6be44bf8c3e0de44cc40058ac60ed425f909501be00c42b1806f235609448af852709a6473c30f882d249a001491692470f8a2402269c817212912fe2b1806f235609448af8527076a48ec01a87c7239e3e243fa87ff0fee2004977876925c6364c923971707ce1ec41eb924c80df12fc269925509b24d14037923b174e3e2420387f525ba4bbca9a87b1050a12dea7791ce80df014c03787690ffe12da26cc05309b112fe9268053097e0f5c26cd0950062037c03787690ffe09bc91d44bf8a9612fc92a44d58062148444744d38a9612fe6af885f0ffa12de7c4923a89571e5c9e4419f940e) (ReplayFast.packedGroup 6 0x9c00180150642095406c86310ac601740028549013e52dc26294a7015a02ac237801901d610f200cc0190056049400e409f80ba0014001802727da0c8406c85dd0006006c06283ad098a529c2ab80e701ca056c4d78c8b02010176001801b004e0a8c29b832104aa03640618b2f0af6297426294a700ba039c072815b0c3a040202ec3ad294e0ea41ed815b01ee0dbc21e86190a01009e001801500fe0c8406c801b28c6027c1ed80a50af60eb408483c7191616b42d281690186057c013820d0b02270c02e85d1020105a604f801b07b604241e380a5075a0e140019463002a01fc19080d90c62158c0028549033e2bac464816915e6352c23684e92b9505a6002836b016a067c57588c9029a1814014865306621bd2084c0a50af6000c05a89ae814b02d419085370676155c244809f0006518c00d80d91362001466a81090bb5027e2628002804f02d4190807f04aa0364a5b810902bd007647488fd122a147c47a4003803a0d44001401d80060c8429b801d035606940b4401d8036138a001c01d004e02b4013801d002a01fc1908537013e114400883ad072a000c052410980fe0c8429b8109075a1224afb85bd053904262ab83910675029600880af098e0fec404802f19d204240ba409f804e509c03f9511004e00740088015064214dc1d68003098e05a2013c02700220c8406c853704aa38045f08572804f152412a801d04ae03649129157234e0d5c2378442803b006c03f8321143a1d2c00e83df002a0c845f088f1130e26ea00ec07f0642114200ac015075a036400e83211361007600a83ad003a509ca31801501b201fc19085370c62158c19d8555004e18945848b5316d2027c0f88605199a19645b04027886e009a04fcb0916ce2d8c5a98b6b03e2027c19f8288813f24d45b18b5316d6062c25b4027803a12e406c85ab0879007600e800501b2005401383210a6e0eb42448cd500360c6c21985da803b3dec00ac025002a0c8429b85570676006c00e861b013e02941834125829a0494014401d864201fc12b801b003a0364318856309ae29742d482a310360afc00281eb0c2e18320f5c027004a005431580a50dee07ac31f83f516ae30b231fcb5717f5147e32d851e8c57300c30bc0a516ad16a6190807f003a135c52e801b01b218c42b1815f000a185c575819f11920dac23686050cb616a230bc753143916ae0128015087231d409245a9997a32dc2038ac68ad31394273870d2cc9134e06c899b064301fc269832101b210e42b4801110f62e022b4c57900361a3434786990b520f6a269c3210d1e134c21c84e489a716342699510864316ac12b83210ad2006c2c68625116a14b412a868d01b2185c06b862b2646236c05280ab0fae0c22315c9331159185e05a83210af216343468537060e185c2159511097a0d4422145ab8af21a34347821d0b561a62190c5790b1a1a3406c85370ac60c8431582a309be58845b384df12062cb45a983cb0bb239dc3e688788c570c8426f858d01b21f2a269c2ab0af21a34347842b0bde134a1e5c7d103d10c862c680d906422d9425e87af2dd10c86315832101ae18fc2d583cb297118fe00885790d1a1a3c34c43218c7e15e412a868d01b214dc3218b890641190e31f82550b1a03643218321ab560c82321c5ab0a6e20144b881d729161a6a31fc58d01b21524ad584bd16ce29f420380df16be518c74d89348c57163406c8b648c4b15242c5800481b3095c0ae80d90036047c0908a4a81b3036412a81210a6e057453480330c4a544423885790036048405a83df078e0932312c4392e31036609080b50a6e03642bd8a69003601fc0ae84390c8e26bc4ff83a487eb196c30240d982ba047c1a885370b1a38049bc857b003601fc09080b501b2125c5f086250e9623c41d683e507b60fd404487788c4b163429b8e010c4a03660ae80d90872269206cc15d04aa006c0a18439207246dc94780d922dd185e321800703d118164408e471be917d652787a713d5176e66a874707b6309c1f2459f95d627bc302819f02220c5c014442983b2074421484908ae7291459741418282338201fc03f218915262a4902b0036095c80384d91f35152600d825720563fa4818851984e6401a0d1c19903461bba26ec7d10da9116643b869510a604549d441bd8efe208c442818f89d250d402a81bc821f1a8c39881f702ce1274310894d035e043c0c741bd8e620d54b7f845900ae196429195a30a9218cc42c92e310021e540de88670bb61c2223cc93708f211b423e942d1a2111e65b5942d16c506be310967708f250b2066c0d1019a06ba22dd4ed2a210e662a58abe85871db465742b784ca113a122c6ab0d521ea4453416f8986192c39f82b72a22132c4c082ab2db617bca758247048a09540b742b7816a13242e5857283270c4c0c984e128e503ce3a7925e81d70eb422d8398803703cc15b807f01e6006c228868f0d1a137400885790a6e03aa00dc07f06b21b84008801a81e701fc2c681e7121a0aac05a879100fe16340f38c97121a1b5c05a857b058603cc4be4501836e4b94a5b89be830314b40a681812d410ace24c82b280cf0254033410f821e4b844d344e983ee1be46fa447d9a3a11b42fa8ce482bf2b24ab3840702bd11361cb827d1625110e45988ae83cf079c1da44019d4225d20f3c1e70802)) (q (ReplayFast.packedGroup 6 0x9440c29241211a40ac8d484d5247d0c86198924081fb03f4158c3510432031207ed5b7098a100426286e1024203f213ac2512cfe04840f882f5064107c609089ac830b290c19881f10fee4b8c13a902f030a405213aca43066207c43fb92e30552035c01b963504ea557400491ad20ea1d642fe8961081e0ac42b784df08da0f9caeb83b52d190cc606b903104ea46ba01ec03d02810c861da89b08637004c17e40318a4200c42fd4317871628d20a0c5fd174d04fe84b835b00462ab2035c12100d611ba09dc7c105e9023e0908033027d021e54984091799016e1ed83e501121114493843b066200bc1ca883480b3021c047805b25220f6494683b500b1021e09d808722e1016e09d805b24d104ee128813b252240ec93481411d42429a0a0d1b900a6037cac687690ffe133a09dd2692462094481d852b011e46e40298e6f0446429c0a585ae80b745c47cd805b2949023e934808f207646e4029803701ae2552047d03b02824a0c18b831b24d2023c948802323c2166c040870702750c6e1f383e92e2e49da18bc14103ce4a44047903a828349a4128861f22e240ec8f083ab1f36429c4b383d7252104ee1289170811f035c934963500aa49dc004852b10fe1fd497792830b260efc1f3830080b30254019808f00b25b62047c033214e0f5c941849724620aac1fe845b011e0fa40a0927702f609ac1d0408f99b25ba40bd4059a46200cc008805908b60aaa02cc033290a539c15581d100b217b41c789b080b7016c4b34087a14e48c493485332076037caae8151250d016eb30808722e20c5c0229231059e0b7490692931106023c966813b10ea4e7c38f83f92782016c25f8be0862f45c432082db24610c3e48d84cb13050b0e0028943163d0a9e01984c507010a7e019945e84c7239c1ef425f892e0e8c0ca8a22844f01ecb29413d827a29f2100c119048626c49fc93af0e3a19ac1318701044d06fe03d89b1024204fe0bd84df0f3a2b3a097c11900f6137c4d8812127f219ac12193af026608041dc80d3089101ee4cf81bf027e1ef408c89b102ae04cc097807f00f60aa40bd83a312c6338c66d8cdf0bca255c5bb943b08ce187c9a38109078a2efc9a78cdc837f0aa40bd8ace827f13b44d8412f9362046409f807f00f60aa47f087bd02f6338c5678cdf0ea2179448d8ce5268e2efc09781bf19ba4d3c33f88e0837f29a49eb412f855204ba0bdc9b1024205ec0df839f062a20920ebd2f90dd506fe03f89b1023204cc9a3807b2d9604840bd899f03ae346ca6f8bcf16e2179428781be83af26c408c8133268e01ecb65812102f60c541b3850d0bca28ec1b941bf947634520bdc86d136104f65b3840716bd04be4608c00819b01ec99687508067181c03d8033076501ee03d82a90f0e04bc00280b50b862224a6f82a705861724304860302f60e8c4a081be80f704bc2e587870c0600cc67383ff053e0f141eb83d3055202d4066844f16ee25bc03d412f8b920aa405a87870b8622243048603006604f41ff81df025e136c66a413d861e04f41eb85cb05521e1c4ed80b50b862224a6f80330c0618242e488210c0e17cc2d88cd52c960a945bb874712760dac1b78f3308f2126412f8ade827b1e1c15480b50b862224a6f80330c1217242e585b1061e33543a384db06d611e40eb81cf03be04f424b844f260a1b3c05383dc861f172c2e482a9016a1e1c2e188890c12180c22a817b16ee0d441b388d90b390a9e154830f074507be0f781fb177d09be2888ae4817302dc05c8c3c82f7055c46e4033a8ea05ec9ca803282f700cc2e4817a84bf080c0b4896d01be425c44f908e82f715843018609054a05ea0b4cfe9203209dc8034149957a23dc016413195822aec24c8ab8814340140509151229a04c401d914104aa4494165914482630284001915081434514a58814901421b848a140a182921aec8a0803b0cfa04c405090be829352c48a08149007619f48a2825f07a60f64830826f0fee4b8c309912502d20a9a12fc149228a00ec12f914e814300ec29191410cfa02842b1837b0fee4b8c309912504be453c1e9843509721d7c34b83f1073d097e8a0852306f61fec417867d04be4532153d529228d097e270847502a240120a4c0a1228214ec0a4906107ae0f645ee91452292453c897825f0aa2452c21b90bf085a4534340814f054d097e97788aa8293097c85f8439029214ec05085a10b9d097e802914101be052c03987690ffe3e248a240a181424184304860322824514292826f0fee4b8c2f9856f0ad619f42a1803b091e097a050c6090c0617cc1eb83d9228a45248a7899d0fea4bbc8028033006e1f1c050912f0a86154412f84bb229508b62f9822d2afa28642f04289936a3172138ccd5000907c61bf887f1fd107ae12d828083c715e434b41dd82c2000c5f941b19116199c00194e8835715542a988cd2db105a6b8b83fd120104960418121008e08645de806b2b85042604a80df06e90406272838909cd03de18a8b7481d706c42ba40d9a9de277a052c51522c9027e16d82cf21dd01762938fad03b900ae39f8458804f168c4448bdc803b16b424a4019a29a0b4c8ca401593aa078c18b85308007000c00a8537064201fc06c802705464fb400c825709120cec1ac86b30aae09c400e8b2f2c9617d4269401d800a25944c240198036) (q (ReplayFast.packedGroup 6 0x40a481b90090d8202ce1289016814f050c2908a8c80f7497c16b920480d30e5c2268260809729f42358ada80432ddc15280b3014e01ec03f8033055217cc03481390fd61fbc3f387e90f9e22143b987bb10d602dcb658963009604bc0a181f7249e02ec05e80cd028e036c05c8021031e038c0b6418f838e03742834021a49e050c019802082db072414884cd0e06195c32a85b90b660a3c2b5897712e502e60a180cd0c6e07dc05c816d01c60a3ca49870319fe085c1af40e38c6e096c7da82ad05c60b9413c827705e20534071416d8eca30fa05ec0bd016d04be025803300fe5b2c15480b3014e01ec09c87e70f76493c0978aab1542051c57287410b4e4cb43ba961f15b1051e56f8ab30c6e1344ada820f15b504be927804b00fe00ccb6580b3014e01ec09780bb16ca10145af85e51fba246c5b19675019904be2f98a1908a902f6019807f0be62864187404b816617cc50c804b069202f422a8b68817b02cc019804b1a460aa4571807f12c6029c03d81390fde21340a1924f29be346c1f58d15056600865668cd50426008411840b780d201fc01996cb12c60d4448d85e3054d01a6059807b006601a44b2812f0f4e57f412d82a90166029c03d81390fce1eec03f803300b217cc8ab82592052149c01a8233016e310c619891b17c20af462240b785160a3405b80bd0a8a08a209cc36506c607ec571406980fe02cc053807b05522a846098be503f637d405b87e70f76096403480330be648cc8e3859513124892097c0b300f600cc2f9812f2116455c9198a77238d04be1b780b300f600cc2f9908b22ae48cc3e1922881b7029c1548aa10e6202cc03d807f006612cc3f7884d2d96493c5508c0f130a1fcc1598fdd18190336691847d16d5031e0fe81ef284e337a053c2a9159e0334053942703dd029e06682a5014e02cc06388f919c6339439582a9249e30045df8351118220c425c934319b9033605980c718ba339467182a9159e01ec03f803319be07f460083a32d96258c2f2825f14761a1466e96390d46008410993910462226c566878b14622efa053c0c719ca02cc0668cdf198a23e403f8033054a30ec600825d07de337425680a72d960652066c0c719ca331403f80331cf20a9466c8c3b18021ac49278bbe818f0aa43a0807f28c6033466f40b380fe00cc11640a785520e8a04bc211042a09fa03ec00304d500ae0158ae119c2025c06d8d19014e01f4059816f055604bc95987e70fb6101468080d30bde031c6658c25068a043c1fc8792818f031c68986a702da0cb412d8c4b1962530c639410f984a0d141fc86ee80fb00ac57080db1a32338439e80c71a2601f401580a702de043c670817b0009043e04b80db2a9e0abc5b340a781b6346467081ff012e031c6898d210932029ca17942c814f036c68c80c71a26348424c802b19c2286404a8a65014e02bc9d1951108aa2d9c234954f1a161b0c3328139073a118a059c02b15c2036c68c8ce10e7a031c689807d979a30840b389ed005900ae670809701b634640638a1902422d9c0878c21016634849d1807d0c9600aa087ca190189025e2628d21012e04845b38ce1098e02ca04bc0db1a322b840fe84c51a421cbc24b80c71a26131c5e6816719c229944f68621012e50b425b85930a52101499992df077d036e06d8ce1284e02cc4368b6681b7518c69040c7818e043c06d8d20821f518c06340db90da036c063848b1a1621bc68f872b16ce07d450b8a1b19c2089c88a87eb0fe206f2063ca1901b6035c063951081b72b84670810f1a424fb406d410f95c204845b38a19018a02ca06dcce11a3228640628c73179a04845b381f90e7a2d6c3f7878b0fd61dfc35684af03261b1c04a845d1a15031e06b84ad06d20f14a208265103255bc356855f0842075a059c1f70e622d6c3f7878b0fd61dfc5e680b3018e34640c98c72818f02cc35d8a6503ee1cc45ad87eb110a208c3bf87f1142e286c24584a71a165ba40c740b383ee1cc45ad87ef0fca2f3404a80db0166344ca1481af076e16c41f040b381b602540fb873116b6043c68080b315c2037c063886f1a3d031e179848b1a1502ce254847709be1f9c3dd87ef10221fac41180d70416031c4fb8411016610a46208d1f1026104c2ef94930d12200497784572a6e1d8c1f940db812a07dc3988b5b0fd221ac3f7884d179a34640dd89c71a3e11a4685814701b6344c379810f2cfe54420a3c1f70e622d6c3f7884d179a271c2348d0b0376347c04a835501322b84087967f1a021bcc1f68d12821f07dc3988b5b0fde1f944268bcd028e0254087809915c259fc8ea8d190376271c68f84691a161bcc5b7889d1a25051e0fb87310d762d6c3f7878b179a299474d8d19093e4fcc25694151995043e1f381f70e622d6c3f787e5179a043c68c840b1d36204c68992ef28523e0c0d7410f83ee1cc45ad87e910d61fbc4268bcd0376271c68f84691a16199406d8d13078a53442108c1c81b721344e387e50f1607dc1aa81672d2e043c0a380db0395063e68f8225031d0cfe001825885630a8caa34219a24e39bc8ac40fd824203f443d951f15f20ac207ec257043203f40c280e906372bf4181c12106110866128830301ca086402380a3068e094c3e08874860759fc18182b104a20c6a181d67f056203f41288b5106050cee9c38fb4830b) (ReplayFast.packedGroup 6 0x3a60088aba81cf004453a402f804600ba072c0111535038e0088a7281b7004453c40d98046147206bc01114fd03360088a8a8193004456740c580222b92060c01114f902f60088aa08173004456e40b580222b62056c01115bd02ae0088abc8153004457140a380222a3a04dc011150902460088a80811700445444079802229c203bc011152d01ae0088a9280bf004453d405580222ae2027c0111505008e00880b480371214ae440118046006c40d8121055219a429f8403002215d402680f709e501362ba831301d5004600d802303da0484597801128ce0d1c0278585009a087410d821f04a61ae2026c05f009a19ac4c5404f8022519c1a38351003604840118b2f01fa07b452a81e72d1e09640268503164101363e080650546017c28992bf125d008e00d831b0f0a031401187850f820904008801b10360d4402a801304d9008e3c287c10022519c12087850cce0d441a3873f09ba0b04239831d0bce1ea2008c04d009e0134011801b103601540f686670afa00442c1857903d20f2cafd404d8046013400d81210bee2cba02fc0c902e9013600d81210606163459740238036008c026805f0b1a0c0a02fc02303e2006a026c02301d2006a011c0230022006c154804d03ce5b644eb81ed00be0aa457486010259017e04d84c10259013601182a30192004400d8121009e07b43338ecd00be013419a809b0f82094409682410122211202fc01b03da199c00882551315013e01180c900220ed42c287c102ea144c12a8a568047006c40d8023009e0ed402ac121055227c2027c81b00220484154825704aa2974001813b0cd214fc20181b9145615d2026c6670022262a011c01b103604841548a59057e16341da8a588037008c00d804d009e0f64090887b0889008e00d804f00be01340118011244a455ca528361257a01140ad806b0589006e026804f07b2025402f81e70b62206c09082a90c62006cb478259054600ac02a807707ae1b84b2c80ad069a5a344768b0d13b2504c39d82371382344203bc04d00365a3c02f82590546015403b837101ae489445c804880ef017c06b9159200e458cb4a915a80ab14ec0f39717120215843118316809f50acb3f804d03ce206c154804f12b216ec062404f8242206c58682a300be013401181e70b620aa406b802b009e1624600897b17ca176443c845f0b8d013e026802300be146c15481e7103600ac0908b0d054650ac06b896d02d201e42999727294a549cac8955d0fea013c028805506a21ae44fa92ef017a1aec37086db02220d2c3a480fb00ee41ec83a908f05f65c5c2ac83e70f62424203bc04d0046017c0b4896d0756468475591d104aa062409f80c100ed01e6026802300be05a44b6812110362c3406b8e4520c644c403c835113ea1aec370916122ce1c6c0c581890a5e5644aae8219009e014403b82550182458a02fc0d701fa094412b91a700b248944a48048809b017c12b805f0156035c045804d24824564815817d05460954001952f2352489419789bd2d550136055805f0116039406b80e704aa000c0ee8331014602a4b1a8947009a449c8d8838d109e00a2054c4d9200d028e1bb894709e1022e02f897b01163e6c8b2894704aa449a045c0d722b209540ee870480bf0aa4054805f005a156c7cd86e880bf02ac054825917e6035c05c805f06ee05f4ac880550e320ac41da80d72b22013c026825904660a8cb4782a910360484015855b011621ec05180bd97962ea40788bbe8117048406b955d017a529202fc0e501ce0a8c12c968f084a20e4045805f0a161f0412740b981ca039c151896525762d3ca978085054609641d78611165502a605480b7876a0212054c0a904a202dc9208a43064102de2fe80b9247d02ae0558185016d02e64a391ac816f0a8c5ab80ab055200b405c855b1f364902055c25704aa000c0b08321016e252c4a7894712a2449a048c0ab01ce024205ec11110f600a205dc0f322cd02a681785fd2061028e07280a90336028c45440b9855200b43b885fd212e06cc81740b792f616240d98218814b0794230407d80fa105a04fc8d5013e0292059d3310925026e2f385eb13d1021e562840719550216010802a80930124811809b00b240a4042864105a203b481a8525114240da042c0852012095c0248085201201641288dc3040d01260429009010e0124059809b00b217f4a57903c816702148048257010a4024043805904a2405c2a59035112204947f5408781360164043903d206a0e1c0429009028202ca043c09b010a402404390291d4209d2043c09b076a40d41c3809b00b2021c81a808520120e6405940878136016481a8525070e021480483830ff6210481480330c8219d433e903f19023a844f186bb050e3fac81c93ad010e129204dc08504ae4022042d029010a02dc47f9034810b02140089035013640f401985a32052529416e82cf057240fc81192cd0a7610e431183a7000e036204dd0350086021402c82210b6217f4349936b202e1ffc3fb87f905261e8c9719327017215dc3d3859101361aec8148a61090e19d45f0903e81733e6c81a408580b2088480d90350086021481e895b0bfa165408b40858442004401990291f3652942f482dd059e0ae481f9023008a4b3441d890b00d62bec04240b7800640fa053c52106fe1fdc9718273014e)))) (q (q (ReplayFast.packedGroup 6 0xeb41c8971e803303440768081004e14d400b800700664af416c81ab0032027426283d903522f741a781e903b24de413a819f032204fc129848d03790066003801701020b6495e802701a203b400c807390f6069409d808e8033006424b8033257a06ac29a82350a2e0f7412a85a10406036405089bd032e037c1be87ff0876108c3b4819300e502860ea8aaf01420544169891123010346013803301de107425a85352bee001c04080ed002e05b411e81f9053a3dec0688215003103be019801710a621dc08a89d7004e14d400b81e301b21684019885310ee04545ee8007010204947da83fd257a08c2076c3cf004d020612b8026803300640024027804e055a00cc5090031009e1da802704b220b412180808167023c0ae408184b208cc00b8697000e00cc015811901024af416c8197011e21ec0b580df0a2d023e9bc811f0d71020634b8119090231740768c5303f6598c3f587d526c62ccc9bc815d023e1ae445f4027802e00ccadb802704a218ec57c88bc804f0ed400b8033060a05b2012c0030769005e00b80250b8a1b4436b841903d9009600b8287004a15fc03a8dc304421b8401985b10c82110c1448b0916360304015873b052d009601980170da21b5c29d85c502f208740128033024a26c40478200804b00cc00b86d10dae05e43708007004e009436f8125125624a401986d10dae05e42e286e1050e14ec30a83d708de02fc19c817f14220862013c5c5276620b49ce4025800e005c37086d10dae14ec019836d0b8a05e40a2800706da0874240864100b21a048b68c3924c9005e019890d000600cc09283b5270e001c29d803317ba3ed402c85cf0b22275cb6c81b310de19d400b80250afe4de40ae946f016610e422784ee804b012414583092452471c040922509fa3e242a587f5234e4bbcad39716802f001c019890d04ee25c2003c033004a14f4a578017004e188cb2d8125000e093c2d185c515e2199c6404027804a52bc00b95b704a200cc077802713ae52dc19140ef804a56dc57c40278066275c2da402581de0094164965b036e00cc4eb84c5087500960838157048e03ec0778d3d02ba009400b81b700660a6c01385130a0a275c20f81d7044e1d0c5978270804f041c0ab8247004e17342e280d8804f03bc1638157020e0a6448b8255020603ec0198027040a0d445a3853b06f1009e07782c702ae041c14c891705360094ab680fb01fe34f40ae81b702420a2c9ca84610f6e1c3438a94cf0d220664013415780660492083c2590006041a07ac81d02c6431a077c0f50066089409281ad01de05749bc943b02664d1c0ab87450a7219ac0e288d3068103be0198225296e04940c88207038a07944eb83490666131c4ee8123086206bc077947d025d0796262834525ca10ea0e2c34706a20b0435785cd0b8a079436d81c501b103d607a84b904ee15a207ac0f5004e06b6001827881eb0f5c1ec8033024a0894452833f0e4d009e01980f50d2e078c43b853504aa08440eb8027035a0bd40ef824c835b00cc07a81e30422275c0db9471088103d607a85a3278200cc092882d0a6a08f207ac03301ea06b49648125044a229412c827119aa198c54c41ad81ea00cc09282130a6a095433195f705420b140d64213836e03d40198259045a084ca5089d728e2131c21f4213806652fc16384f513ae1b6c5b640f5806603d44eb84c50c5a10ea07ac2130066049407a96d9057609641f1822528e103d62e684c515a2001c07a8af0842700ccaab866304b2086c1a3822506a208b413586af0db6084c468428b806653ac0b6427984b209de019822484eb00cc2e79601126109be3ce80c8847b11c40b641c18e4a22344b289a1034e04ea0aac23d0051021e14f860b076901de0fd8076807f12840e0803e80230044043410f80220552025c0110095016e008810e8047008c02d4131802204c2136c01104dd09ae00883288403008c100426780221f2a037c01100dd05260088148827b004409e40278046009a132c011056d0986008839e84bf00442cf4245804609120b7c01102dd0976011833c84a70044463415f8022057a127c023074d04560118114846b004411a410d80220432126c011074909060088306846f00441fc423180225b72116c0110a9d08a60088b5c82eb008c0ba4075802201d20bcc02302f1089e011884a844b004454a421f8022280a041c011010508760118660843700443244219804619b210bc0110dcd085601183248427008c133416b802205aa108c0231355083e008836a841b0044528411b8046046a105c0231489081e008871083fb004448c41f9802220920cfc011033d07de008841483e3004446041ef8046282a0f6c023135d07a6011834282ff008c0bf40bf802202fa0f3c01113dd0796011890883bb00442cc41d7804622520e4c0231091071e0088446837b004441441bb804609320dcc01108c906ce011838a835f008c3c0419b80461f7a0cac0112db5064e0088af2831f004456b418980461efa0c2c011159105b6008951082d30044649415b80461e220a3c023079904fe0088aea827700449cf413980461b32097c0230d9504b601186c88163004405840d580220352092c01105550486008820c822f004454341118022233a07ec011119503ce0088ac081e3004455840ed80222aca075c011156d) (q (ReplayFast.packedGroup 6 0x1f9c3ed84c900b6036ca00804f262a0ab498d81b880af509c0f3404d8cee13fa015c0650056015c026946302921cc488a80a480af0134055818b28c6052402b80a503f61fac41180af022a12a4b7484812baa4ab4245870b039a05acb038490815f1fa443587ef0fca1e2c398849d2615015e026946300ae21b45a04057815e013400380ab014a015c58184b9080e0f6c59a83b7078a188459c40af809a21b40bc40aba84e013202bc86d009b015c0928065005602ac026819f033253ac1fe96ed07260f1c0b58153090216340dd869680af04940158179033e0664a7583fd072a0f2402b40a5805602aa051cdc3067d01360b2802b8056013457e848080ab5bec20d832b03110136015848110de067a015c04d00560154075867510da039c0c7846b00090156015804d28c603cc33a886d091612e4032818f284e015427284e701461c340e780a4809b067c0cc83bb0056001c0cf81990c3a0154074804d1ad202bc24d8021034502be0158675041a03a49d18064809b00ac33a820d009a001c0cc861d0262015405784c7256102be07986a301d207cc0d1404d805603cc2db80e4805701340cc819f07760194204804d190e067c0cc812529d60ff41c28395079203b4015805782b60572026c04d025e013409c9463080e1ccc74d806503f6509c43684b9000e04041f28385004602543188057015e03b45d8894d191902be58188311681015e05781292c0a3212026c4b90272101c63c86752e32019459a804d08d6015c0958135077904e6a3184070272320c0329427175e019c2458c7a80cf001c4a680670c4104e615a812f9d3631bc0329463004e001ca138bad129a17c4310412998de31ec59c82b508d63212057c31506322ce2050d0c905be4672023c94305b609ea010c021025a52842658047000e3a3c9d480af15aa02240508125076a095457881c30c4e04a41634021898602840104041805205f404f89fb00822192096c4cb00b64e4a068c4c3000e51bc0c880c30585028600f8047800e138a00fc1250bde007c0508585025e0494069800701a215040e78251008e064c31d86a51849028609285ef038e0e4c09780a1076a07d49d082ed025904be11b8c251a7a064a096c1250bde071c1c9800704ba1c3406980d10272022400f80af025e04b40f0817483eb10ac09241c38142130c16c81988253144c21783d0824f03342db811681e3009c2db808480572cec073840902f1009e0138d1d005621b45b540c5850a0492015c02b19ca0c4c63b402b804e3474a138bd1018a021467283c30fde1e2c3f3800503ea305404c84071a0a04940938129038603c4015412986aa1d740b383fd078a345a093c127025204ac65a8d0f0ce2508a015c18d17a1009e013808480430084015401180420042077c02101dd07a6010826e803b008400e410f8042043a0f3c02104cd01be010806e827b008409e41e5804209920f1c02104c10766010825e82bf00840af402d804200b20ebc02108fd074e010853e838f008445841c5804208a20dec021044906ce010821e835f008410d41ad8042085a0d5c02106a5068e01081fc833f00840fc419b8042067a0ccc02103cd065e0108804832b00845a54193804206520b6c02102d904fe010813e824b008409241178042045a0c5c021176906160108b7282ff00845c240ab804202aa0bcc021167905ae0108c8882cb008464a415780422c3a0a4c021193505160108b7e828300845ac412180422e3208ac021192103560b1855d233d023604680d4810f192c043410d897a03de1a88048809b01342ba80f716a90086a3a8020820f48fc8b1925d04e6425a081c00501e3053401e402b80060ed40b640118056043c186801081270b840144039831600e43d2403da05600f40039030807b00f407880490126020c80385b109d60ddc7cd40f18a323fa201ec2510079024e04980f1007b095c01e40f184a2024e01485b12056401c4bd894f06ee012404982932a5e0cbc81082d52949024e803902b007a15240da94a4807b4054817902b04b200f40418a41028100f68158fe9205e00f480a4087800e03fcb77819b13c9019603280f1010e101c6324065810e3194078840918c6509c0438c6501e210246318c5f1d3631845d5946318d228f45f5401d80ca17bc069824318960ff441f8195003a024c4e2802f01b21614117882c81b30364160820a810f1e1c6318c5d01e210142048c5f010e319207fc64b0e7e0914afc40ef905a0492076c31909d1034600381a2818f07ec06340a1800e074a04ec0072d99016e003805a80ff01fc12640818a5a4cd4104941c80ef1c4c8644033838e18bc03b810c804f102406240178e6617fa003c0ed0066009c00c800707ae079c1fe8240800f006406880ed004e14d400b80070066064412a84810102027405083112ace10240c240a1a636092417f82fd0cd6077c0ba89c2813b02040768033004e034400b819104aa001c9d7830b02ca10244ae408181da009c00b825500320204002809d0142057408f80ef01d22fbc5d980991fd2418c83a8b7b0ea903be0688005013a02840ae811f14d2006400b819101da009c29a803301de102410683c10b460932077c019010200cc0a488ea8143006407680331676039c2048b3c813b034400c8017032212040768033028611b431c80e9192a) (ReplayFast.packedGroup 6 0x1754319863500b61e6496e85d3001a08fc8d7405b801618d431b804b010a19d402883c30fd21ed43f787730f1600cc06387330012016c02f825b0c7605b4a1381b280bf0a043d5827e80b702649ff822b0fba00d45a6404b8066002c33a8051010a032408880fd00b602b4a31802706ca1fb443980050096005c16685d70c6618d42e988130819012e1b287f128c6009c1aa80850e6619e42fc867b0e12006c136849709ca139cb8c870d039e5344025405b8012021401980c9001619d402892b3080602d431d825b0fd221ac3da8281282e015c05c8171004d00ce078803300af001c02b403381e21314078946302da016c0789463001619d402880090c760ff4a759417025a00cc05680b90a1e01aa019c08501e2518c09680332cc61fbc3c585ad000e10246888bcb02ce063408594a703ee120c57c839b03d9016e078946303d1013637d804c80a306fc1004045937a109c55a401d852a007409d401f8012028a00ec19d0c1e01841c6400b8016518c0788085003a007c02280a919c6031c0eb84070fd2340c0bd803d01be1ed40f581f4808b000c12b946301e2001c0158351049600ec02f8051009d007e00e800304ae002ca3180f1000e00248b99233009246ec94a80532b324a2200ec0090016518c0788007003a012402c91bb003e1494935401d8012096411080850016518c013872d01e2011400e80a919c6031c06f93fe803b00740054045824a137c01e820128c6043200ed463097a0d42005c1e3003a05bc00580f1000e0114001805b007600aa02dc16f0016047c02d805f800e03c48b285790b060024184917312e2065c1a48b8303be01fc06c405b800605bc005802701e2001c015804f00a2070416e929480a300ac00381a51706250c16e8068809f075403d4045803a078c0b7800b005d010616d8640803b078c00e800b000e0bba00ec02f03c6000c003801d01fe03c49199173252a23fc935401d90d2007201dc0d522ca024c92f402f8012096200fc125050a152c403401d83c6002412c80070006299c078835103ca4a3a008cdc30ec21da496e88611d4e184c17482eb177a00ea005c16d004e03c411080850012049406985ef0c76096c00581e908124b3c0ff8e1b0171002e04280270e5a03c466f80ad02b24452004c009000e002c1ef40099a7a0044003800304a203bc0088003001200749c385f704a206bc02d8fb4803b00ac008800304a200240de81af00b602cc43d8b2f013e03c435d80408013094409282930022001c4ad800317e620ac00e81430446259400581bd2aba002443f87f525de0ed408c808501fe03c420392852ab2478a00ec12505260944005896512b600741fe819b02a2293a00ec125052609444b28011000606f400583fd02be01f445d8308802309440088125052609540de8697000e25941da8118802300440d294ac80230044a3183508023049400583fd1a7a05b2005c251000e004430f800b003a436c862401d8016013c12a801d2542410c6f4917e803b187c00f9098801709545f98011007e187c1c1800b003a00bc03b401d8022007432087f725c61ffc3d1804f04aa2fcc01f911f1ffe432cadd822b2232035404f804500b5002e00e825517e6004401f83830ffe1df402783d5012a30e402f9011232e39c40a5955d04460a0c07080dd001601443dc8113030e072a02fc01d04aa2fcc027802f1872004401f83830ffe1da43be861f201e259c0a582f7110e088c8c291510002011402d80a0809f007412a8bf3002200fc1ea861f007a05f423d837d0fee4b8c40a89392b761c6418083e7009e391489891650ab616546af8a6108a6102c4a985450a8e1cac35f84e10955013e30f8011003a00fc12a802902fa0df43fb92e3007a2fcc49c95bb0e3201143ff87a312ca013c115802f013e016e00981bd06a201560d0896a808b018c14c83f7011900be12a801f8bfa02da00ec61f0022250c2c3837504f6057400f801d04aa042447185fd1bd241c2008c0110792001c30f802f215206b408d8a6e805f01140588125035a07d4017819d0b8203e2008c1ad0c3e34f400380110112011408d80b0802306f44a18119002201bc09e404f9f36213c05d402380560b6422089dd036e5ae40ec4021911a00aa00ec01d004605fc0278145005a01540ab81e7000e131c1ed802102421264351819b023a138c092814129d6112c413932e803b008c0f3819b024a00740ca405582fe007c04c850f0281013e011817f024a007c20294170309008e0118e9b09164ab41028085000e270c05f89b8804700b40a28023284e055a011d4630242007c04c894d0281007e02f8023009e007c03c805500ce033202ad4630136001c02f8055003e01e4011804f02ce3a4c02bc095294d0156011804f003e01e424d849d0136518c0664023822e008c74d80d70bae007c0719463024e017c03a887929620302011c0070c3a066a00fc01f284e026c00381170806187406b401f803e015ca1380070336131c01183db0c9a19140f783c703920ec2011c19b000e015426380230759007e015808b003e033431b94270136017c0c784d12b6a02440278177096252240e79305028d007ea13809b0116015c08b8739000e030c264805f041e37d43f5888500b602440ee81050c62066c04e83e5003e1f6202dc0c3284e022c107805f1bea))) (q (ReplayFast.packedGroup 6 0x144cd805b0052518c48f400580ae00b40158001003209540018257018a19d4002804d0072010c02a80290082014ca6d8037180202f406387f52cc61cec96e87e7047e08ec01a854d0cba00ca002c057066900060158001076a015c4cd8005038a00f4a318c1518022c6c48f8c99029a591401f40018056000434b8dc3076a015c012800500d600f2012c05705f10006012802f0001009e2b68596800300ac00c802d13360002012c3b5004a00ac00c8057000200b2012c0570d2e00ac01281bd067d009602895c502e5008601d8025004e011c1658020806b228c27d87e0803f010401486c5009d006e01e805509f200e2009c049003e004c00d82cb0069018e01e8055009639bc01c4031a4d600c484e4061a37646cc0539076803b007409240018002156a02fc26902490176000915a80ab00048ac404f80024582026c0011c89012e0009062808f00048bf40458002455a021c001200d01060009164807f0004173403b800244aa01cc001224d00d60009128805300048b3402780024042012c00123250086000919e803f00048ba401b800245b2009c00122d1003e8519265014e4a22006d08b00b248cc05392248017040c014400180560004110800b001a4af40018058801b00ac0058013000e0004110812500360034001833f003e20b40de800f10a2041a00dc00100e5004e000822105b2000c013400b8056002c00380490442158c12c800900260b3c4954013806a08842b1825900124b443d087fd000248249b5920e801708842b182590012149c000800b000e04940de8285105a023c43d8dff2ab61e643d092e70ffa003c4288589002621fc01e4013a3923e14920400f8bee0cea006c0010442145c02782730089002e110856304b200ac0008009005a088400385fd013d00060078125001a00ac00380090016000c00082210af6161400d8021004a069c21d85010e424b92007c00b0006000412a800e80170494000822104b20024121802b00164b34009401b84420d7416e89a0801f00ac00780430442001c0b08069258a1e843fe87670092536c8de863d2469004e7cd800f931e49b2005c02b00822aa2000c00f0006000400581b7087606a4434400b8002003c001803904aa002c00d801280732ca4314885a803716142bd94b7000203ec110842b00360694068812306920c9c06c401ba96e0d1c06c80cf0929004e120800e8017003c12a94b7001600040d58837065e09040268a6927f21c74625400f876a00040098221001e0962009c22104b200240058f9b0026088412c800902320014921923f0cf6304a009c221037a0962005c00101f6004c001887700161ddc39f81b700061f8c21d400b8cea1634005825500be06c411c806113220012009c0010442096434b800f837a4b32000c0010006004c0008003076a088400080070056006c023803f00062fcc96287a10ede0574007803b136229ac7cd80292392490401c908c801f088400080070056006c023803f00062fcc96287a10ffa12e4007403b844200ac023803f00062fcc96287a10ffa1e64973815d001e222ca8d8309063e3e6c8e492411d764232007c15d03ce549c007401384420cfc0098351035e06f402a400180020884003802b026e058c03780291f360b8405d400f80c600f4820814f1ff500060038001044252947cd81b502c600ec032800904fa019c1ab90748003001c0378221007e058411587a10ef61d9c007806300da01c400082550095000600090d28097018c1108161007e01bc11587a10ece01c43cf88550ef6012c000805c80df08840b18093193d01ae0338b1a80c74d94888404b844200fc94f92a10302444a007c221007e058411587a11fda410c7fd90450096020400786bb03060d4202ec1db02aa0172026c05700c5009e110881f13f5008e0c1809900ae005c0268023000e002419f835100dd008e004800704b20cfc2c6802515fe0574011402582c20024010813b0eae256c4b28a4f1056014c0a88222802f0494013806b004a015c04c818300ea01dc043802f002e00ac5948516802f07d400b40778012096403a806b024a009404c800900ee18ec1fe95850a2e00aa03bc02500ea015c2c6806b0dba005c0038262802f001c00b813e80eb00940038075098a3a3a03ac0250306049457c80090ae205a2037c35d13d600243cd857713420b2c84e406b804a001ca784025804a015a034ca9f0055019e0a8858a80cb03d4002406393c2266c00240618cea1634005833480bf163412b825514ba0bd4030880c80b7071402bc00d024901465fb8b18809b009c092404b800e402c13e904280671af43cb402784ae0ed4006401b80262e0a00bc069128619fc836400d801a012c06380330016043c0f483fd28c60f14a1381f1066d00360258033001619d4028808500120f0c3f487b5001a009ca31816d0c76015c0f5400d810a002c33a805100960f0c3f4886b018e00cc14280070012003400b804d237e390402d8a532099005e042800d0bf2002c2b2856700961024019867500a20f0c3f487b5012e1fc420383550e6619e433d870900361a7c35186a1002e1e5441e805f19fe505c688405f892e002427284e70e1e0744150825b0b1e128a00bca13140a3a6c506400d80660214005867500a2012c1e187e90f6a025c3f68873050a001c0048017059a) (q (ReplayFast.packedGroup 3 0x32c12c804500125b145ff4007800e00ac000814300164db4001825528de05840ae8a6900b616142c6801b001a04cc4d9853900be01fa006cbff12ba008c491892080170ed402d40058106000407b8059001a01840078031002219ca000c0c50056000412b800304aa00640b080050b1a007c00a803d00720154014805329b600dc3fa87ff25ba1da4ad4807100ba002c737804b10f600744b240158032063c0e980210b6e009ca3180c3002e005200fc00300320584062899b007a00e402a80290082014ca6d80370fea1ffc3fc92dd0ed24c9c11f807109ee002c03185bf08de069c00f40058002000c12b802b00ae) (ReplayFast.packedGroup 1 0xe509ca3183510002095c001825500260112000c02b0002001ca13946306a200640ae800904a20012004c02b0002001ca13946306a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36036 : (runProg 6 (evenMask 217) (s36036,get4 s36036 0) p36036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h30 h36 h40 h68 h84 h86 h88 h90 h92 h96 h98 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z6747 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),(R Z4552 u96 96),(R Z7574 u92 92),(R u79 Z785 79)⟩,⟨Z2029,(R (R (R Z5363 u36 36) u86 86) u96 96),Z2029,Z2029⟩,⟨Z2886,Z6112,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z213 1),Z3858,Z6943,(R u1 Z213 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4745,(R Z7708 u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2316,(R Z5564 u90 90),Z2316,Z2316⟩,⟨Z3091,Z6244,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z447 65),(R Z4081 u36 36),(R Z7117 u92 92),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),(R Z4905 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2525 113),(R Z5765 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3240 63),(R (R Z6450 u30 30) u92 92),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4354,(R Z7256 u98 98),(R u79 Z660 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5049,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2687,(R Z5980 u68 68),Z2687,Z2687⟩,⟨Z3437,Z6588,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3703,(R (R Z6806 u68 68) u92 92),(R u65 Z26 65)⟩,⟨Z864,(R Z4584 u36 36),Z7631,Z864⟩,⟨(R u106 Z2110 106),(R Z5404 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2946 113),(R Z6152 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R Z6986 u30 30),(R Z272 u38 38)⟩,⟨Z1181,(R (R Z4789 u36 36) u86 86),(R Z7766 u98 98),Z1181⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5598 u36 36) u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3126 63),Z6290,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4130,Z7171,(R u106 Z500 106)⟩,⟨Z1464,(R Z4947 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R Z5787 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),(R Z6490 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,(R Z4414 u90 90),(R Z7295 u92 92),Z711⟩,⟨Z1812,(R Z5085 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2732 113),(R Z6015 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,Z6623,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R (R (R Z6843 u68 68) u98 98) u108 108),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4684,(R (R Z7650 u92 92) u98 98),(R Z941 u20 20)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5470 u36 36),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z2991 u42 42),Z6182,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3998,(R Z7041 u92 92),(R u15 Z320 15)⟩,⟨Z1274,(R Z4825 u90 90),Z1274,Z1274⟩,⟨(R u102 Z2389 102),Z5650,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3188,Z6319,Z3188,Z3188⟩⟩,⟨⟨Z562,Z4186,(R Z7215 u92 92),Z562⟩,⟨Z1497,(R Z4978 u90 90),Z1497,Z1497⟩,⟨(R Z2593 u98 98),Z5837,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3292 127),(R Z6526 u30 30),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4464,(R Z7411 u92 92),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),(R Z5144 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,Z6036,Z2781,Z2781⟩,⟨Z3542,(R Z6684 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,Z6904,(R u65 Z129 65)⟩,⟨Z1027,Z4721,(R (R Z7688 u30 30) u98 98),Z1027⟩,⟨(R Z2238 u108 108),(R (R Z5537 u90 90) u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6214 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4042,Z7080,(R u40 Z371 40)⟩,⟨Z1308,(R Z4865 u36 36),Z1308,Z1308⟩,⟨(R u40 Z2465 40),(R (R Z5714 u36 36) u96 96),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3221,(R Z6410 u98 98),Z3221,Z3221⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z4300 u86 86),(R Z7234 u92 92),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5015 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z5930,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3351,(R (R Z6552 u98 98) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),Z4510,(R Z7441 u30 30),(R u79 Z752 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5313 u86 86) u90 90),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6087,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,Z6712,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R (R Z6753 u30 30) u68 68),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),(R Z4568 u36 36),(R (R Z7578 u30 30) u98 98),(R u79 Z791 79)⟩,⟨(R u40 Z2050 40),(R (R Z5374 u36 36) u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u88 Z2900 88),(R Z6122 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,Z6970,(R u65 Z227 65)⟩,⟨Z1142,Z4749,(R (R Z7725 u30 30) u108 108),Z1142⟩,⟨Z2328,(R Z5574 u90 90),Z2328,Z2328⟩,⟨Z3096,(R Z6252 u30 30),Z3096,Z3096⟩⟩,⟨⟨Z455,Z4098,(R (R Z7123 u30 30) u108 108),Z455⟩,⟨Z1397,(R Z4911 u36 36),Z1397,Z1397⟩,⟨(R u113 Z2529 113),(R Z5775 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),(R (R Z6456 u92 92) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z680,Z4364,Z7264,Z680⟩,⟨(R Z1786 u36 36),Z5053,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2691 84),(R (R Z5990 u68 68) u98 98),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3455,Z6596,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R (R (R Z6818 u30 30) u68 68) u92 92),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z4630,(R (R Z7635 u30 30) u92 92),(R Z887 u20 20)⟩,⟨(R u106 Z2116 106),(R Z5409 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2955 113),Z6159,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,Z3903,(R Z6990 u30 30),Z284⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4797 u86 86),Z7775,(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u102 Z2376 102),(R Z5606 u96 96),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3151 127),Z6300,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4146 u96 96),(R Z7177 u30 30),(R u15 Z518 15)⟩,⟨(R Z1469 u30 30),(R Z4951 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2546 49),Z5825,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,(R (R Z6495 u30 30) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z716,Z4422,(R (R Z7333 u92 92) u98 98),Z716⟩,⟨Z1817,(R Z5092 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6020 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3503,Z6660,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R (R Z6869 u68 68) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z951 84),Z4694,(R Z7658 u92 92),(R u84 Z951 84)⟩,⟨Z2191,Z5486,Z2191,Z2191⟩,⟨Z3002,(R Z6188 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),(R Z4008 u96 96),Z7050,(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),Z4836,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2393 106),(R Z5668 u36 36),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3200 u30 30),Z6335,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z578,(R (R Z4259 u86 86) u90 90),Z7219,Z578⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z4987,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z5856,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3298 127),(R Z6532 u30 30),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4472 u96 96),(R (R Z7424 u92 92) u98 98),(R u15 Z739 15)⟩,⟨(R u102 Z1901 102),(R Z5152 u36 36),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),Z6052,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3559,Z6691,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z152,Z3817,Z6908,Z152⟩,⟨Z1064,Z4728,(R (R Z7694 u30 30) u98 98),Z1064⟩,⟨Z2249,(R (R Z5541 u90 90) u96 96),Z2249,Z2249⟩,⟨(R u127 Z3056 127),Z6220,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4050,Z7098,(R (R Z401 u68 68) u104 104)⟩,⟨Z1341,Z4879,Z1341,Z1341⟩,⟨(R Z2503 u108 108),(R Z5727 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3225,Z6416,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z631 15),(R Z4314 u90 90),(R (R Z7238 u30 30) u98 98),(R u15 Z631 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5019 u36 36),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2668 u36 36),(R Z5955 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3359,(R Z6558 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4522 u96 96),Z7460,(R u79 Z757 79)⟩,⟨(R u40 Z1978 40),(R (R Z5328 u86 86) u90 90),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2847 127),Z6092,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R (R Z6719 u68 68) u92 92),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z6762 u68 68),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4574 u36 36),(R Z7587 u30 30),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5379 u36 36) u86 86),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u49 Z2920 49),(R Z6130 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R Z6974 u92 92),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z4757 u96 96),(R Z7730 u30 30),(R Z1154 u24 24)⟩,⟨Z2344,(R Z5578 u90 90),Z2344,Z2344⟩,⟨(R Z3118 u108 108),Z6264,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z471,Z4108,(R (R Z7132 u98 98) u108 108),Z471⟩,⟨Z1404,Z4919,Z1404,Z1404⟩,⟨(R u113 Z2533 113),(R Z5779 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3251 127),(R (R Z6474 u92 92) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4382 u36 36) u90 90),(R Z7284 u108 108),(R Z695 u30 30)⟩,⟨Z1796,(R Z5073 u86 86),Z1796,Z1796⟩,⟨Z2700,(R Z5996 u68 68),Z2700,Z2700⟩,⟨Z3462,(R Z6610 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R (R Z6827 u68 68) u92 92),(R u1 Z36 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4642,(R (R Z7640 u30 30) u92 92),(R (R Z915 u86 86) u90 90)⟩,⟨Z2135,(R Z5416 u86 86),Z2135,Z2135⟩,⟨Z2965,Z6166,Z2965,Z2965⟩⟩,⟨⟨(R Z294 u86 86),Z3958,Z7026,(R Z294 u86 86)⟩,⟨Z1241,(R (R Z4815 u90 90) u96 96),(R Z7844 u108 108),Z1241⟩,⟨(R u106 Z2381 106),(R Z5614 u36 36),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3162 127),(R Z6307 u30 30),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4168,(R Z7190 u92 92),(R u79 Z543 79)⟩,⟨Z1479,(R (R Z4968 u90 90) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2550 49),Z5829,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),(R Z6504 u30 30),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,(R Z4430 u36 36),(R Z7342 u92 92),Z720⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5109 u90 90),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2753,(R Z6026 u68 68),Z2753,Z2753⟩,⟨Z3524,(R Z6674 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,Z6884,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4706,(R (R Z7678 u92 92) u108 108),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2199,(R (R Z5510 u90 90) u96 96),Z2199,Z2199⟩,⟨(R Z3013 u90 90),(R Z6194 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4012 u36 36),(R Z7057 u30 30),(R u79 Z344 79)⟩,⟨Z1291,(R Z4851 u96 96),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5685,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6343,Z3208,Z3208⟩⟩,⟨⟨Z585,(R (R Z4270 u86 86) u96 96),Z7224,Z585⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z4992 u36 36),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z5868,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,(R Z6538 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4490,(R Z7430 u92 92),(R u79 Z744 79)⟩,⟨Z1923,(R Z5156 u36 36),Z1923,Z1923⟩,⟨Z2806,(R Z6062 u98 98),Z2806,Z2806⟩,⟨Z3572,Z6700,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3828,Z6915,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),Z4733,(R Z7699 u30 30),(R Z1072 u86 86)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5547 u36 36) u90 90),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3063 127),Z6225,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4064,Z7106,(R u1 Z423 1)⟩,⟨Z1356,Z4891,Z1356,Z1356⟩,⟨(R u49 Z2510 49),(R Z5738 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3229,(R Z6430 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),(R Z4328 u96 96),(R Z7245 u30 30),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5032,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5960 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3380,(R Z6563 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R Z4536 u96 96),Z7484,(R u15 Z761 15)⟩,⟨Z1993,(R (R Z5337 u86 86) u90 90),Z1993,Z1993⟩,⟨Z2855,Z6099,Z2855,Z2855⟩,⟨Z3619,(R Z6729 u68 68),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R (R Z6781 u68 68) u92 92),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4578 u36 36),Z7611,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2104 u42 42),(R Z5394 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2930 49),Z6139,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z261,Z3877,(R Z6980 u92 92),Z261⟩,⟨(R u88 Z1161 88),Z4765,(R Z7740 u98 98),(R u88 Z1161 88)⟩,⟨Z2351,(R Z5584 u90 90),Z2351,Z2351⟩,⟨(R (R Z3122 u92 92) u108 108),Z6284,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u106 Z489 106),Z4118,Z7143,(R u106 Z489 106)⟩,⟨Z1413,(R (R Z4941 u86 86) u96 96),Z1413,Z1413⟩,⟨(R u113 Z2537 113),(R Z5783 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),(R Z6480 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,(R Z4402 u90 90),Z7289,Z705⟩,⟨Z1800,(R Z5080 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2717 49),(R Z6008 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3488,Z6616,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R (R Z6835 u30 30) u68 68),(R u1 Z40 1)⟩,⟨Z937,Z4674,(R (R Z7646 u92 92) u98 98),Z937⟩,⟨(R u106 Z2181 106),Z5439,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2986 u42 42),Z6172,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3980,Z7034,(R u15 Z309 15)⟩,⟨Z1257,(R Z4821 u90 90),Z1257,Z1257⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5630,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3166 127),(R Z6312 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R Z7197 u108 108),(R u79 Z551 79)⟩,⟨Z1490,(R Z4974 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2571 113),Z5833,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3272 63),(R Z6519 u30 30),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4450,(R Z7350 u30 30),(R u15 Z726 15)⟩,⟨Z1886,(R Z5116 u96 96),Z1886,Z1886⟩,⟨Z2771,Z6031,Z2771,Z2771⟩,⟨Z3533,(R Z6679 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z6896 u108 108),(R u1 Z104 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),Z4714,(R Z7683 u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨Z2214,(R Z5519 u90 90),Z2214,Z2214⟩,⟨(R u63 Z3024 63),Z6200,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,Z4030,(R Z7071 u30 30),Z354⟩,⟨Z1298,(R Z4860 u36 36),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5709 u36 36) u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3216,(R Z6402 u92 92),Z3216,Z3216⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4282 u86 86),(R (R Z7228 u92 92) u98 98),(R (R Z613 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5009 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z5872,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R Z6547 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4500,(R (R Z7434 u30 30) u98 98),(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),Z5169,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),Z6079,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3585,Z6706,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3832,(R Z6927 u108 108),(R u1 Z200 1)⟩,⟨Z1083,Z4739,(R Z7703 u30 30),Z1083⟩,⟨Z2300,(R Z5560 u90 90),Z2300,Z2300⟩,⟨Z3079,Z6231,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z437 65),Z4074,(R Z7110 u92 92),(R u65 Z437 65)⟩,⟨Z1381,Z4900,Z1381,Z1381⟩,⟨(R u49 Z2515 49),(R Z5752 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z6440,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4332 u36 36),(R Z7251 u98 98),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5042,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2682 84),(R Z5966 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3417,(R Z6568 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),(R Z4544 u96 96),(R (R Z7568 u92 92) u98 98),(R u15 Z765 15)⟩,⟨(R Z2024 u104 104),(R (R Z5342 u36 36) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2865 40),Z6104,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3635,(R (R Z6737 u30 30) u68 68),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z6749 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4558 u36 36),(R Z7575 u92 92),(R u79 Z786 79)⟩,⟨(R u40 Z2038 40),(R (R Z5369 u86 86) u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u88 Z2889 88),Z6118,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,Z6945,(R u65 Z221 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4746,(R Z7709 u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2317,(R Z5565 u90 90),Z2317,Z2317⟩,⟨Z3093,(R Z6246 u92 92),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),(R Z4082 u36 36),(R (R Z7118 u30 30) u98 98),(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),(R Z4907 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2526 113),(R Z5766 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),(R (R Z6452 u30 30) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4356,(R Z7260 u108 108),Z671⟩,⟨(R (R Z1737 u38 38) u42 42),Z5050,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u84 Z2688 84),(R (R Z5982 u68 68) u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3445,Z6590,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R (R Z6807 u30 30) u68 68),(R u65 Z27 65)⟩,⟨Z882,(R Z4586 u36 36),Z7632,Z882⟩,⟨(R u106 Z2112 106),(R Z5405 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2947 113),Z6155,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z3882,(R (R Z6987 u30 30) u108 108),Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4791 u86 86),(R Z7767 u98 98),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5600 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),Z6291,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4134 u90 90),Z7172,(R u106 Z503 106)⟩,⟨Z1465,(R Z4948 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2543 49),(R Z5788 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R Z6491 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z712,(R Z4416 u90 90),(R Z7296 u30 30),Z712⟩,⟨Z1813,(R Z5086 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2733 113),(R Z6016 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,Z6627,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R (R Z6846 u68 68) u98 98),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),Z4686,(R (R Z7651 u92 92) u98 98),(R u84 Z948 84)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5471 u36 36),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2992,Z6184,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),Z4000,(R Z7042 u30 30),(R u79 Z328 79)⟩,⟨Z1280,(R Z4827 u96 96),Z1280,Z1280⟩,⟨Z2390,Z5652,Z2390,Z2390⟩,⟨Z3191,Z6328,Z3191,Z3191⟩⟩,⟨⟨Z565,Z4188,(R Z7216 u30 30),Z565⟩,⟨Z1499,(R Z4980 u96 96),Z1499,Z1499⟩,⟨Z2594,Z5853,Z2594,Z2594⟩,⟨(R u127 Z3293 127),(R Z6528 u30 30),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4466,(R Z7412 u30 30),(R u15 Z732 15)⟩,⟨Z1897,(R Z5146 u96 96),Z1897,Z1897⟩,⟨(R u102 Z2782 102),Z6038,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3543,(R Z6686 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R Z6905 u92 92),(R u65 Z130 65)⟩,⟨Z1046,Z4722,(R (R Z7691 u30 30) u98 98),Z1046⟩,⟨(R Z2240 u108 108),(R (R Z5538 u90 90) u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3049 127),(R Z6215 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4044,Z7081,(R Z374 u24 24)⟩,⟨(R Z1310 u30 30),(R Z4866 u36 36),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2477,(R (R Z5715 u36 36) u96 96),Z2477,Z2477⟩,⟨Z3222,(R Z6411 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z618,(R Z4302 u86 86),(R Z7235 u92 92),Z618⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5016 u36 36),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2647,(R Z5935 u108 108),Z2647,Z2647⟩,⟨Z3352,(R Z6554 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z4512,(R Z7442 u30 30),(R u79 Z753 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5314 u86 86),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2837 127),Z6088,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,(R Z6713 u68 68),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R (R Z6754 u68 68) u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R Z4570 u36 36),(R Z7584 u30 30),(R u79 Z793 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5376 u36 36) u86 86),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u88 Z2903 88),(R Z6124 u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R (R Z6971 u30 30) u92 92),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),Z4750,(R (R Z7726 u30 30) u108 108),(R Z1150 u24 24)⟩,⟨Z2338,(R Z5575 u90 90),Z2338,Z2338⟩,⟨Z3097,(R Z6254 u98 98),Z3097,Z3097⟩⟩,⟨⟨Z459,Z4100,(R Z7125 u30 30),Z459⟩,⟨Z1398,Z4916,Z1398,Z1398⟩,⟨(R u113 Z2530 113),(R Z5776 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),(R Z6460 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,Z4366,Z7266,Z689⟩,⟨(R Z1787 u36 36),Z5054,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2692 84),(R (R Z5991 u68 68) u98 98),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3456,Z6598,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R (R (R Z6819 u68 68) u92 92) u98 98),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z4634,(R (R Z7637 u30 30) u92 92),(R Z888 u20 20)⟩,⟨(R u106 Z2119 106),(R Z5412 u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2956 113),Z6160,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3915,(R Z6991 u30 30),(R u102 Z286 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4803 u36 36),(R Z7782 u108 108),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2377,(R Z5609 u36 36),Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R Z6301 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4148 u96 96),Z7186,(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),Z4953,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2547 49),Z5826,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R Z6497 u30 30),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,Z4423,(R (R Z7338 u92 92) u108 108),Z717⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5104 u90 90) u96 96),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2744 113),(R Z6022 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,Z6663,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3760,(R (R Z6874 u68 68) u108 108),(R (R Z87 u68 68) u98 98)⟩,⟨(R u84 Z952 84),Z4696,(R Z7661 u92 92),(R u84 Z952 84)⟩,⟨Z2192,Z5504,Z2192,Z2192⟩,⟨(R u106 Z3003 106),(R Z6190 u30 30),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4009 u36 36),Z7051,(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z4839 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2394 102),(R Z5669 u36 36),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3201 u30 30),Z6336,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z579,(R Z4262 u86 86),Z7221,Z579⟩,⟨(R (R Z1549 u90 90) u96 96),Z4988,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z5857,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R Z3316 u96 96),(R Z6534 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4474 u36 36),(R Z7425 u92 92),(R u15 Z741 15)⟩,⟨(R u102 Z1905 102),(R Z5153 u36 36),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),(R Z6054 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3561,Z6692,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,Z6911,(R Z162 u20 20)⟩,⟨Z1065,Z4730,(R (R Z7695 u30 30) u98 98),Z1065⟩,⟨Z2252,(R (R Z5543 u36 36) u90 90),Z2252,Z2252⟩,⟨(R u127 Z3057 127),Z6222,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4052,Z7101,Z406⟩,⟨Z1343,Z4881,Z1343,Z1343⟩,⟨(R Z2504 u104 104),(R Z5728 u96 96),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3226,Z6418,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z632 15),Z4318,(R Z7239 u30 30),(R u15 Z632 15)⟩,⟨Z1659,(R Z5020 u36 36),Z1659,Z1659⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5956 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3372,(R Z6559 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4524 u96 96),Z7478,Z758⟩,⟨(R u40 Z1980 40),(R (R (R Z5329 u86 86) u90 90) u96 96),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2849 127),Z6094,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,(R (R Z6720 u30 30) u68 68),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R Z6763 u68 68),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4575 u36 36),(R Z7596 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R (R Z5380 u36 36) u86 86),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6131 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z6976 u92 92),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R Z4758 u36 36),(R Z7731 u30 30),(R u88 Z1156 88)⟩,⟨Z2345,(R Z5579 u90 90),Z2345,Z2345⟩,⟨(R Z3119 u92 92),Z6272,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z481 u42 42),Z4112,(R Z7134 u98 98),(R Z481 u42 42)⟩,⟨Z1406,Z4920,Z1406,Z1406⟩,⟨(R u113 Z2534 113),(R Z5780 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),(R (R Z6475 u92 92) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4384 u36 36) u90 90),(R Z7285 u108 108),(R Z697 u30 30)⟩,⟨Z1797,(R Z5075 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R Z5998 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R Z6611 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R Z6828 u68 68) u92 92),(R u1 Z37 1)⟩,⟨Z917,Z4644,(R (R Z7641 u30 30) u92 92),Z917⟩,⟨(R u106 Z2168 106),(R (R Z5421 u36 36) u90 90),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2966,Z6167,Z2966,Z2966⟩⟩,⟨⟨Z300,Z3959,(R Z7027 u108 108),Z300⟩,⟨Z1247,(R (R Z4816 u36 36) u90 90),Z1247,Z1247⟩,⟨(R u102 Z2382 102),(R Z5615 u36 36),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3163 127),(R Z6308 u30 30),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4170,(R Z7191 u30 30),(R u79 Z544 79)⟩,⟨Z1480,(R (R Z4969 u36 36) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2551 49),Z5830,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),(R Z6512 u30 30),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z721,(R Z4432 u36 36),(R (R Z7343 u30 30) u98 98),Z721⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5111 u90 90),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2762,(R Z6027 u68 68),Z2762,Z2762⟩,⟨Z3527,(R Z6675 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z6886,(R u1 Z91 1)⟩,⟨(R u84 Z1000 84),Z4708,(R (R Z7679 u92 92) u108 108),(R u84 Z1000 84)⟩,⟨Z2205,(R (R Z5511 u36 36) u90 90),Z2205,Z2205⟩,⟨Z3018,(R Z6195 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R Z7058 u98 98),(R u79 Z346 79)⟩,⟨Z1292,(R Z4855 u96 96),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5700,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,Z6344,Z3210,Z3210⟩⟩,⟨⟨Z588,(R (R Z4272 u86 86) u96 96),Z7225,Z588⟩,⟨Z1553,(R (R Z5002 u36 36) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z5869,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3321,(R Z6539 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z745 79),Z4492,(R Z7431 u92 92),(R u79 Z745 79)⟩,⟨(R u102 Z1958 102),Z5166,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2808 63),(R Z6063 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3574,Z6702,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3829,Z6916,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1074 u86 86),(R Z4735 u86 86),(R (R Z7700 u30 30) u108 108),(R Z1074 u86 86)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5548 u36 36) u90 90),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3068,Z6226,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),(R Z4068 u90 90),(R (R Z7107 u30 30) u92 92),(R u1 Z424 1)⟩,⟨Z1361,Z4892,Z1361,Z1361⟩,⟨(R u49 Z2511 49),(R Z5747 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R Z6432 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4329 u36 36),(R Z7246 u30 30),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5033,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R Z5962 u68 68),Z2678,Z2678⟩,⟨Z3397,(R Z6564 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4538 u96 96),Z7486,(R u15 Z762 15)⟩,⟨Z2003,(R (R Z5338 u86 86) u90 90),Z2003,Z2003⟩,⟨Z2859,Z6100,Z2859,Z2859⟩,⟨Z3620,(R Z6731 u68 68),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R (R Z6782 u30 30) u68 68),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4579 u36 36),Z7622,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2105 u42 42),(R Z5395 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2932 49),Z6140,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z264,Z3878,(R Z6981 u92 92),Z264⟩,⟨(R u88 Z1162 88),(R (R Z4785 u86 86) u90 90),(R Z7758 u98 98),(R u88 Z1162 88)⟩,⟨Z2352,(R Z5585 u90 90),Z2352,Z2352⟩,⟨(R (R Z3123 u92 92) u108 108),Z6286,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4125 u86 86),(R Z7165 u108 108),(R u106 Z492 106)⟩,⟨(R Z1415 u20 20),(R (R Z4942 u36 36) u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2538 113),(R Z5784 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),(R Z6482 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R Z4406 u90 90),Z7290,Z706⟩,⟨Z1808,(R Z5082 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z6010 u68 68) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z6618,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R Z6836 u30 30) u68 68),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),Z4676,(R (R (R Z7647 u92 92) u98 98) u108 108),(R Z938 u20 20)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z5454 u36 36) u96 96),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z2988 u42 42),Z6174,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3986 u86 86),Z7036,(R u15 Z315 15)⟩,⟨Z1259,(R Z4822 u90 90),Z1259,Z1259⟩,⟨(R u106 Z2386 106),Z5638,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3177,Z6314,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4178,Z7198,(R u79 Z555 79)⟩,⟨Z1494,(R Z4975 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2572 113),Z5834,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),(R Z6520 u30 30),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4454,(R Z7351 u30 30),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),Z5125,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),Z6032,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3536,(R Z6680 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z6899,(R u65 Z126 65)⟩,⟨Z1023,Z4716,(R Z7684 u92 92),Z1023⟩,⟨Z2229,(R Z5530 u90 90),Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z6203,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4032,(R Z7072 u98 98),(R u40 Z357 40)⟩,⟨Z1302,(R Z4862 u36 36),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5711 u36 36) u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3218,(R Z6404 u92 92),Z3218,Z3218⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4290 u86 86),(R Z7229 u92 92),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5010 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z5874 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,(R Z6548 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4502,(R Z7436 u30 30),(R u79 Z749 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5187,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u63 Z2820 63),(R Z6082 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3589,Z6707,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,(R Z6934 u92 92),(R u1 Z201 1)⟩,⟨Z1086,(R Z4740 u96 96),(R Z7704 u30 30),Z1086⟩,⟨Z2301,(R Z5561 u90 90),Z2301,Z2301⟩,⟨Z3085,Z6232,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),Z4076,(R (R Z7113 u92 92) u108 108),(R u65 Z440 65)⟩,⟨Z1382,Z4901,Z1382,Z1382⟩,⟨(R u49 Z2518 49),(R Z5762 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6442,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4338,(R (R Z7252 u98 98) u108 108),(R u79 Z657 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5045,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2683 84),(R Z5968 u68 68),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3418,Z6572,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),(R Z4546 u96 96),(R Z7569 u92 92),(R u15 Z766 15)⟩,⟨(R Z2025 u104 104),(R Z5348 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2870,Z6106,Z2870,Z2870⟩,⟨Z3637,(R (R Z6738 u68 68) u98 98),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z6751 u68 68),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4559 u36 36),(R Z7576 u92 92),(R u79 Z788 79)⟩,⟨(R u40 Z2039 40),(R (R Z5370 u86 86) u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2892 88),Z6120,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R Z6959 u92 92),(R u65 Z225 65)⟩,⟨Z1129,Z4747,(R Z7710 u30 30),Z1129⟩,⟨Z2318,(R Z5572 u90 90),Z2318,Z2318⟩,⟨Z3094,(R Z6248 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),(R Z4084 u36 36),(R Z7119 u30 30),(R u65 Z450 65)⟩,⟨Z1393,Z4908,Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R Z5767 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3242 63),(R (R Z6454 u92 92) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z676,Z4358,Z7262,Z676⟩,⟨Z1765,Z5051,Z1765,Z1765⟩,⟨(R u84 Z2689 84),(R (R Z5984 u68 68) u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3451,Z6592,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R (R Z6813 u68 68) u108 108),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z4588 u36 36),(R (R (R Z7633 u30 30) u92 92) u98 98),(R Z885 u20 20)⟩,⟨(R u106 Z2113 106),(R Z5406 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2952 113),Z6156,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3885,(R Z6988 u30 30),(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4795 u86 86),(R Z7768 u98 98),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5604 u96 96),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3128 63),Z6292,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4138,Z7175,(R Z506 u90 90)⟩,⟨Z1467,(R Z4949 u86 86),Z1467,Z1467⟩,⟨(R u49 Z2544 49),Z5823,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),(R Z6492 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R Z4418 u90 90),Z7331,Z714⟩,⟨Z1814,(R Z5087 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R Z6018 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,(R Z6654 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R (R Z6847 u68 68) u98 98),(R u65 Z66 65)⟩,⟨(R u84 Z949 84),Z4688,(R Z7652 u92 92),(R u84 Z949 84)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5472 u36 36),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u106 Z2994 106),(R Z6185 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R Z7043 u98 98),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R Z4828 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z5653 u36 36) u96 96),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3194,(R Z6330 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z567,(R Z4254 u86 86),(R Z7217 u98 98),Z567⟩,⟨Z1536,(R Z4981 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2595 49),Z5854,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3295 127),(R Z6530 u30 30),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4468,Z7422,(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),(R Z5147 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),Z6040,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3553,(R Z6687 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3811,(R Z6906 u30 30),(R Z139 u68 68)⟩,⟨Z1048,Z4724,(R (R (R Z7692 u30 30) u98 98) u108 108),Z1048⟩,⟨Z2241,(R (R Z5539 u90 90) u96 96),Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z6216 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4046,(R Z7095 u92 92),(R u88 Z382 88)⟩,⟨(R Z1311 u30 30),(R Z4867 u36 36),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z5716 u36 36) u96 96),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3223,(R Z6412 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z621 15),(R Z4306 u86 86),(R Z7236 u92 92),(R u15 Z621 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5017 u36 36),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2652,Z5942,Z2652,Z2652⟩,⟨Z3355,(R Z6555 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4514 u36 36) u96 96),(R Z7443 u30 30),(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R Z5317 u36 36) u86 86),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6090,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z6714 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3668,(R (R Z6759 u68 68) u108 108),(R u1 Z11 1)⟩,⟨(R Z810 u96 96),(R Z4571 u36 36),(R Z7585 u30 30),(R Z810 u96 96)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5377 u36 36) u86 86),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z2906 u104 104),(R Z6126 u30 30),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R (R Z6972 u92 92) u98 98),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),(R Z4752 u86 86),(R Z7727 u30 30),(R Z1151 u24 24)⟩,⟨Z2342,(R Z5576 u90 90),Z2342,Z2342⟩,⟨Z3099,(R Z6256 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z462,Z4104,(R Z7126 u30 30),Z462⟩,⟨Z1400,Z4917,Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z5777 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),(R Z6464 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4374 u90 90),Z7282,(R Z692 u30 30)⟩,⟨(R Z1788 u36 36),Z5055,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2693 84),(R (R Z5992 u68 68) u98 98),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3458,Z6599,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R (R (R Z6824 u68 68) u92 92) u108 108),(R u65 Z32 65)⟩,⟨Z889,Z4636,(R (R (R Z7638 u30 30) u92 92) u108 108),Z889⟩,⟨Z2122,(R Z5413 u86 86),Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6162,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3927,(R (R Z6996 u98 98) u108 108),(R u102 Z288 102)⟩,⟨Z1235,Z4811,(R Z7787 u108 108),Z1235⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5611 u36 36),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3153 127),(R Z6304 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4152 u36 36),Z7187,(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),(R Z4956 u36 36),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2548 49),Z5827,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),(R Z6498 u30 30),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,(R Z4426 u96 96),(R Z7340 u92 92),Z718⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R Z5105 u36 36) u90 90),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6023 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,Z6664,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z6876 u68 68) u108 108),Z88⟩,⟨Z962,Z4698,(R (R Z7662 u92 92) u108 108),Z962⟩,⟨Z2193,Z5506,Z2193,Z2193⟩,⟨(R u106 Z3005 106),(R Z6191 u30 30),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4010 u36 36),Z7052,(R u79 Z341 79)⟩,⟨Z1287,Z4847,Z1287,Z1287⟩,⟨Z2401,(R Z5670 u36 36),Z2401,Z2401⟩,⟨(R Z3202 u30 30),Z6338,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z580,(R Z4263 u86 86),(R Z7222 u108 108),Z580⟩,⟨(R (R Z1550 u86 86) u96 96),Z4989,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2607 49),Z5864,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3317,(R Z6535 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R Z4476 u36 36),(R Z7428 u92 92),(R u79 Z742 79)⟩,⟨(R u102 Z1906 102),(R Z5154 u36 36),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R Z6056 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3564,Z6695,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z6912 u108 108),(R Z163 u36 36)⟩,⟨(R Z1070 u86 86),Z4731,(R (R Z7696 u30 30) u98 98),(R Z1070 u86 86)⟩,⟨Z2261,(R (R Z5545 u36 36) u90 90),Z2261,Z2261⟩,⟨(R u127 Z3061 127),Z6223,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4058 u86 86),Z7104,(R u1 Z414 1)⟩,⟨Z1349,Z4882,Z1349,Z1349⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5729 u96 96),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3227,Z6420,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z634 15),Z4322,(R (R Z7243 u30 30) u108 108),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5030,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5958 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3375,(R Z6560 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z759 15),(R Z4532 u96 96),(R Z7479 u108 108),(R u15 Z759 15)⟩,⟨(R u40 Z1981 40),(R (R (R Z5330 u36 36) u86 86) u90 90),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z2850 127),Z6095,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,(R (R Z6721 u68 68) u98 98),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R (R Z6767 u68 68) u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4576 u36 36),(R Z7600 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R (R Z5381 u36 36) u86 86),Z2095,Z2095⟩,⟨(R u49 Z2927 49),(R Z6132 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,Z3875,(R (R Z6977 u92 92) u108 108),Z247⟩,⟨(R u88 Z1158 88),Z4760,(R Z7732 u30 30),(R u88 Z1158 88)⟩,⟨Z2347,(R Z5581 u90 90),Z2347,Z2347⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6276 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z483 u42 42),Z4114,(R Z7135 u98 98),(R Z483 u42 42)⟩,⟨Z1407,(R (R Z4938 u86 86) u90 90),Z1407,Z1407⟩,⟨(R u113 Z2535 113),(R Z5781 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),(R (R Z6476 u92 92) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R Z4390 u90 90),(R Z7286 u108 108),Z702⟩,⟨Z1798,(R (R Z5077 u86 86) u96 96),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R Z5999 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R Z6612 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R (R (R Z6829 u30 30) u68 68) u98 98),(R u1 Z38 1)⟩,⟨Z934,Z4646,(R (R Z7642 u30 30) u92 92),Z934⟩,⟨(R u106 Z2169 106),(R Z5429 u90 90),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2976,Z6168,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),Z3976,(R Z7028 u108 108),(R u15 Z305 15)⟩,⟨Z1254,(R Z4818 u90 90),Z1254,Z1254⟩,⟨(R u102 Z2383 102),(R Z5616 u36 36),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3164 127),(R Z6310 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4172,Z7193,(R u79 Z545 79)⟩,⟨Z1481,(R Z4971 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2568 113),Z5831,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R (R Z6514 u30 30) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z722,Z4438,(R (R Z7348 u30 30) u108 108),Z722⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z5112 u90 90),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2766,(R Z6028 u68 68),Z2766,Z2766⟩,⟨Z3528,(R Z6676 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z6889 u92 92),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4710,(R (R Z7680 u92 92) u108 108),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2211,(R Z5517 u90 90),Z2211,Z2211⟩,⟨(R u63 Z3019 63),(R Z6196 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z349,Z4020,Z7067,Z349⟩,⟨Z1296,(R Z4856 u96 96),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5703,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,Z6346,Z3212,Z3212⟩⟩,⟨⟨Z590,(R (R Z4274 u36 36) u86 86),Z7226,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5004 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z5870,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3322,(R Z6540 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z746 79),Z4494,(R Z7432 u92 92),(R u79 Z746 79)⟩,⟨(R u102 Z1959 102),Z5167,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2811 63),(R Z6064 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3575,Z6703,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3830,(R Z6920 u92 92),(R (R Z167 u20 20) u36 36)⟩,⟨Z1075,(R Z4737 u90 90),(R Z7701 u30 30),Z1075⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z5549 u36 36) u90 90),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3071,Z6227,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4070,(R (R Z7108 u92 92) u98 98),(R u1 Z426 1)⟩,⟨Z1364,Z4896,Z1364,Z1364⟩,⟨(R u49 Z2513 49),(R Z5748 u96 96),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3233 63),Z6436,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4330 u36 36),(R Z7247 u30 30),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5034,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2680 84),(R Z5963 u68 68),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3412,(R Z6566 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z763 15),(R Z4540 u96 96),Z7488,(R u15 Z763 15)⟩,⟨Z2015,(R Z5340 u86 86),Z2015,Z2015⟩,⟨Z2860,Z6102,Z2860,Z2860⟩,⟨Z3632,(R Z6733 u68 68),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R Z6788 u68 68) u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4580 u36 36),(R Z7626 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2107 u42 42),(R Z5396 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),Z6148,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3879,(R (R Z6982 u30 30) u98 98),(R Z269 u38 38)⟩,⟨Z1168,(R Z4786 u86 86),(R (R Z7759 u98 98) u108 108),Z1168⟩,⟨Z2358,(R Z5586 u90 90),Z2358,Z2358⟩,⟨Z3124,Z6287,Z3124,Z3124⟩⟩,⟨⟨Z496,(R Z4126 u86 86),(R Z7166 u108 108),Z496⟩,⟨(R Z1418 u20 20),(R Z4944 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2540 113),(R Z5785 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R Z6484 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,(R Z4408 u90 90),Z7291,Z708⟩,⟨Z1809,(R Z5083 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2727 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,Z6619,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R (R Z6837 u30 30) u68 68),(R u1 Z42 1)⟩,⟨(R Z939 u20 20),Z4678,(R (R Z7648 u92 92) u98 98),(R Z939 u20 20)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5465 u36 36),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R Z2989 u42 42),Z6175,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),Z3990,Z7038,(R u15 Z317 15)⟩,⟨Z1260,(R Z4823 u90 90),Z1260,Z1260⟩,⟨(R u106 Z2387 106),Z5647,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3182,Z6316,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),Z4182,Z7199,(R u79 Z556 79)⟩,⟨Z1495,(R Z4976 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2574 113),Z5835,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3274 63),(R Z6522 u30 30),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4456,(R Z7352 u30 30),(R u15 Z729 15)⟩,⟨(R Z1893 u38 38),Z5126,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2776 u38 38),Z6034,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3538,(R Z6682 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,Z6900,(R u65 Z127 65)⟩,⟨Z1025,Z4718,(R Z7685 u92 92),Z1025⟩,⟨(R Z2236 u108 108),(R (R (R Z5532 u36 36) u90 90) u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3036 63),Z6204,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u40 Z360 40),Z4034,(R Z7077 u108 108),(R u40 Z360 40)⟩,⟨Z1303,(R Z4863 u36 36),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5712 u36 36) u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,(R Z6406 u30 30),Z3219,Z3219⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z4294 u86 86),(R Z7232 u92 92),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5011 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z5907 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,(R (R Z6550 u98 98) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4506,(R (R Z7439 u30 30) u108 108),(R u79 Z750 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5188,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u63 Z2821 63),(R Z6083 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3591,Z6708,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3848,(R Z6935 u30 30),(R u1 Z206 1)⟩,⟨Z1095,(R Z4741 u36 36),(R Z7706 u30 30),Z1095⟩,⟨Z2312,(R Z5562 u90 90),Z2312,Z2312⟩,⟨Z3086,Z6236,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R Z4078 u96 96),(R Z7115 u92 92),(R u65 Z441 65)⟩,⟨(R Z1388 u92 92),Z4902,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2521 49),(R Z5763 u36 36),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3238 63),Z6446,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4346,(R Z7254 u98 98),(R u79 Z658 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5047,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2684,(R Z5970 u68 68),Z2684,Z2684⟩,⟨Z3420,Z6580,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),(R Z4548 u96 96),(R Z7572 u92 92),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),(R Z5349 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2871 40),Z6108,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3639,(R (R Z6743 u68 68) u108 108),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R (R Z6752 u68 68) u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z4560 u36 36),(R Z7577 u92 92),(R u79 Z789 79)⟩,⟨(R u40 Z2040 40),(R (R Z5371 u86 86) u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2898 88),(R Z6121 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R Z6960 u30 30),(R u65 Z226 65)⟩,⟨Z1141,Z4748,(R (R Z7724 u30 30) u108 108),Z1141⟩,⟨Z2319,(R Z5573 u90 90),Z2319,Z2319⟩,⟨Z3095,(R Z6250 u30 30),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z452 65),Z4092,(R Z7120 u30 30),(R u65 Z452 65)⟩,⟨Z1395,(R Z4910 u96 96),Z1395,Z1395⟩,⟨(R u113 Z2528 113),(R Z5774 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3244 63),(R (R Z6455 u92 92) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z678,Z4362,Z7263,Z678⟩,⟨Z1783,Z5052,Z1783,Z1783⟩,⟨Z2690,(R (R Z5986 u30 30) u68 68),Z2690,Z2690⟩,⟨Z3452,Z6595,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R Z6817 u68 68),(R u65 Z29 65)⟩,⟨(R Z886 u20 20),Z4628,(R (R Z7634 u30 30) u92 92),(R Z886 u20 20)⟩,⟨(R u106 Z2115 106),(R Z5408 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2953 113),Z6158,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3886,(R Z6989 u30 30),(R u102 Z282 102)⟩,⟨(R u88 Z1218 88),(R Z4796 u86 86),(R Z7771 u108 108),(R u88 Z1218 88)⟩,⟨(R u106 Z2375 106),(R Z5605 u96 96),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3140 63),Z6298,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4142,(R Z7176 u92 92),Z512⟩,⟨(R Z1468 u30 30),(R Z4950 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2545 49),Z5824,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),(R (R Z6494 u30 30) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R Z4420 u90 90),(R (R Z7332 u30 30) u92 92),Z715⟩,⟨Z1815,Z5089,Z1815,Z1815⟩,⟨(R u113 Z2739 113),(R Z6019 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,(R Z6656 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R (R Z6858 u68 68) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z4692,(R (R Z7655 u92 92) u108 108),(R u84 Z950 84)⟩,⟨Z2189,Z5484,Z2189,Z2189⟩,⟨(R u106 Z2997 106),(R Z6186 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4006 u96 96),(R Z7048 u108 108),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),Z4834,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5664 u36 36),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3199 u30 30),(R Z6332 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z569,(R (R Z4258 u86 86) u90 90),Z7218,Z569⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z4983,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2596 49),Z5855,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3296 127),(R Z6531 u30 30),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4470 u96 96),(R (R Z7423 u30 30) u92 92),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),(R Z5149 u36 36),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,Z6050,Z2790,Z2790⟩,⟨Z3555,(R Z6688 u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z146,Z3813,(R Z6907 u98 98),Z146⟩,⟨Z1063,Z4726,(R (R Z7693 u30 30) u98 98),Z1063⟩,⟨Z2248,(R (R Z5540 u90 90) u96 96),Z2248,Z2248⟩,⟨(R u127 Z3051 127),Z6219,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4048,(R Z7097 u98 98),(R u88 Z393 88)⟩,⟨(R Z1314 u30 30),Z4877,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5726 u96 96),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3224,Z6414,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z622 15),(R Z4310 u86 86),(R Z7237 u92 92),(R u15 Z622 15)⟩,⟨(R Z1629 u30 30),(R Z5018 u36 36),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2658,(R Z5954 u68 68),Z2658,Z2658⟩,⟨Z3357,(R Z6556 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4516 u36 36) u96 96),(R Z7450 u98 98),(R u79 Z755 79)⟩,⟨Z1977,(R (R Z5327 u86 86) u90 90),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6091,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R Z6716 u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z6761 u68 68),(R u1 Z12 1)⟩,⟨Z811,(R Z4572 u36 36),(R Z7586 u30 30),Z811⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5378 u36 36) u86 86),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2912,(R Z6128 u30 30),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R Z6973 u92 92),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R Z4754 u90 90),(R Z7728 u30 30),(R Z1153 u24 24)⟩,⟨Z2343,(R Z5577 u90 90),Z2343,Z2343⟩,⟨Z3108,Z6260,Z3108,Z3108⟩⟩,⟨⟨Z470,Z4106,(R Z7127 u30 30),Z470⟩,⟨Z1401,Z4918,Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R Z5778 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),(R Z6472 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4378 u90 90) u96 96),(R Z7283 u108 108),(R Z694 u30 30)⟩,⟨(R Z1789 u36 36),Z5056,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2694,(R Z5994 u68 68),Z2694,Z2694⟩,⟨Z3460,Z6600,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R (R Z6826 u68 68) u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z4638,(R (R Z7639 u30 30) u92 92),(R u84 Z906 84)⟩,⟨Z2128,(R Z5415 u86 86),Z2128,Z2128⟩,⟨Z2961,Z6164,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z291 102),Z3955,Z7008,(R u102 Z291 102)⟩,⟨Z1236,(R Z4813 u90 90),Z7807,Z1236⟩,⟨(R u106 Z2380 106),(R Z5613 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3154 127),(R Z6306 u30 30),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4158,Z7189,(R u79 Z539 79)⟩,⟨Z1478,(R Z4966 u90 90),Z1478,Z1478⟩,⟨(R u49 Z2549 49),Z5828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),(R Z6500 u30 30),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,(R Z4428 u96 96),(R Z7341 u92 92),Z719⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z5107 u90 90),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2750,(R Z6024 u68 68),Z2750,Z2750⟩,⟨Z3517,Z6671,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R (R Z6877 u68 68) u108 108),(R u1 Z89 1)⟩,⟨Z969,Z4704,(R (R Z7673 u92 92) u108 108),Z969⟩,⟨Z2198,(R Z5509 u90 90),Z2198,Z2198⟩,⟨(R u106 Z3008 106),(R Z6192 u30 30),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4011 u36 36),(R Z7056 u92 92),(R u79 Z343 79)⟩,⟨Z1290,(R (R Z4849 u36 36) u96 96),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5683,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u30 30),Z6340,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z581,(R Z4266 u86 86),Z7223,Z581⟩,⟨(R (R Z1551 u86 86) u90 90),Z4990,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2609 49),Z5866,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3318,(R Z6536 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4482,(R (R Z7429 u92 92) u108 108),(R u79 Z743 79)⟩,⟨Z1911,(R Z5155 u36 36),Z1911,Z1911⟩,⟨(R Z2801 u86 86),(R Z6058 u30 30),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3566,Z6696,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3827,Z6914,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),Z4732,(R Z7697 u30 30),(R Z1071 u86 86)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5546 u36 36) u90 90),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3062 127),Z6224,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4062,Z7105,(R u1 Z415 1)⟩,⟨Z1355,Z4890,Z1355,Z1355⟩,⟨(R u49 Z2509 49),(R Z5730 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3228,Z6428,Z3228,Z3228⟩⟩,⟨⟨Z643,(R Z4326 u96 96),(R Z7244 u30 30),Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5031,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5959 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3378,(R Z6562 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R Z4534 u96 96),(R Z7481 u108 108),(R u15 Z760 15)⟩,⟨Z1990,(R (R Z5336 u86 86) u90 90),Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z6096,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,(R (R Z6726 u68 68) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R (R Z6768 u30 30) u68 68),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4577 u36 36),Z7604,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R Z5393 u86 86),Z2096,Z2096⟩,⟨(R u49 Z2929 49),Z6136,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z249,Z3876,(R Z6979 u92 92),Z249⟩,⟨(R u88 Z1159 88),Z4764,(R (R Z7736 u98 98) u108 108),(R u88 Z1159 88)⟩,⟨Z2348,(R Z5582 u90 90),Z2348,Z2348⟩,⟨(R (R Z3121 u92 92) u108 108),Z6280,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R Z484 u42 42),Z4116,(R Z7136 u98 98),(R Z484 u42 42)⟩,⟨Z1410,(R Z4939 u86 86),Z1410,Z1410⟩,⟨(R u113 Z2536 113),(R Z5782 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),(R Z6479 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,(R Z4400 u90 90),Z7288,Z703⟩,⟨Z1799,(R (R Z5078 u36 36) u86 86),Z1799,Z1799⟩,⟨(R u49 Z2712 49),(R Z6007 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3467,Z6615,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R (R (R Z6834 u30 30) u68 68) u108 108),(R u1 Z39 1)⟩,⟨Z936,Z4648,(R (R Z7643 u92 92) u98 98),Z936⟩,⟨(R u106 Z2172 106),Z5438,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2978,Z6170,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R Z7029 u108 108),(R u15 Z308 15)⟩,⟨Z1256,(R Z4820 u90 90),Z1256,Z1256⟩,⟨Z2384,Z5628,Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R Z6311 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4174,Z7196,(R u79 Z550 79)⟩,⟨Z1482,(R Z4973 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2569 113),Z5832,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R Z6518 u30 30),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z723,Z4448,(R Z7349 u30 30),Z723⟩,⟨Z1871,(R Z5113 u90 90),Z1871,Z1871⟩,⟨Z2768,Z6030,Z2768,Z2768⟩,⟨Z3531,(R Z6678 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z6890 u30 30),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4712,(R (R Z7681 u92 92) u108 108),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2212,(R Z5518 u90 90),Z2212,Z2212⟩,⟨(R u63 Z3023 63),Z6198,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z4028,(R Z7070 u92 92),Z353⟩,⟨Z1297,(R Z4857 u96 96),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5705,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z6348,Z3214,Z3214⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4276 u36 36) u86 86),(R (R Z7227 u30 30) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5008 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z5871,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,(R Z6546 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4498,(R Z7433 u92 92),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z5168,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2814 63),Z6068,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3578,Z6704,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z194,Z3831,(R Z6921 u30 30),Z194⟩,⟨Z1082,Z4738,(R Z7702 u30 30),Z1082⟩,⟨Z2295,(R (R Z5550 u36 36) u90 90),Z2295,Z2295⟩,⟨Z3073,Z6230,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R Z7109 u92 92),(R u65 Z434 65)⟩,⟨Z1366,Z4899,Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R Z5750 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),Z6438,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4331 u36 36),(R Z7248 u98 98),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5035,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2681,(R Z5964 u68 68),Z2681,Z2681⟩,⟨Z3413,(R Z6567 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z764 15),(R Z4542 u96 96),(R (R Z7567 u30 30) u92 92),(R u15 Z764 15)⟩,⟨Z2016,(R (R Z5341 u86 86) u96 96),Z2016,Z2016⟩,⟨(R u40 Z2862 40),Z6103,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3633,(R (R Z6736 u68 68) u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R Z6791 u68 68),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4582 u36 36),Z7629,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2108 u42 42),(R Z5403 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6150 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R Z6983 u30 30),(R Z270 u38 38)⟩,⟨Z1171,(R (R Z4788 u86 86) u96 96),(R (R Z7760 u98 98) u108 108),Z1171⟩,⟨Z2364,Z5596,Z2364,Z2364⟩,⟨(R u63 Z3125 63),Z6288,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4127 u86 86),Z7170,(R u106 Z498 106)⟩,⟨Z1447,(R Z4946 u86 86),Z1447,Z1447⟩,⟨Z2541,(R Z5786 u36 36),Z2541,Z2541⟩,⟨(R u127 Z3258 127),(R Z6488 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,(R Z4410 u90 90),Z7292,Z709⟩,⟨Z1810,(R Z5084 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2731 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,Z6620,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,(R (R Z6838 u30 30) u68 68),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4680,(R (R Z7649 u92 92) u98 98),(R Z940 u20 20)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5469 u36 36),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z2990 u42 42),Z6176,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3994 u90 90),Z7040,(R u15 Z318 15)⟩,⟨Z1273,(R Z4824 u90 90),Z1273,Z1273⟩,⟨(R u102 Z2388 102),Z5648,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3185,Z6318,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z557 79),Z4184,Z7201,(R u79 Z557 79)⟩,⟨Z1496,(R Z4977 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2576 113),Z5836,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3291 127),(R Z6524 u30 30),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4462,(R Z7390 u108 108),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R (R Z5138 u36 36) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),Z6035,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3540,(R Z6683 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z6901,(R u65 Z128 65)⟩,⟨Z1026,Z4720,(R Z7687 u92 92),Z1026⟩,⟨(R Z2237 u108 108),(R (R Z5534 u90 90) u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3037 63),Z6212,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4038,Z7079,(R u40 Z366 40)⟩,⟨Z1304,(R Z4864 u36 36),Z1304,Z1304⟩,⟨Z2454,(R (R Z5713 u36 36) u96 96),Z2454,Z2454⟩,⟨Z3220,(R Z6408 u30 30),Z3220,Z3220⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z4298 u86 86),(R (R Z7233 u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5013 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z5915 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3328,(R (R Z6551 u98 98) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4508,(R Z7440 u30 30),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5192,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6084 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,Z6710,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3854,(R Z6941 u108 108),(R u1 Z211 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4743,(R (R Z7707 u30 30) u108 108),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2314,(R Z5563 u90 90),Z2314,Z2314⟩,⟨Z3087,Z6242,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z446 65),(R Z4080 u96 96),(R Z7116 u92 92),(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),Z4903,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2524 49),(R Z5764 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),Z6448,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4350,(R Z7255 u98 98),(R u79 Z659 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5048,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u84 Z2686 84),(R Z5978 u68 68),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3434,(R Z6584 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z768 15),(R Z4550 u96 96),(R (R Z7573 u92 92) u108 108),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),(R Z5350 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),Z6110,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3641,(R Z6746 u68 68),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36036 ok36036)
