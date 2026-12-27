import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 7674647268860702900266) (lf 57349)) (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268019740704) (lf 1117015860944175200) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258181) (lf 107764958265412) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 1116982327450206224) (lf 882808888842813500) (lf 10403029131)) (node (lf 1053944578863022218) (lf 11274911784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140365) (lf 1004418175020449804) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 6789149491433807593480) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 6420223621556246741008) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 14227767348) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820741) (lf 108858027065380) (lf 6241820741) (lf 6241820741)) (node (lf 9298289549712696230074) (lf 8560117989505461846028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 954855485616750616) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 15033172044) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 114354578513968) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440927) (lf 1044926379994693668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1044936275599491120) (lf 1409359877)) (node (lf 100616656707719) (lf 8265006121918684200988) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565911115702338) (lf 74773166424072) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040927463) (lf 1044946171204460618) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000833945388945089052676) (lf 864791194952532022) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 9150539916047970631720) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 1004396185324437524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1044909887320358920) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 7084369458605781860368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 116555749425204) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112082825364) (lf 7785406500) (lf 117112082825364) (lf 117112082825364)) (node (lf 909407) (lf 801722100888141844) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615939732) (lf 136347495333912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001260109979) (lf 136353804124246) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218709) (lf 1004410480989077554) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326257) (lf 120952453464100) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 990902974870536240) (lf 2617319431)) (node (lf 57728185999399) (lf 1116978477548535836) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023109831) (lf 122604674252808) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 1044957723861254236) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13892722831) (lf 116559171977292) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446959) (lf 7822239238048180518958) (lf 62126769446959) (lf 62126769446959)) (node (lf 15034097870) (lf 936830092729516052) (lf 15034097870) (lf 15034097870)) (node (lf 16712130803) (lf 666609713886167052) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 7822347328837284118582) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 1044940128051331110) (lf 5839167513) (lf 5839167513)) (node (lf 8658034785) (lf 990873288056373268) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 15033171992) (lf 1269911) (lf 1269911)) (node (lf 4362575925) (lf 1008922871206674508) (lf 4362575925) (lf 4362575925)) (node (lf 1827023) (lf 1044940129259290680) (lf 1827023) (lf 1827023)) (node (lf 3506491) (lf 101162854842404) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098481635332) (lf 3359103) (lf 891810590539431986) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 11274715176) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314800843) (lf 860290892316508172) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 666607519426314248) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 837748699420622864) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319405306755432466) (lf 864791188308672564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056162730178) (lf 122606955348004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905708339384) (lf 8560054939110678544396) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698127515) (lf 783712100156669976) (lf 14698127515) (lf 14698127515)) (node (lf 66524279119897) (lf 123158187999296) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 1004423674591936554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 846758101591228436) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 116555749425176) (lf 6509830169) (lf 6509830169)) (node (lf 1135012671898730652) (lf 9150548944137946316878) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892581) (lf 122608163913788) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 127551134302244) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 846774590507466800) (lf 1106053)) (node (lf 30239724216359) (lf 10469408796) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194305118368) (lf 12818743391) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6778560549) (lf 1004418178912763974) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 123156241842200) (lf 945859283626115132) (lf 13624270987)) (node (lf 3288686605) (lf 119858042454056) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929465358) (lf 1044912086343999500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 6567806576947399835656) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161207443) (lf 783705503489703952) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 917556) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 122609103093796) (lf 5704818709) (lf 5704818709)) (node (lf 68727329235005) (lf 8560136003903971360780) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230797) (lf 1116985074618007576) (lf 121506572230797) (lf 121506572230797)) (node (lf 67623924883483) (lf 117661569302606) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057741) (lf 115455096930352) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260709) (lf 828755793682972708) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 990895278289027120) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 113260167282716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 882810539452432392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 122609103437898) (lf 16040911047) (lf 16040911047))) (node (node (lf 702640716170477700) (lf 1116992774085738550) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 8265123222106065813544) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 860285395295158292) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867061) (lf 8117396129536604045320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771907383428) (lf 9150404794865009737744) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957911) (lf 123152819290164) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151175) (lf 860285396503117862) (lf 5839151175) (lf 5839151175)) (node (lf 2056415) (lf 891794094777729044) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 954863182198259736) (lf 270363) (lf 270363)) (node (lf 9224227824150619963546) (lf 15033303136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 1004423675128807474) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326259) (lf 846774590507466788) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 990906273405468720) (lf 10134560903)) (node (lf 57727649128485) (lf 9150539909450900865052) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 105012755988492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 127556167565416) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892706439) (lf 113260637323342) (lf 13892706439) (lf 13892706439)) (node (lf 7583703081) (lf 105564793733166) (lf 7583703081) (lf 7583703081)) (node (lf 123159329751184) (lf 990873288258060308) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880279) (lf 801717702841630732) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893641) (lf 1008885487811264528) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136309) (lf 7822284280641524072506) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967253) (lf 105014769352746) (lf 8120967253) (lf 8120967253)) (node (lf 8657838145) (lf 6936777493816350752788) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 116553870311448) (lf 1237135) (lf 1237135)) (node (lf 8389140541) (lf 1008923970718318668) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 882810542942093372) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440961) (lf 936852081955274788) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 846777892800528440) (lf 92918464454789)) (node (lf 127555698237576) (lf 100066832859176) (lf 127555698237576) (lf 127555698237576)) (node (lf 981897982089117834) (lf 882782499154460684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913350884) (lf 801715503818375176) (lf 16913350884) (lf 16913350884))) (node (node (lf 720655664502898824) (lf 927820693310210064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 837769598262853778) (lf 864793387331960884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 105015306240036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 846753699786522636) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 954848888546885656) (lf 14698373275) (lf 14698373275)) (node (lf 66524279021593) (lf 963875879145537600) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855819) (lf 122606955954218) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 891794097865015316) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 117655261069336) (lf 10805813393) (lf 10805813393)) (node (lf 516155) (lf 8043744303011894837332) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3342663) (lf 1044926379994775590) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1044932977064558640) (lf 1138823)) (node (lf 30239724199943) (lf 1134992876326256668) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 1004384089891045384) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 108864469893190) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 819747502097350696) (lf 8117513256112264724548) (lf 1155085)) (node (lf 4094042149) (lf 138549740404776) (lf 4094042149) (lf 4094042149)) (node (lf 114912858300559) (lf 122604942688268) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 8560054936911655288840) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 95667175669776) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 117653516156980) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 122609640030244) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599005) (lf 8117450174931155845132) (lf 16980599005) (lf 16980599005))) (node (node (lf 103914654638221) (lf 100059182432280) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648939) (lf 119860995244116) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718491165) (lf 127550328922160) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211559) (lf 93466273333284) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 909834881834975280) (lf 4630814725)) (node (lf 26940786663461) (lf 10469900316) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276495052932) (lf 945830694914506760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1004423677276291154) (lf 15503777959) (lf 15503777959))) (node (node (lf 85771571798148) (lf 1116994973108994106) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664227982) (lf 9298275998224501112872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 860290892853379092) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187077582389332) (lf 8560136001704948105224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558702747780) (lf 7896071233846752313360) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669463) (lf 9150449851752004452406) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1004406082137194534) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023615) (lf 6789167512429386874900) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 954868679756480536) (lf 778267) (lf 778267)) (node (lf 4362575931) (lf 954876376337989708) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 105015306780722) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 990889780730806308) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 115456506216496) (lf 13355835527)) (node (lf 31339370061833) (lf 7084333443002902364200) (lf 31339370061833) (lf 31339370061833)) (node (lf 58829174317131) (lf 860280996711710732) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080077480) (lf 630578717038575624) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 26939175837705) (lf 123156241973344) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446953) (lf 116559910174766) (lf 62126769446953) (lf 62126769446953)) (node (lf 102158438020456222141603906) (lf 1044957719029415956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 1044912086343516172) (lf 2039929) (lf 2039929))) (node (node (lf 84626873552489231146975240) (lf 954842293356625936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 954865381221695546) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248956272724) (lf 882810541734133802) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3219847) (lf 8560090972305744085012) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 7516815384) (lf 1826959) (lf 1826959)) (node (lf 8389107741) (lf 1117012562409111628) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 909830485197799484) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 103361878130724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92368171745412) (lf 819744752043212816) (lf 8560172056890246201400) (lf 92368171745412)) (node (lf 3959775243) (lf 8043618178033072422952) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921925) (lf 1004411577950584844) (lf 44535388921925) (lf 44535388921925)) (node (lf 2064612) (lf 909801896485879816) (lf 2064612) (lf 2064612))) (node (node (lf 936836693155233928) (lf 1134986279256260624) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 12885426228) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 122607894986788) (lf 7852433491) (lf 7852433491)) (node (lf 16980599019) (lf 990868890009862156) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 85769423388696) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297257) (lf 954868681635692608) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 105015977410608) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 990873289667346452) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 1135026961187029016) (lf 15100813457) (lf 15100813457)) (node (lf 1564859) (lf 9298276022413756923988) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 945863686705791044) (lf 1892515) (lf 1892515)) (node (lf 3260747) (lf 8560199068592405823526) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 909828284765110320) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 102265050841116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 860278797419986952) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1004417079669555274) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 11678277678) (lf 8117504252211544850506) (lf 1946296333)) (node (lf 1351112876781551628) (lf 1116985074618302504) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 8781650092566125297862) (lf 860278798225293332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 882780298319101960) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 79169937899536) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 981897974504865844) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 127556167467044) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056863) (lf 945832895347048460) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 116553870114840) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393259) (lf 138552693194836) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 1004403883919212594) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375405) (lf 107756703318052) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 1044942872669356080) (lf 10000375941)) (node (lf 31339370061863) (lf 954848888547278876) (lf 31339370061863) (lf 31339370061863)) (node (lf 12027736550504854511682) (lf 1044909887320743944) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 115461539659858) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301985295) (lf 1335372) (lf 5301985295) (lf 5301985295)) (node (lf 3288719377) (lf 11677368366) (lf 3288719377) (lf 3288719377)) (node (lf 12396644407632502292496) (lf 1004410478975811604) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 112434676557187076642734132) (lf 8560226073697495678984) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159251) (lf 116557896908816) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 12214730806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 1004413778718703654) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1126035162746568894) (lf 882786895388868628) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1319063) (lf 622616) (lf 1319063) (lf 1319063)) (node (lf 33539064504349) (lf 1117005965339246668) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 882806688410271800) (lf 778319) (lf 778319)) (node (lf 3277113) (lf 882806686598234148) (lf 3277113) (lf 3277113)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 6936804531906789441586) (lf 22541666230281)) (node (lf 101716168335497) (lf 783718701655769128) (lf 101716168335497) (lf 101716168335497)) (node (lf 99739700883462732043010058) (lf 122604942131212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056427) (lf 6272559592575707807752) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849072140) (lf 756683904919994384) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 1008901980485681198) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 105014500835364) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131065) (lf 765688905688498188) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107389979) (lf 9298167898639304491024) (lf 6107389979) (lf 6107389979)) (node (lf 35737953542169) (lf 8043735281518988918842) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 1004411579963850794) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7674674278363839266836) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 1008919572671741976) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472861) (lf 1135030259721961548) (lf 139101174472861) (lf 139101174472861)) (node (lf 843843) (lf 1004423675799896124) (lf 843843) (lf 843843)) (node (lf 3260741) (lf 1044946171204288548) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 954852740864573456) (lf 7748569360841078079544) (lf 2885787659)) (node (lf 102816082649227) (lf 7896071247040891846696) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 936825694683004940) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 74774575611912) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 8043483056850111528976) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 1116998268757737524) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995624981) (lf 107764957872164) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 6936804511016068513804) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 837761893560287256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136352328261814) (lf 13825065036) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555816989) (lf 122608700391472) (lf 53332555816989) (lf 53332555816989)) (node (lf 3391773) (lf 828753594659684388) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 136347495825432) (lf 352291) (lf 352291)) (node (lf 35738222010417) (lf 9150593984532266614870) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 1004423676336767044) (lf 1990851) (lf 1990851)) (node (lf 3244369) (lf 882798990016774186) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 7674674290458467172394) (lf 155653)) (node (lf 3557105701) (lf 783712104586002460) (lf 3557105701) (lf 3557105701)) (node (lf 106115557171361) (lf 12818571300) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258149) (lf 107759924928580) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 10939170840) (lf 7674737350748855124028) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 113260972589096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458639373) (lf 990868890211549196) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 7674593206973476683784) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 7084306408210998558736) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 14362001460) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852499029) (lf 122608834625572) (lf 7852499029) (lf 7852499029)) (node (lf 2072701) (lf 828739305035202572) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 963862685005709336) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064487979) (lf 917580) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 114362027737136) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490079) (lf 91267250044964) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 101162854842416) (lf 2483101701)) (node (lf 100617059360903) (lf 864776897878818844) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918561476612) (lf 860285394489851912) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577798375) (lf 1044957722653294666) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 927841589735833654) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 9298113868637915480104) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 105013292957716) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 7674647250169005228040) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237060) (lf 100065222246416) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 1135023662652096564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 14966226980) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 115457138689183988937637950) (lf 828743699055018004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 864791188308672536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7010609527555859234970) (lf 123159932829786) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 891817741525762098) (lf 123709890928797) (lf 123709890928797)) (node (lf 3162419) (lf 127550328537124) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 1044946171204288560) (lf 4764803079)) (node (lf 57727112241161) (lf 1134992876326453276) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575865442498) (lf 860268902083624972) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 120959097798748) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745222795) (lf 116561319460940) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 819750797209681966) (lf 62125695688721) (lf 62125695688721)) (node (lf 123159329751184) (lf 945860935041040404) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130791) (lf 747674506507878412) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 138548129792016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 954863184077553718) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967255) (lf 105014501474342) (lf 8120967255) (lf 8120967255)) (node (lf 8658034753) (lf 1044916484390125588) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 917528) (lf 1269903) (lf 1269903)) (node (lf 35738221977629) (lf 116555749425228) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 105015709433912) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 882808885621522468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098951421958) (lf 3383707) (lf 936846586813218866) (lf 9740061028098951421958)) (node (lf 127555698237606) (lf 1008898681950601256) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410416439435) (lf 846753702135431180) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 747672307484622856) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 864770297587499024) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619585683) (lf 12214255668) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 12818186276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712122552) (lf 765688910251900940) (lf 16712122552) (lf 16712122552))) (node (node (lf 12550627475) (lf 864776894657298456) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 12885819456) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 1044928579018416170) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 7748515297854340235284) (lf 3326217) (lf 3326217))) (node (node (lf 4362346513) (lf 1117009263874179096) (lf 4362346513) (lf 4362346513)) (node (lf 138551150198940) (lf 9150593980134220103758) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 828753594659766310) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 882803388063301680) (lf 1138821)) (node (lf 30239321546759) (lf 85767007666204) (lf 30239321546759) (lf 30239321546759)) (node (lf 106115624304800) (lf 860264503768612872) (lf 106115624304800) (lf 106115624304800)) (node (lf 1908965) (lf 1004423676470984774) (lf 1908965) (lf 1908965))) (node (node (lf 11476885643) (lf 10939662360) (lf 7674755369545411149892) (lf 11476885643)) (node (lf 4093992997) (lf 123156577386536) (lf 4093992997) (lf 4093992997)) (node (lf 100949364644900102929432590) (lf 1044957718492545036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323209264) (lf 6789167505832317108232) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12013756563) (lf 6715398548333900709904) (lf 12013756563) (lf 12013756563)) (node (lf 64325524332597) (lf 16643981364) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852433429) (lf 114355585286180) (lf 7852433429) (lf 7852433429)) (node (lf 14020102025499227619388) (lf 846753703544717324) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 88521223348365) (lf 95661001654296) (lf 88521223348365) (lf 88521223348365)) (node (lf 94902964506261946789871642) (lf 123159127523406) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555702301) (lf 122609640030256) (lf 53332555702301) (lf 53332555702301)) (node (lf 3309861) (lf 846770192460890148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 1044938474622779440) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 116558702215196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125358554259650) (lf 1004410478170505224) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911015) (lf 945870277333106768) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174300680324) (lf 927843788759089210) (lf 79174300680324) (lf 79174300680324)) (node (lf 855780147877691534) (lf 1008898683024703528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 1004400583371014164) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306044981) (lf 8560117987306438590472) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 116558702747794) (lf 837748703044780048) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669491) (lf 7822257256844736544822) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1004400584578973734) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 936830091722522644) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 1116992771199516696) (lf 270351) (lf 270351)) (node (lf 9224227823600260169882) (lf 136354475212896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197329564) (lf 1044940128856637490) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375413) (lf 882803388063301668) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 1044949469739221040) (lf 11208302727)) (node (lf 31338833158153) (lf 8043744272225569259548) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 76972189581324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 127551134302303) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892968591) (lf 1135020366734786638) (lf 13892968591) (lf 13892968591)) (node (lf 4362477585) (lf 864786791067549742) (lf 4362477585) (lf 4362477585)) (node (lf 15034097808) (lf 1004423673115541524) (lf 15034097808) (lf 15034097808)) (node (lf 16577781975) (lf 828739301008506892) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 79172354015248) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558569) (lf 9298023806540972556346) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510256153) (lf 93464864096298) (lf 6510256153) (lf 6510256153)) (node (lf 3162371) (lf 7231925398996240449556) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 117653516156952) (lf 1564823) (lf 1564823)) (node (lf 68723839311901) (lf 1117010363385823308) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 882808887433527356) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473729) (lf 945859281344233508) (lf 3473729) (lf 3473729)))) (node (node (node (lf 756683911430455428) (lf 89619861536784) (lf 7453367412465659838520) (lf 756683911430455428)) (node (lf 1400875) (lf 8264961092519480180776) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 1004410478438940684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1917156) (lf 828737101985251336) (lf 1917156) (lf 1917156))) (node (node (lf 7674566190327676371080) (lf 1008885487810838544) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1089973376620322978) (lf 12482723892) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 122607492284452) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 882782497342357516) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 963856087935844376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94300641405253634983526424) (lf 1008911876090331200) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029675162) (lf 105015306240048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522833) (lf 936830094138802196) (lf 3522833) (lf 3522833))) (node (node (lf 12953329821) (lf 1117010363385823256) (lf 12953329821) (lf 12953329821)) (node (lf 516151) (lf 8265123246295321624660) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3162443) (lf 7674674288259443916838) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 97864319909936) (lf 1204359)) (node (lf 56628540203047) (lf 819740899189112860) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 105012487553032) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 108859436556358) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957195) (lf 837761900606865448) (lf 945863681672626244) (lf 1140957195)) (node (lf 3288637453) (lf 954855485617045544) (lf 3288637453) (lf 3288637453)) (node (lf 131405666967751) (lf 105013292859412) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679251) (lf 765686711228645384) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004497941) (lf 783705507516235792) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 119852807847988) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 120959097602084) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598973) (lf 7674755338759085572108) (lf 16980598973) (lf 16980598973))) (node (node (lf 121506840682637) (lf 105557411659800) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399648923) (lf 123159530176596) (lf 103916399648923) (lf 103916399648923)) (node (lf 105181121531399715726983244) (lf 12818743344) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3309863) (lf 97859890708516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 936856480001851440) (lf 9463472261)) (node (lf 31338833174565) (lf 136349911810076) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1044950575089516626) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 819750793317351470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 1004406080929234964) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187077582258228) (lf 846751504521461768) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3691192343) (lf 864770300809052176) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 12214435894) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 882810541465698342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1958111) (lf 801722100888240148) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 1008911876090232856) (lf 778255) (lf 778255)) (node (lf 35738222026781) (lf 981897974504865868) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 97864320278578) (lf 794719) (lf 794719)) (node (lf 3424567) (lf 1044932977064558628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 1044956066809086000) (lf 11208417415)) (node (lf 57728186064937) (lf 95668786282536) (lf 57728186064937) (lf 57728186064937)) (node (lf 58829979623499) (lf 765688908842614796) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 630578717843881992) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 1117015863829921888) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695639569) (lf 123156980039726) (lf 62125695639569) (lf 62125695639569)) (node (lf 102157552558725185994768402) (lf 105013293514772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8658034805) (lf 76973598867468) (lf 8658034805) (lf 8658034805))) (node (node (lf 1269787) (lf 8265123208911926280208) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 963872580610654266) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549291054145634328) (lf 882798991828877354) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3285391) (lf 801722105317441556) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 136347495530520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115557187741) (lf 1135026961187029068) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 936852082962071612) (lf 942181) (lf 942181)) (node (lf 3178821) (lf 1044942872669356068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368641532038) (lf 837759150552727568) (lf 882806689819557944) (lf 92368641532038)) (node (lf 7181131819) (lf 8264979106917989695528) (lf 7181131819) (lf 7181131819)) (node (lf 51132727140427) (lf 909832137485139980) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 936823494652755976) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155217544) (lf 6420169578360718196752) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538930286643) (lf 105558217064500) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704933397) (lf 105015977410596) (lf 5704933397) (lf 5704933397)) (node (lf 16980599003) (lf 1044912086343614476) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 1134992876326060056) (lf 51129237020685) (lf 51129237020685)) (node (lf 136902151184553) (lf 9150539929242110165056) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555817045) (lf 122608163455024) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326229) (lf 1044916485195890708) (lf 3326229) (lf 3326229))) (node (node (lf 15101075617) (lf 123152819290136) (lf 15101075617) (lf 15101075617)) (node (lf 1564855) (lf 8265123247394833252438) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 945863680263340100) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 8560226090190170095654) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 936849882931986480) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 9297996768450533867548) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 1004393985495842824) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 945866978798223434) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 116559171977268) (lf 1044949470544724048) (lf 42333143965709)) (node (lf 1351112876378849292) (lf 8265069178910537269288) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 8191291231262545068174) (lf 1004393986301149204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 909801896485978120) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 954842291477315600) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93089501971846011145191444) (lf 963886874261880884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 127550328922148) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007735) (lf 1044912087149379596) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 117653515960344) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 119861129461846) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766869) (lf 860290894866645042) (lf 139103053766869) (lf 139103053766869)) (node (lf 3457325) (lf 108856349163556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 107759924707376) (lf 13221601413)) (node (lf 26940786663433) (lf 963856087936237596) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027664488512300269574) (lf 1044957718224109576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 115456506323026) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956875) (lf 14228414548) (lf 9731956875) (lf 9731956875)) (node (lf 7583703087) (lf 954858784151732270) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226540220432) (lf 891817739512496148) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 990866692597579784) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 119856431841296) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 963870381587398710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 945860936248999974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 909808493555744788) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 14227767320) (lf 1319055) (lf 1319055)) (node (lf 68723570860085) (lf 1135020364117164108) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 1004411580903374904) (lf 1843423) (lf 1843423)) (node (lf 3359035) (lf 936849882931986468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 828760195756130354) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 819747494782468136) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291179273090748661770) (lf 860285394758287372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925323) (lf 666607514862911496) (lf 1925323) (lf 1925323))) (node (node (lf 79724190736521) (lf 783705503086870544) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 95665028431918) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211795902611) (lf 122606686879780) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121032761) (lf 6789167508031340363788) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537361555) (lf 1116971880479064080) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023605) (lf 12885524544) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 936842187357421610) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178761) (lf 7748461254658811691028) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 113257214492696) (lf 6509830173) (lf 6509830173)) (node (lf 105565801365660) (lf 136347495825484) (lf 105565801365660) (lf 105565801365660)) (node (lf 843811) (lf 1044938474623066172) (lf 843811) (lf 843811)) (node (lf 3293509) (lf 1044949469739221028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 954870333050617872) (lf 8560226100085774745656) (lf 5033271307)) (node (lf 837765199679471754) (lf 8265006128515753967656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688525) (lf 1004417075508805644) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 6272640657369000624136) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 8264843985735028801552) (lf 5570256915) (lf 5570256915)) (node (lf 33538661834789) (lf 1135012667535654964) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158341) (lf 107758515421220) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 7231952416195958210572) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 864783491727163416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136351858475176) (lf 14227767372) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398294605) (lf 122608834625584) (lf 51133398294605) (lf 51133398294605)) (node (lf 3490077) (lf 882796790993436708) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 92369446043676) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 9298167937122211463254) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 1044942878508122180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293521) (lf 936842186350526506) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 7674692304856976687146) (lf 155655)) (node (lf 88255274414891845003001860) (lf 837755296490618908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118368) (lf 122606687084582) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 122608700784708) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 100066497314840) (lf 8560226102284798001212) (lf 13624254603)) (node (lf 3288686629) (lf 116559507521576) (lf 3288686629) (lf 3288686629)) (node (lf 1695823) (lf 1004423672578670604) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8560036922513145774088) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161191059) (lf 92368640737296) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 14630469684) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820693) (lf 111063492804644) (lf 6241820693) (lf 6241820693)) (node (lf 68727732084829) (lf 7231970430594467725324) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572230805) (lf 1008898681950502936) (lf 121506572230805) (lf 121506572230805)) (node (lf 32439015923739) (lf 16643981388) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767885) (lf 114355585286192) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178789) (lf 93461709930532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 882808885621522480) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 9298023790048298139676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940561512599404548) (lf 1004400582565707784) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 111063493148746) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 1008906383028650038) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 8265105207707556298792) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 81370236190740) (lf 53331750412365) (lf 53331750412365)) (node (lf 1126035163082014898) (lf 801715508247674888) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 117108525670547) (lf 819734302119346192) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 1008923970718318644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960574849172) (lf 1004396186532397094) (lf 120960574849172) (lf 120960574849172)) (node (lf 2056439) (lf 846758097832935444) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 12214255640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150620029098) (lf 14630649946) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 1004411580500721714) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195187) (lf 7785021476) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 111058459639856) (lf 4765048839)) (node (lf 31339370061861) (lf 8265096193911231774748) (lf 31339370061861) (lf 31339370061861)) (node (lf 963883583311200390) (lf 666609717040283660) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835899561) (lf 120954064461916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892706443) (lf 981897979403911246) (lf 13892706443) (lf 13892706443)) (node (lf 4362477609) (lf 7822257252446690033710) (lf 4362477609) (lf 4362477609)) (node (lf 14027440272) (lf 945837291984273428) (lf 14027440272) (lf 14027440272)) (node (lf 16712130775) (lf 765688905285795852) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619751945) (lf 927820693310636048) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813353) (lf 9150539923744552026166) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272537) (lf 91267250511910) (lf 6510272537) (lf 6510272537)) (node (lf 8657969249) (lf 81371645476884) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 16643981336) (lf 1564827) (lf 1564827)) (node (lf 68723839311925) (lf 1117009263874179148) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095471648) (lf 101162855161912) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 891816085010481188) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421956) (lf 3408255) (lf 1044932977870307378) (lf 9740061028098951421956)) (node (lf 127554691580040) (lf 92366493351976) (lf 127554691580040) (lf 127554691580040)) (node (lf 129206509461643) (lf 1004406080392364044) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 765686706262540296) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817677) (lf 9663873040) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213631667) (lf 954863182198259764) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 6375735332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905708339384) (lf 801717702841729036) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698111123) (lf 10469212184) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023593) (lf 136352327729216) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139091) (lf 105014769909802) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326221) (lf 8117450179329202356244) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 981902372551442456) (lf 6509830161) (lf 6509830161)) (node (lf 138551351550108) (lf 1117005965339525198) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 846767993437683750) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 936846584397054000) (lf 1204357)) (node (lf 56628540153895) (lf 954848888547082268) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115624272032) (lf 630578720997998600) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638241477) (lf 1044943978019749958) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 927831143905607708) (lf 8117477227315245695044) (lf 13624500363)) (node (lf 2885984269) (lf 11275206696) (lf 2885984269) (lf 2885984269)) (node (lf 114912858300615) (lf 105012756643852) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323012656) (lf 6936741458422261956616) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14161240211) (lf 6862972500923845558288) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 113254932774964) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 115461539381284) (lf 64327672045637) (lf 64327672045637)) (node (lf 14020102025499227422780) (lf 7453367388276404027404) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914654638229) (lf 11677319192) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550665754) (lf 13825343566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 120959097602096) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326245) (lf 936842186350477348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 103361878130736) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 117658213859356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561454579844) (lf 1004411577682149384) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577781959) (lf 990906273606893648) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771571798154) (lf 1008908582051905594) (lf 85771571798154) (lf 85771571798154)) (node (lf 1071961176664260774) (lf 9150593959243499175976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 860288693830090772) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528305913909) (lf 7231970428395444469768) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558232961156) (lf 105562780467216) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 860288695038050342) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 1044916484390027284) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 12885426200) (lf 778273) (lf 778273)) (node (lf 1548349) (lf 16643981424) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 1044932977064927282) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3391797) (lf 891810587452260388) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 114356994572336) (lf 13355786375)) (node (lf 57728185999397) (lf 8265105201110486532124) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 122604942032908) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 127558315049064) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 117658683834454) (lf 1187857) (lf 1187857)) (node (lf 7583834161) (lf 8265006131814288850990) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 1044940126843371540) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 846753699786424332) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797321) (lf 9150512881256066826256) (lf 2214797321) (lf 2214797321)) (node (lf 35737953558553) (lf 119859250413626) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120868889) (lf 860285396771553322) (lf 8120868889) (lf 8120868889)) (node (lf 3187075) (lf 7305712375291212873748) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 119852807847960) (lf 1826967) (lf 1826967)) (node (lf 4094074909) (lf 1135024762163740748) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714698912) (lf 1004410481660166204) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506497) (lf 990895278289027108) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79174032212100) (lf 756694357259911184) (lf 7674728341350577111096) (lf 79174032212100)) (node (lf 3959808043) (lf 9150404808059149271080) (lf 3959808043) (lf 3959808043)) (node (lf 1053962173196812426) (lf 891817738975625228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2064618) (lf 846751500763168776) (lf 2064618) (lf 2064618))) (node (node (lf 936828446616682632) (lf 79172353589264) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089971177395601554) (lf 954865381221548084) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 105015708942372) (lf 6241820755) (lf 6241820755)) (node (lf 8255135803) (lf 909804095509233676) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 981870486713761816) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 105560633081920) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029609626) (lf 122607492284464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 8117513229723985657876) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 1008926169741606936) (lf 15100813469) (lf 15100813469)) (node (lf 516143) (lf 9150566961834990714964) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 936856481008582724) (lf 1990887) (lf 1990887)) (node (lf 3195211) (lf 8560118003799113007142) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 846777889042399280) (lf 1335431)) (node (lf 56628003266567) (lf 7822239228152575868956) (lf 56628003266567) (lf 56628003266567)) (node (lf 680003) (lf 74773166325768) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 122608835002438) (lf 7986815079) (lf 7986815079))) (node (node (lf 1946263563) (lf 1008898686447255592) (lf 990899677946413124) (lf 1946263563)) (node (lf 4094042125) (lf 1008898681950797864) (lf 4094042125) (lf 4094042125)) (node (lf 131405532717255) (lf 81370236092436) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 828737101985349640) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 9297942718657935556624) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299813) (lf 123151745384500) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330785989) (lf 120952655151140) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980353213) (lf 8117477196528920117260) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386137229) (lf 426008) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393267) (lf 14227996756) (lf 138001394393267) (lf 138001394393267)) (node (lf 105180088500219139439820828) (lf 7785406512) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326247) (lf 101158828245028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 945863679390810160) (lf 10000343173)) (node (lf 22542605918217) (lf 138548935098396) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834057990151) (lf 990866691188293640) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129454243881) (lf 1044950569250971730) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3154255887) (lf 1008911880586788928) (lf 3154255887) (lf 3154255887)) (node (lf 3288719401) (lf 837765192095268910) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192721) (lf 882810540257738772) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434528969722038816768052) (lf 8560199052099731406856) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838675991) (lf 9150449830861283524624) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 116560447045686) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 1004410480183771174) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1958079) (lf 828743699055116308) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 105560632983576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 1008919572671742028) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 122607492825138) (lf 778331) (lf 778331)) (node (lf 3506487) (lf 97864319909924) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 120954064437296) (lf 13356032135)) (node (lf 57727649128457) (lf 783718699239850024) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979639883) (lf 105012756086796) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 6936606350433440595976) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398537) (lf 136350381572208) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446929) (lf 11677859886) (lf 62126769446929) (lf 62126769446929)) (node (lf 102158438002440724053245970) (lf 81371645861908) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131113) (lf 8560036924712169029644) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959660571) (lf 9298140877041540218896) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136281) (lf 1008908577555447866) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900407449786155032) (lf 1004410480452206634) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3293443) (lf 6936804515414115024916) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 954876376337989656) (lf 2214830105) (lf 2214830105)) (node (lf 139101174472891) (lf 123152819290188) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 945859282216828988) (lf 876647) (lf 876647)) (node (lf 3195205) (lf 107759924707364) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92368641532036) (lf 864780748316999696) (lf 7674737348549831868472) (lf 92368641532036)) (node (lf 32438747488267) (lf 105564391079976) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535388921869) (lf 909804096918732812) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 990866690986508296) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 954868679756480564) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995625029) (lf 103360468844580) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 76973598965772) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 92362466721816) (lf 51131384569877) (lf 51131384569877)) (node (lf 105565532897448) (lf 963875880890449984) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817037) (lf 107764957872176) (lf 53332555817037) (lf 53332555817037)) (node (lf 3424537) (lf 765703198936973348) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 1117015860944044056) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 9150566962934502342742) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1004418178778546244) (lf 1925315) (lf 1925315)) (node (lf 3490127) (lf 828755793683021866) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 945857082320945200) (lf 1089541)) (node (lf 96218610196615) (lf 105563585773596) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 860280996443275272) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 990902975072010314) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167521805) (lf 123156241842228) (lf 5167521805) (lf 5167521805)) (node (lf 1433647) (lf 7896161319033439420456) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 860280997248581652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 936823494652854280) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237074) (lf 1008885487811067920) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 981901273039798324) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 127558314950692) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007711) (lf 765693303332306964) (lf 1007711) (lf 1007711))) (node (node (lf 6936696433977169445004) (lf 123151745187864) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816351084699) (lf 123159664394326) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 1004406082942500914) (lf 121510733455517) (lf 121510733455517)) (node (lf 3359023) (lf 111055640854564) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 936857579513495600) (lf 13221666949)) (node (lf 57727649128487) (lf 981870486714155036) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027736546106338197510) (lf 105012488208392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 122609640308818) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956871) (lf 15033720928) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622121) (lf 95665028235310) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473473078771728) (lf 1004411578487455764) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147447) (lf 666609713080860684) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 123154966773776) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 1008906378532192310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 1004418176765280294) (lf 6510272597) (lf 6510272597)) (node (lf 8658067553) (lf 936830091722620948) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 14362001432) (lf 1564833) (lf 1564833)) (node (lf 4094124061) (lf 963886874261880908) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 909828286174543928) (lf 1827035) (lf 1827035)) (node (lf 3391803) (lf 990893079265738788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 846774594265645106) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 837761893560385576) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233316286277107722) (lf 860288693293219852) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925291) (lf 6567707497755597504520) (lf 1925291) (lf 1925291))) (node (node (lf 114908697059469) (lf 79168327057424) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225878470707) (lf 8043735274921919152174) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 105014769303588) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456441) (lf 6936741460621285212172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 1134986279256981520) (lf 10537361547) (lf 10537361547)) (node (lf 31339638497305) (lf 116561118134336) (lf 31339638497305) (lf 31339638497305)) (node (lf 67626206978123) (lf 945860936517435434) (lf 67626206978123) (lf 67626206978123)) (node (lf 3211529) (lf 828743703081713684) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 1117005965339246616) (lf 2214797329) (lf 2214797329)) (node (lf 138551351550138) (lf 8265105228598277226574) (lf 138551351550138) (lf 138551351550138)) (node (lf 942187) (lf 105015977869372) (lf 942187) (lf 942187)) (node (lf 3342661) (lf 114356994572324) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 1008895936393117712) (lf 936849885348102200) (lf 5033517067)) (node (lf 1053944579064422562) (lf 864783494948585512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132727140421) (lf 945860934504169484) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 747672308155727880) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 702640714223419408) (lf 5570453523) (lf 5570453523)) (node (lf 33538661834773) (lf 622644) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 122608700391460) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 7453313345080875483148) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 11274616856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116998273120780456) (lf 14362001484) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398294557) (lf 111063492804656) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522845) (lf 909818389160312868) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 8264898035527627112476) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 1117010363386036310) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 1044942872669577284) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 1044928579018031146) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 828760191729549360) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 864776894657495068) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 122607492390962) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 1004413780866187334) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 102265520603160) (lf 936852084371357756) (lf 11476787339)) (node (lf 4094042155) (lf 117659019165736) (lf 4094042155) (lf 4094042155)) (node (lf 44535523139655) (lf 1044940126306500620) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129454063665) (lf 765686706665242632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 756683909751963664) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 15033172020) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852433477) (lf 111057050353700) (lf 7852433477) (lf 7852433477)) (node (lf 70926889558109) (lf 7674692288364302270476) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914386186381) (lf 92366493253656) (lf 103914386186381) (lf 103914386186381)) (node (lf 67623924949035) (lf 116562057658446) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 122609505796144) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195173) (lf 801734195516096548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 936852081955274800) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 10469605404) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940565910645915652) (lf 1004406080123928584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 111058459811914) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 100066497790006) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 963862686750916648) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434573) (lf 122605479002132) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867093) (lf 7674674271766769500168) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670533) (lf 819734304535265296) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 1008926169741606964) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 105014500917286) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 882786895388770324) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 100060658843672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 136354072559706) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 1004418177570586674) (lf 139103053717661) (lf 139103053717661)) (node (lf 3309875) (lf 828760191729549348) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 945870276460675120) (lf 9597689991)) (node (lf 26940786647049) (lf 954848890426392604) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 1004384090159480844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 122610311397468) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11745222791) (lf 1008919577168183374) (lf 11745222791) (lf 11745222791)) (node (lf 3288670225) (lf 837765195719196718) (lf 3288670225) (lf 3288670225)) (node (lf 123159329751184) (lf 1004418175557320724) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130743) (lf 76969035464716) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 954842291477512208) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 105565599039546) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120885273) (lf 122606687518758) (lf 8120885273) (lf 8120885273)) (node (lf 8657969217) (lf 6789203541226405904404) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 113254932774936) (lf 1826971) (lf 1826971)) (node (lf 4362575901) (lf 981902372551442508) (lf 4362575901) (lf 4362575901)) (node (lf 123709890896033) (lf 122607895478328) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375425) (lf 909830483788398628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 7674692312553558081592) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 7084369471799921393704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1053962173398212802) (lf 882810539720867852) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913350884) (lf 74770012209160) (lf 16913350884) (lf 16913350884))) (node (node (lf 114909770817673) (lf 79169937670160) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 1116992771199516724) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 14965669924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712007864) (lf 828739301008605196) (lf 16712007864) (lf 16712007864))) (node (node (lf 12550627467) (lf 85767007469592) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023577) (lf 927847081589702720) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 93466273767466) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 882786898610257940) (lf 3457297) (lf 3457297))) (node (node (lf 6510092321) (lf 1008923970718318616) (lf 6510092321) (lf 6510092321)) (node (lf 532543) (lf 1135020364117442638) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 936839987327270950) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 990889780730806320) (lf 1335429)) (node (lf 56627600613383) (lf 85769423585308) (lf 56627600613383) (lf 56627600613383)) (node (lf 565315) (lf 860268901815189512) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 1044943972181205062) (lf 1876165) (lf 1876165))) (node (node (lf 7453250302387237781643) (lf 92369915904040) (lf 8117504248913009967172) (lf 7453250302387237781643)) (node (lf 4093992973) (lf 136350717116456) (lf 4093992973) (lf 4093992973)) (node (lf 131405666967755) (lf 76973599350796) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991730552880) (lf 7305676339897124077576) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161436819) (lf 7084333429808762830864) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864357) (lf 116553870311476) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 115455096930340) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020102025498824769596) (lf 7674728317161321299980) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121506840682645) (lf 95665028186136) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550600218) (lf 117661971955796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 122610311200816) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162407) (lf 1044928579017981988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 891820483057057840) (lf 4630683653)) (node (lf 1384489) (lf 123155772080156) (lf 1384489) (lf 1384489)) (node (lf 125357547602052) (lf 909801897895477256) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 1044957723055947856) (lf 16577781927) (lf 16577781927))) (node (node (lf 85771370446980) (lf 102265521045562) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260750) (lf 9298167911833444024360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 1004403881905946644) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329169461) (lf 7674692286165279014920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 7822284257551779889168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1004403883113906214) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023647) (lf 81371645378580) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 105558217064472) (lf 221207) (lf 221207)) (node (lf 35738222026805) (lf 16912449648) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 1044957721042681906) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359031) (lf 936846584397053988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 990907372917112880) (lf 11208351879)) (node (lf 57727112224777) (lf 8265123215508996046876) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 1004393985764278284) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093864) (lf 5460866824533992112136) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 18143082815497) (lf 119857707090010) (lf 18143082815497) (lf 18143082815497)) (node (lf 7583703057) (lf 864786793483468846) (lf 7583703057) (lf 7583703057)) (node (lf 50033618214931) (lf 1044916484390510612) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 936825693676011532) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3825410057) (lf 9298086833846011674640) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023607) (lf 123157785346106) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967193) (lf 860288695306485802) (lf 8120967193) (lf 8120967193)) (node (lf 3195139) (lf 7674647256766074994708) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 123151745384472) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 1008926169741606988) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709957996704) (lf 1004411581171810364) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522881) (lf 1044938474622779428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756683911430455428) (lf 89619861766160) (lf 7748515317645549535288) (lf 756683911430455428)) (node (lf 7181033515) (lf 102265856147496) (lf 7181033515) (lf 7181033515)) (node (lf 8634058124478159274122) (lf 891789698409218060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913350884) (lf 891787497707962376) (lf 16913350884) (lf 16913350884))) (node (node (lf 936836693155233932) (lf 1116971880478343184) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1089973376418857106) (lf 1135009369000722484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 101161445556260) (lf 5704933445) (lf 5704933445)) (node (lf 16980599027) (lf 936825693676109836) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521677) (lf 1008892084880637976) (lf 51129505521677) (lf 51129505521677)) (node (lf 136902151184567) (lf 1116998268757835840) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 105015708942384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 945837293393559572) (lf 3277077) (lf 3277077))) (node (node (lf 12953329809) (lf 1117012562409111576) (lf 12953329809) (lf 12953329809)) (node (lf 1581247) (lf 9150593983432754987092) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1004417079266902084) (lf 1892547) (lf 1892547)) (node (lf 3244363) (lf 8560172046994641551398) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 882806686598234160) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 7084387479601361141788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 122604673597448) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 936859779543466058) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932939) (lf 92369916395560) (lf 1044942873474957380) (lf 42333143932939)) (node (lf 4093943821) (lf 92366493548584) (lf 4093943821) (lf 4093943821)) (node (lf 113813078204559) (lf 122605478903828) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 846751500763267080) (lf 8255332435) (lf 8255332435))) (node (node (lf 46732801155093) (lf 9664102416) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299797) (lf 7516815412) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785941) (lf 122610311200804) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104999932092) (lf 8117504218126684389388) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506572181645) (lf 5100699672) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890978005) (lf 14966226992) (lf 123709890978005) (lf 123709890978005)) (node (lf 3326251) (lf 103358119936036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3260777) (lf 990899676335603760) (lf 13221568645)) (node (lf 57727112241189) (lf 927827290380402716) (lf 57727112241189) (lf 57727112241189)) (node (lf 56630687883271) (lf 1004423672310235144) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 1044957723190165586) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301739535) (lf 105564055928896) (lf 5301739535) (lf 5301739535)) (node (lf 4362477615) (lf 864786790262145070) (lf 4362477615) (lf 4362477615)) (node (lf 12396716473473078771788) (lf 882786897200971796) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 112434676543674628493180980) (lf 909801899304763400) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838921751) (lf 9664299024) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 123157516910646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1004411579695415334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1827007) (lf 846758097833033748) (lf 1827007) (lf 1827007))) (node (node (lf 1319067) (lf 1116998268757737496) (lf 1319067) (lf 1319067)) (node (lf 4094124085) (lf 113257214492748) (lf 4094124085) (lf 4094124085)) (node (lf 778327) (lf 1004406083345154104) (lf 778327) (lf 778327)) (node (lf 3522871) (lf 846777889042399268) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3375485) (lf 127551134302256) (lf 1122313)) (node (lf 57728185999369) (lf 8264925063722461151272) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033081278475) (lf 76972189679628) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958123) (lf 666607514057605128) (lf 1958123) (lf 1958123))) (node (node (lf 82208726765350394861289480) (lf 702640708586242064) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 91882494649641645491159056) (lf 136351119769646) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102158438020455122562727954) (lf 122605479559188) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077753) (lf 747674511742386188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 9150593946049359642640) (lf 6107144219) (lf 6107144219)) (node (lf 35737953542185) (lf 1116994970222952506) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248285167640) (lf 891817740988891178) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 963883575726948376) (lf 2214830097) (lf 2214830097)) (node (lf 139100906021021) (lf 1117015860944044108) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3227973) (lf 108859436351524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 927831143100301328) (lf 7674755362948341383224) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 864783492532666408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 1004413776973873164) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 1044909887320260616) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 7822122127965194256400) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 105560632983604) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045651) (lf 122608163455012) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 8117369110137863028748) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 819747494782369816) (lf 51131384569869) (lf 51131384569869)) (node (lf 1116998273120780456) (lf 1008911877164236864) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057755) (lf 107758515421232) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490073) (lf 91262686642212) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 1135030259721961496) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1008923971792142422) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 990899676537126980) (lf 1925283) (lf 1925283)) (node (lf 3211601) (lf 846770192460939306) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 990893079265738800) (lf 872488965)) (node (lf 127005338443943) (lf 7822284264148849655836) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 105012487651336) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1004423676739420234) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167620109) (lf 10939662388) (lf 5167620109) (lf 5167620109)) (node (lf 26941189349415) (lf 8265096200508301541416) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 765693306889125908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 990866690986606600) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840614172431630340) (lf 79172353818640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 1008922871206674484) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574963860) (lf 12818743332) (lf 120960574963860) (lf 120960574963860)) (node (lf 974943) (lf 81367081975828) (lf 974943) (lf 974943))) (node (node (lf 8117288054694580748428) (lf 7516618776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001260109995) (lf 14362214486) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 882810542271004722) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408175) (lf 114354578391076) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3457393) (lf 936859778536783920) (lf 1105927)) (node (lf 31338833174537) (lf 1008892084881031196) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504384708614) (lf 74774576095240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 1044956066809110620) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11745239183) (lf 1335408) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 1135002771930906670) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573265) (lf 1004413777510744084) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 9664593936) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 1116992771199696950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885333) (lf 1004423674323501094) (lf 8120885333) (lf 8120885333)) (node (lf 8658034801) (lf 945837291111579668) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 14630469656) (lf 1826977) (lf 1826977)) (node (lf 68723570860061) (lf 981901273039798348) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 945860937456959544) (lf 1827031) (lf 1827031)) (node (lf 3440955) (lf 1044936275599491108) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 882803391284674610) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 864783491727261736) (lf 128105521160329) (lf 128105521160329)) (node (lf 99740291233317385788735498) (lf 828739303625916428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 6936642379230459625480) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 819734300642705424) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 1135002771931398190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 93464864047140) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712122600) (lf 7674611223571009454092) (lf 16712122600) (lf 16712122600))) (node (node (lf 12550643867) (lf 756690501989793816) (lf 12550643867) (lf 12550643867)) (node (lf 66524279119913) (lf 117660629778496) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398212635) (lf 1004418177033715754) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 7231970434992514236436) (lf 3260681) (lf 3260681))) (node (node (lf 4362346521) (lf 1008922871206674456) (lf 4362346521) (lf 4362346521)) (node (lf 1135012671898730652) (lf 963883577471844430) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 103361878417468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 120954064437284) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 89619862257680) (lf 945857084602859576) (lf 9597722763)) (node (lf 1053937981793255562) (lf 9150449844055423057960) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 945832893937762316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 6567788562548890320904) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 9297861653864642740240) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 13825065012) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 108864469516324) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 7674674273965792755724) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 92364077334552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136352328261800) (lf 14630469708) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718605901) (lf 111057050353712) (lf 68725718605901) (lf 68725718605901)) (node (lf 3408159) (lf 936839987327189028) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 783712100559470620) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268288176160) (lf 9150593986731289870426) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852597349) (lf 1044957722250641476) (lf 7852597349) (lf 7852597349)) (node (lf 3162451) (lf 93466273382442) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p25902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8a115c1fd0455089e0fe8226845b07f4116428183fe0a02174c20105d10bb610082ec89d3107427444e3883a138a112c1fd0449112620c84488a7716fc29d45398b7e14e229bc5bf0a6d0cee1f9833aa17b0fc485e42f184020bc2175c20105d50bbe10082ee850707fc141444b8832112a223c419088d110e20c8442888b1064222446b883611aa236c41b08d9139e20e84e68a6716fc29945358b7e14d2203c3ef080d10161f784048b9716ec2e5456f8b7a15ba2b5c5bd0ad515b62de856ca163106c85845c98b7617222e6c5bb0b9945ee20c917aa2cf10748b3515383fe454a89dc1eb227543862df90e0a20f080488350e787e6439a8c8c03b2189214604880e88eeb21443ba518f820a04ba8c6c2ab018e02fc035477f8efe06d28c5d145084d462601e81288f6721443d95185a30a1ad28c3c6b5084e46163ed884aa30703dc4d5518183d6102a8bfc771109545f639c82a903a545ee02a8631089545e606380c30035109e2078426a2ef16842e54945895e2512814cf41205205c47785173858e0b24499515f89e2142c2838f6294d345cc8af897d069a29a28afc36322bd45d6379859f0e2d45ce4d68b2d06a229d28b8c1d9076605540bd4a678c161932413c1db104e05ec3bec7d10ef9268e37a83a492ef15342a4853f13cd0d4e1a989a312f60d3c4bb49a386ce0d54533435386d20d4c1b289a2a2df189c3245089809600d40354b319ece13cc84949ab881e00bc08f9145084d26264d5898894ff3d8484484fd210129b681d8f4509fa41421d3c3f1074d1e5e3e28796935726ac1b1834d14d926ae53f8351166126264d58989069626da8b6c10509cd45ae8b29169809608aa8b3c5bd0b7e13828b2c62f0c561ce216fc1fb05bd139620e810509c9458e37a83a6a2c31074272515f934a0d2c4d6515d8c7a01848adc8390ec3206c3b0515983fa189c11343a987e20ea28abc3f10dea0ea28aac15f0345454e332808d050145462d284ca85630fd4158514f87de07ac202514d8c0218f28a5c2ad22931a0433e85fa8aaf14a42ab508d926e02645134f318a8e15145d54af9890211fc23a908c95cf3cd40a48e9493433a2c0a48f30932342d44c889a115c20d9c57349a1869a0d5457c4991a16a26844c8834f1325451e39286e48fb7206c3ed477190361dc28a2c7dd0ee71f143b947018bd617b438050bf8c6242fa8a1c60b0c4e4482204c3ef03e610228a0c1f3081544fe33b83ed058602d4150513d817e03ba89dc3d9081544e62d98745096a171289bc1ef081544d68908738a26710642e085bf089544c60f8911c8f471b7439c40f390a61e8a076c0f3037603b22e7c5bb03e6173a075c0c101d544be08784e886470fac191512d8eba1f52895c53d0a8a2722894c0250849449e0428468a24b05840ae8468a24716fc336801b02b6074a4a2c4b5095225123cec8630f39432640f877990b61de23f9d0c90fe5448637886ef0bf5447e0f7911d817e03c2058cf9f1fce08d474e40ad815a002c058422983fa08a288dc08508d542fe0fe90be881b0fbc1b7840ca2330fbc206449d8b82032c24e5117810a11b288ac60b0cb619aa888c5b303ce44442e291138f9a208e4128822a223079c200510f8072433c00d510d8dda05641c645a38b76168c2e5510b8b7a0fc437f8738885f00f4217510983e61032883c6a3021e0bb20d3c0bf03de03a20d2c1a5036e069a882c3050a2603dc09051038c060812880c61f008a10fa87fc05f21fb1e1c3aec8550eb943ee01c8128a1f3040c87bc03921eb065409450f3899a1472878c0cd015543be38a813ca1db179c2f08446a1d70644874c0e1014d439e366814106751fae3f588530fa54396008800b00d9438e27f80f90241438636681410a6d437e09090dd8f121dbe41d876ea1b700ec21750d9837606e4158872d067904c6379856a825704c4006812a80eb020c053407380ea002403950d78b76173a869c41b21a543568678128a1a71994046846aa1a31bf41d250cf820203fc0e950cd882e183c217449d8d061272157c3f5055d432e2e0868309411e562e0849c8eb31d643ca47e790361f9a864c86310791f7e42987ea8e9b1d343ef50c78daa18f2402c7a50fd91d4e3a98804906b185c21e47518ea220d23f0c63d0bae1ac23d2c7510fc11e463c888550f49431620b860d085d0aae1fa82aaa187105c217478f90a61e3a3b3c6190c7919c641088410ecd19b609d813f003504f633885e30cd904e609e81390035102e1f7840aa1831bcc0b0856aa17f015411550bd87a607ac20543ff87ce0ffa85dc10305d942e60338069003542de04c80d6a16b42d485b83610692268a85bd0b516620d1c4db50b586b60d0c1ac89aa9693152c2a4853d13d50ede1db8b48a167274c5eb8545179542c60ae816108d942be0dd81c3034542ae193837885e70bcc85590b11fa20bd482e42f3a15e0c2c17983071f6942b6856830b060e3e92858c2f9061e3ea2855d0ab215f42bc17f83151f4d42be7e082fb20b542b67ca8315204542ae7db9059060641a2853d0a7214642a65c084b5126d429e5c190a5975212c449f50a3895e129c5c550a1809e014c0e9509f807204ba7b6c4ef0a023db2211c40f0a12108a727d09f1c9e007c0118ebc9c9f427c72b80291c9d427e0108027005a394284ec1e707f9) (q (ReplayFast.packedGroup 6 0x489685e91b0a4471ef441845918b222a52910c24b1f45487e3048426a43b487490f8fbf048e408290fc255049e3e5290ece951d560924735510f810607fc887521b86aa04cc35e8324a433270490bcf311739482e90589c4a42b050429d49738aee25ca909d2111742153c4de52118a8615144e2410d8a9e42ca084c10d0212074a907c03700e148362a58b96a41715244dd5209813e257a903c009002202ba902c3f102be074a901c15f075147f610d82b292b747f4600495792ae30044ad84ab17c9255e4ab84b5095a2f8a4abc95709522532900c6830196127a8ffc28d19c51e767cb8ee9051a3fda3ccc18d219d0a8604182998cba09fa0d5c677076209b414c87990f361e743e582a1035646628e1c3d7238520f641e8c0121462f5a41ec83d23fb2f6c2528be4907b12bc5c2467182be458a1c7c6ed071d1946416883c8c9f193c2f0865081b319c406c476b8e8a07943b551f189b214da0b2d1f102ca0ba28fdc4c50f3f1a0c3cf51f98556072419f51f1a20e47c417551f78cc60a028fac1af02a147ce08981d502f547968f2817aa3e31a842b551ef806a01b2886c2db221947b608182e8a27f050429c422385620874111837a8f3f032c158438f84da44fc3cf838ea3d712748a99110903b20742e251e9802604a28f3c36d223147963bd87c08f3f1ef43cf51e184360ab4155872d23c1478e10d82b123c3072419e51df89b24382888c0cb222147763a887d4a3b700d485b801aa3b3070c07851d7806e10b28cac1e723294756081812c903f204c40f43ff87fe05f48e9c77b0f9947468d684268ed719d405b876aa39f088c171801aa39b056c0ae90b8a397029489151c982b6057400d51c782c6074a8e2c10706660bb241ec83d0d19470e0af91569de33bc477584771dd919e6227867909111a7634e8738a3834704241847b2061470681b8479208146fe2c6873d0b8946f639383a8a377197413e51b985263b7a8dbc26d071d46d601d842c90bf1d1c42f51b3840e09928d8c2ab056219f414051af83e6172a8d6c78d0fb946ae37f856ea3533b3c76f82851ddd0b9e37c816305ce0eaa8cdc6770582217e8cd87c58f9e1a32386c73b0b22055c374844f0e1a1f142b047798ef21dfa3bec70d0efa217a8d3c60f085546960f685a50b99468e0f690d6a34305842b6519f8c62112242ec6e90ac11f163e2885c90231dcc408519d82d21bfc2b6519b83b246663a383fea32f02fc157514b8b4a452a8cac74907fe444e88985c48d1f20fc347519382aa05f28bed03708fe3bc28bbc085015d432686485c4908b1bcc2b647cf8f9e21128b9c1f10b9545ae0f890d6a29707b42e55143a16e01ba894c5c51046210a888c683055d4426313916894db457c53651058c1a10aa881c7530fb12126424881ea1d7090c7d150d987de442285bc0470092074a84ec7550f0120be0da882e8ed70364346876b10892cc6008806a93133e643028fa490d3043c35182ee90cf0fd48be47e18bfe1f82432c3f52295218e0fe916a90c3457c598485b87ce444242cc1d7216d21562dd917690a70b148b9435386a62622427c1fd228521062079128906b06f486c4825882220d240dc1f52205205601990ea880300bc88243ed87ce1002150c3ed054109de0fc827688bf104c22f45c58b66171221cc411087110fe208843e864b0fac192421983ee086210bc1f7042d116e209845a840b07d410242e183f60b823e8c3e721390ff61f383fc87f70f9c1fd4425881e1092211c02f0845108620784208853103c21444d5882a135221dc411087510f6208843c89a3105426844d3882a134a2b0c5b50ac112262dc84888f9f1f443e747c38fa21f0a3dbc7d10f6d1dae3e8876a836b20940da477b904a1dea3fac8250fe91f1641288148ed320943b44777904a1dda003c7c5000d1e863e287a08f1b1f143c647658f8a1d923b1c7c50ec51ea63e287a88eab206c3aa47fb90361fea403c81b100d20fe420883e8f3721043cd484990b62162409c85b10251ef642d87bc8f5b216c3d6482d90c620b23ddc8630f751ebe43187ae907720ec424481990762062407c83b101d1ee641d87b8902f213c40b47f9909e1fe23f7c84f0fdd203642a880c8fef21543fb482990a620a23a5c8530e951ffe42987fe8e4721a4391483190ca1c8a417c8670e4520b643087228bbf20b42ef482b9056177a414c8290bbd1e0e41885de8f0320bc2ef41b58f0606d23abc7810369001e3ab80068eab1d54003474f8e9e001a3a5c74b000d45b601e851b08610e2e1f4838a871b0fa41c6438f87d20e3a245c5b909151166209845888bb104c22e44d7882a135a7b6c5091ed9268e1f889a2826316f4098516983fa45a28b1c3f122c544e620e916ca25f079489c512583de44f220dc41b2249449e20d9126a2371a8c89751178836445a2d1c1ed0b4543b602690eca21b0fa488651018836446a217c4112201105e20b842ea1b7105c86d50d187e24342860c59f21810ab61fa82ac85670fd415944a18b82128213dc1ff04f509fe0ff827e84fb07fc13e442d882e10b2218c417086110ae20b842a88df106c2374469883611a2233c41b08cd42ee10090ba8937170424d44998b82126224fc5c1093d0ce61f98338867b0fcc19e433f87e60cfa270c41d09c10eae1f883aa874b0fc41d243a387e2) (ReplayFast.packedGroup 6 0x319c068814f00b5497e1f983f50c4e08b40098011007e00248ac822f04ba497c302927f004a109c94687dd019a1e34055929125270c3c102529199c60344624527f8c0a49fc609528f8c1619aa946c025084e44b402f528b8c0a49fe187927d80624a1a92fc4eb0259491e1f983f522b2096c6768d6f050a34646a74dfb87e60fbc4c84d1987e20fcc1fa827d24fa09ea1efc09707be3464301860119f134666fd86091a310f7e04b83df06951d5e3d98756a30717ac3334d338cb644021efc3df1a65377628991829a671cc46ee86df1a65390e018928b0409384602180609bbb1cc4370927f161530669238af098171b8436b8b0a87bf38341ef928d1c010f7e70683f307de0f7c6748ddd19da302c60980251a3e1a5417f8cf318321c0c38a8d130a1a109c3ec883b24be1ac26eec2f91a3d0f7e947929105f60c0417a83de9a4f13ac2134c1d8012004c0964c0b84b249121efcc1d00624a0c1f883ef1c2239246ee8cd31b86185c6938259187a010c6058427084a4a4c1ef87150a02390a949c199032a390c2418c8c983b08bc922822f07e60fbc60e8249049e307a948ce0d1b614a3e70683031ad60a146968d4c9a4f0fcc1f78d26a51b33e41818d9ea5171e1c3a89258a5131f6c2135287a3a20812706c3f107e60fd46d1c2eb05d217b46b2c0130459355e3c587db0849302e1f983ef0fba1f543b1878d0ea2018440d863d06c21b441bc8dc2979b008c181881a812f183c04b4b699aca1f1e1428d92812f025c86d90c3006e355c605410d96762f2408689ca8eab153c5e44097812e0d2c3e3928307e20fcc1fa8417218610ac004800d003a13ac112822d045e17b431382f116d2383465d8cff1b4605243aa4b69837a14a44dc854502922e0466185150b952d4e3a5878504092cee29390b30a86151c4e747c786960fcc1fa87c70c4e08b4588c00921851f1e04b873106964a0c0e5853913960fc41f983f5162205340a787c708620024006822d0bda0bc2588c3f3012e1cc41a59283039614e459d83f116a6272c0a68149029e1f1c218803d16211f1e398834b2506072c29c89cb0f8e1b7c5e54b1196220b6c65447c787e61cc41a59283039614e459d83ef16d206f43a1921b0a9e1ebc5e487c710aa168c1fe8bcd079628ea04bc34b0856025c86152858a9e2fca636c5ff060a31b25ffc43f09aa1d4c3f2457f8bfe18f441b883b0d6216242bf8bfea1bb27bc6e0c54517fd36ae30383030409355e6098293183d321e29489ea98e7237c1a788e2983b0dd46e0475581ee0c0486e4097a5060fc41f983f50012002c006801d007a00dc01d8225045a08bc2f585ed0c4e0a0c1788755012e355c1468cfe812f0fc41fa8283012e324c1468c9c812f0fc41fa8283012e304c1468c1c98db1a54932409788220fc41f982f1008613ac39886df18e6025c68c8c6d1a3d31ce39886df1b5636c4636c149104b1b544e2409783ea0c0407b8097103608143038e48812f1e143c5874b0ee2025c090475587e20fd41418c87188631b462d8c0b18921d54180804308d6206c24287850e9a20923aacc87188631b462d8c7318163124628841103f60c0407b804300fa206c3aa878aa5070fcc1fa92818c620154116527fa4fe1b6c36c8e48a4ff370436a8dc2a4fb17ac008822ca4f7196c88b52798c1a105a93bc06d002202a293ac60d22d949ce24690d2a4e3185c21c526f8ac6445a936c04d089149ae38a819b07c1499636a850b0d69498e1f883f3220b043c35182f09a8718349294d4187e20fd49314d2d87e20fd48dd4d29823e45fc35a4cd9832a0f6a60cc3f107de0f721a5c34b19b12bbe1d98aee94b7065c0954a11802e04b21a5ca5b1a520d2c1818d42869734b41a58d4104be30640118a5b1a5208bc50891050da2350c303869515c20812882cd2d1a670fcc1f78378942328446998d4109d64412508cd2d0696350412f8c19004608bc3048a11040935061a5822f1a82180c9328d330062206c508c78b0fb6109c2838d42940b281c50283b5142149a636f92678daa2c2a932c34b24c20992931c08304f5498601b90cca1bb047c86e881aa4bf1b441bc525d8c2e010c21f525b805a047c86e8204a4b3185c8a652578c4a1122923cab905822c22696d2471a59492e082812ca493142408f524787e60fbc69dcae3132a0d345784c998e621b8a52dc34b045e0fc41f983ef220e47b469d8c991a8613fc18c802d0c0e08143c4883b24961b441bc89911a590d2e52d8d29248e0d2a570c6b5156720ec3c44a5b99b20fcc1f7924906970fcc1a583ef15c2296c1fa8ab2a4ab1c0c0b683de9a4f49341bb4ab39a4e2aca929c03721850d2e1f983ef06ea0d2a928c6950d69492e1f883f305d61a4435a8d428697492c1f78d2d24a20d2c1a88992a4a325d41a68a5ea49f0fcc1f78374a49b1cc436f524b99b2491c69483f307de492617a83751a59349e15e8d26a48f0fc41f991ed1932350c18c8cd8a48b0fcc1fa924380960892920c3e90dd620b291fc7af0f8d48f60ff81fd05591a76350869c9eb33d6483e83191f75075e04d81d702f948ee25f90d6a473435c0dd8794a46f19743335235838215ba87ec06121fa08122b5c1690dfe15aa919c0bb017a006a918c1550dd60e32917c1f30b9948b626290d6a4571afc09b8324a45307bc913c3732231))) (q (q (ReplayFast.packedGroup 6 0x84600b80ae841700c490f4209876a0d2c104820b042209c413a827305f60c0465842738c1200c4275827323a20a0a139c609006213ac13942758c1200c42758ca91b360c4c139d1d10e6d09c655a8c6084230ed410484eb069609c462d8c43191a1a5418080f700b638941084271841214941f883ef24d5082e10484eb076a0d2c6cf8c67196a082c07b830100b6380434a92490421082e3d48dc884130ed4104820a8427181c34a820505be03cc3c2420b98ce0d2c6cf8cb506020fd41058abb1a8235446ab805a842300b430382710409082e65a850b1c0108261da834b0416310c284834b18b6084462880f706021824018840f00b60fc41f983f515ca2bb455d82dd041208143c2878d0425084607b83010a12016c1f883f307ea2b9457682111575082e10585090a0e334a106c1d907fd082e6a0820b193a35046a68301041909c61f883ef0f161e243b8883b0242495435b420d87ea0fbc57a8abb056e3522105c20b195236c418c8d6b00b60fd414f8aba841730a456087c701ee1824018840f00b607dc1f883f50d2a47441028abf041608341048ac504e209cc84e421184ea0842560c3030602334a108c6090062103c0fb820904222d4a55fc3f107e60fd4595826d15812ade07e869909ad0a0e02d8205046235c2109c05b03ee0fc41fa821304221e0c3a5865300ee0a0a55ac28b1a5a31423d4c28b1a82354239bc05b040a08c41458d411a910ed61a583b519d21cdc67982ff1a3d1cde1f883b519e60d2c6748c491a8233741c1805b07ea2adc55a43e185c21ea43c143b5869633a467c8c4907e20fbc1da8cd919250ed662483b501ee1cdc4258d1f0d2a0c141f047378ee2347c1f883ef080205b41ed43e18c0a00bc1f883ef0d6e1c0c1f0816d231604821dac3f107de14049358d1286970d2c624926307e20fcc1fa83ef05d247b417580170be60a0c66e83b507ba343467c8c9309fa0fc439b83f507de0f6c0cd90c11a26148c93d8d050ab62d641368adc876b0fc42f983f50506337468f8d0d19f2324c27e805b19e60c5c1da8ab7853e338a1dac3f107ea0fbc55d8ab5156e148c1da83b3157e169c4ff434b869618243038e0086970d2c61e8c8d1be2328c1a58c3d1886498c63e8031199a016c712c23118a937ee00880aa9b8700cc93b4dbf801a330e00b80a8995b109c88184d4987b0fc41f982e916d3003400b80aa869737c40188ca324c6016c5b48341046632b46618cd3069613ec34982050f1220ec61e4cad96d237c4284805b006208cc1869286987b1ad43688dfa981f1c543374b699be200c46518b6924c638946078c7d188633346464c0f8062303c6568c3d0a260c649434c3d819a498c02d8e39187a13f493f4cad981e00c493180e3195a36fc6668dc2995b00c49318cad1c6633347244cad839606f4398825f0a6e148486b8cac999b0c649238204995b142454e8a9f0a8a2602607d263199a330c6568cd309f64a0c607825f0a422a12941d2631986334c27d80cd00b649fe020928ca4bf182c3234e2580b608c411783f307de0dd46b74df19946498c02d8df1196a00b47128e01248e0814924c2311ae9491e34984ff01f21e143c587890ffe1dc441d84d5023e151c35a4e25863238026f3c6b51abb151c26a4ca387e20fcc8f64b6987e20fcc8f68b6907e20fcc1fa82e905d6005c2f98283193a30a61428ca296d3379c018805b046e2da440d878b0fb630a4646803100b608dc40d878b0fb638946ae83f107e60fd404182830be60baa6aed2631aba13f42134e258062016c11b881b24c638e402d861907e20fcc07c84fd05d61a447124b6987e20fcc1fa831905d20bac00b85f305062da2712c40f00b607dc3c287ff1052135c32a855924f638926f3c3f107e6379c8f68e01063232d26f3d2631be21054633805b0c3208dc0fb83f107e60fd417491ed05d6380407a8017196a1a442f9802d09fe0a0c40d8d510f0a1ffc41484d70caa156493d8de69aaf0a7c6ba4d198ab61172611c6170d0e18ea3b7c14b023d1d7e15c82cb159d0f7e30b863a86970c3c18c8cac812f355c102405b86960fcc1fa809707be456412e924700b61d7c3b78c23006200946094c239a3e0fcc1fa8627045a004c0048c23060e0bd47068d9b1ad604a40ca829318b5308e30483f307ea45641178c23040932ee0ca80ae98471e2c3ed83f307ea189c11680130012349c096475f80b6491c3af876f99f235d41428d191aa11d7e1f983f522b20974313822d007e08bc941875f0c1200c43b78c0f1976308c102878b0ec233fe0a78e1098470bd47068ca88edf00c4304830d040a1e2c3b887610a12052c08f80f701f21dbc0308c228edf498c71c475f87e60fd48ac825d045e4a0c67f8c13192600940a38e110ebe1dbc92f924905ee3834674525f81ee03e467492631a19016e92383f307ea189c1168011007e00248ac822f04ba4a0c92f805b0c0a49fc67f8c13192600940a385131c2244b4213527fa4fe053c0a58c0ea4ff1814018830f040a1e2c3ed876100c2303c614c513084d016e67c8c291aea32d4303830f0046051c102878b0ec2016c06680d10156319a92fd24707e60fd4313822d22b208bc12e925f19f2181c6148023061e08143c58761002200fc004927f029e43c402d527f8c0e30a4011830f040a1e2c3b08d75007e) (ReplayFast.packedGroup 6 0x1d546798dff109a1814711847708f2390464584c318fa16ac2d4816d032e1c0c668802f18da279471b841d2236459c6d786911939279634989f121c5130e4f284c3187634146798dff098630ec01284eb0eaa21347118479191611dc7208e4d0c0a27942dd85bd0a2e065c71b85af0d261c0c21387d910761ac42a3854f17e5130e6798dff0eaa213471184711c5e17042dd84791916038c2614cf38b821d542de8d191916449c711860f236a494c61d8cf31a1a390268cc9e5109a388c23d8e41196a183c6689253029230ea689c54f17c133ce4f28cf30292156c6688c931c6d34364f2851b1a0b0524668475599f227942dd85bf0ea933e62dd85bf0e5e1b7c85947558a8e1d52679c9e50b7616fc39785bd0dbe33cc6e08bf499e716ec2df85bd0a8e4a12674c04d226531f628984fb18fa334266ec5bf0b821dba669c5e12305333658a8a0b0af22c4a64ec3050b7616f48da8c9d0b5216ac6ff870302da181435b917f080132d6307916c996311e42144ca98122328e2dd81bf038e16f42d58797033932762df85bd09d6144c27f8dff1c6e10b400684e2992714645954c8d8b7a1704046866508dd31f65958e36967716ec2e08c7c93b7129425489d0938f271c25789da93df20ec35849e5909a388c4f285bb0e5e170459d86df13de113c63ec9d90a8627724f7c5bb0b7a27b44f2872f0dbe27ba59dc9e50b761cbc36f8b3a98db0c6468e4c618b7e16f456e49f7890610a24f7c54313dd27c68bf86b6841f083c4fb89ed0b1a27c24fbc5790b0627da62cd11921692fce2df85bd0b762fcc2e08bdd1792449c62c480d901a1f52347c68f07d9316e376922322191a3e34787ca93cb17042df89d70b7a279442689cb18b3113c7114c498106310e32e813d07aa0a0261ec6d10b7616fc2a792168ecf322c64885070daa1d9a55bc5bf0b7a1a443498c8112db041427447678c022adc3b388390fb625b42134c0f8a8e2c92595c5bf0b7a04142714add883a446a55bcc4d049231622d6c715033216b24dfc319040925ce638917b189d25b60188c4c909b16f42e088078cb6119a3cbc5bb0b7a1c542d4476f809a11123b3c6010b7e170492c8c7122f61d9c627476d8dfe05a41d4463ba3823bc22accec11e7611e479c445d83fa098a13bc055233d083e4b6897312dd04868ee863a812b083c01e8121234e0254266851f006e00f472b8277062e1dbc7364277806e00f472b80f90d2613ac307801d001609dc738846d0ab2135c404877321c605cc73a859b0ccd09de13b884b006e00f472b80f90d2613ac00e845d1cea1dbc7368ac10eda1ffc26a8c490a5239bc3128e770f0717fc932476f8c1e303a13bc037007a395c307801d0ee22b048718e6d02e6303c73a420f803a083c09091a709d609dc18c80950d26183c01e876f099a1e0c28f476f8c0e1dba3c1c69309d61dc440390e3023e135404f854517021684337476f90961adc355c7030cdd19361c082808bbf1dc44038d5d023d10de022821884ef00dc01e82931cb5083e04a8037007a002c07e80f9041e397210ac6270505083e14b828d1cbe2b7472c4095806e00f404a80f9041d025601b803d012a083e72b828d0cba396204ad1a70242196c2f5869309d6183c01b801d012a0c141078c17182639c4624845d10121ffc73a8773108e2b0408f8e6d029631b47358e770e2a30f2107c28d052600dc32e8e86812b00dc10a8297041e0254146865d1d19083e10a8607063200dc621865b0bd6194c34984eb0c1e007420a8809109a1e0c26a86b50da2083c30b843704ee0814146822f0c9a197474842778bd61e143a5807b24be3ad2107c0090bd6149c22480370cba0a347474095803a085430384eb063200dc62186530d2610543b9878d21c6047c1028173051a0254003820f0bbe20ec3a98de6841f08bc2f5860f006e0024107814b04ee197474482831cf509de7548ac51d15085601b8c430cb617ac329869309d6183c00e800d001210547388e690cba01ec7328c491012200440188070ee61e5c003880d0fde2b047368c511cea2adc3558781042a39ac188876e842b17cc32982ef05da0e041938277042a398a355c7150cae19646098c170bd613ac2ff8e77137e1564355814b1cd61e8c32346ab823e046c355816d0aaa170c2d749bf9826305c2f5865308be12145958e73187a13047358597029626fa628c07b08f63462624c4eb006e002455b84d4988707d40fc865d1cc92ade2938529156d30a66148303060a395a614ce5d063239a255bc4491cdd1ea62a28b06824300dc6248eb71cf2469c275800b0cb611b42ac81210ffe2adc7528297185104868d3800b006e39e401e8e6101f2183c00e8c430eda13ac09081730f51312601b803d1cc239e48d384eb0c1e0074624845d0f531ea475d445d80f603e40b9847b0ab604843b687df0ffe11742ee84d6989300dc73c803d1cc2002c621c30106263a94614cc291d6530f633385eb0cb2195c3d1925e98530a347498b598cba2b725a9c625088d2cae2428487088e39ba56ec39105012b1638a923695830c5c0b890e2957f156c5df4ab58cba19aa3d4c28d0f52197474947c78cb611aa3d4c2970cde1c5475947378cca11b21ffc3d705dd0b763c4883b24c90a7e30b804308790a0e193822a84eb185c31e4273864e0bb2138c6cd2429)) (q (ReplayFast.packedGroup 6 0x2f2c3b38c6b034646221bbc327217617cc1bb82a08aff08dc1278c1a886b17e45f68c6107c215fc21a8bfe8aff0f840b784c30b7616fc39785bd19022fa455b8c4f09ee08dc36f86d50afe42ca5ffc1030e52071c01c8129032e06541d4871705de2fd62f985e50cdd10d61f0810302de06fc0e3865d054209f413f8bcb0722002c21a45f987c205bc261873303a23134691855f17ea197415082b106ef020c14083910072040c10081bf0e5e0c9c85d840b0bf2006c10e86df06ed157e2df85c10abd2fd62de927b1a12338432a81f90bfe31846888693082a040c414884717ea065484f84eb0daa1ac4381813c97eb338467b828719cd2fb639981d105612fa61f0816f1796321258cc195213d2afe87a83a88f2f1d8c3f444e389ea11dc55f44cf808243f2229c453181e2672229c5430a9e266a228c32705d50f8666b8be90b7a05bc623927b197e104c2618c970c0607d42678bf5197200c41f085e30bca114421387d30fba20a43c68bec88a313ac27d9167198d0f8664b803119ae2fa42de927b197e104c30181f5099e16fc61b8425084e11dc27584fb1996331c3cb841d2236138c6598cab01ea0c5422883e107062ffa228c5bd0b82114c2288b18986f16f493d8cbf0826180c0fa84cf0fa620a432a8bff956a32825fac16f188e2fc630790da97db19546508083050233441028303062a2fb4655446f8b7a1704042846e97db0e446594be98b7e16f43498695198e2b74655483d8daa20f25f0c6d50d612f2e3b38cb518d52cee17683aa92af47748a645ad802e04a221ac1a3025105be426816f086a2cec4ab82930b5a0a5c6b945ad8b7616f42d6495789861cbc27586df196a00a404881d10b7606fc2e08bcb0526365c36a8be101d2255c2638d8697c300d42eb8d8b0c061b543499187062a0c0c6b98d6d03322f46081812897970a4c6bc4bb1898237ba59dc16f086a16ec2de8ce7052a33dc0cc8b118e2a16ba4f7c4c11c3120ae8ee84268d57197414045d78a2e2caa2afc6190c2e157666d917b1a0510d60b78cbf086a157465c84c308f2157c36a8cd68abf32e401584c30c0210943ea8751099e453431c82c9194d157604884c30e5e335c65186df0daa14545e58529198d10d665e84351972183c2df85c11622111221ac16f1952130c65e8cbf08f200ac30085c10b7e45ec64d84cf09d610a43ea8751086a431c66b4435846e325a0b7c091037e071c0b78ccb197e067c21a44cf8b7e170430c8617193645ec65e443588f6335c26185bb0e5e1b7c36a84cf148215e45eb41f7946615e45d5416f886a05bc0fb847b19f1133e2de8bd083ef10d40fb816f08f6324c26186d50b7616f471e855b179e16fc2de8543178d05be2618e29099e1b540b744cf8e5e1b7a0b7c5bb0b7e2eac9088ba0819f16fc2e086190c2e34e48bd8e068143120c015816f019e0282207c5bf0b82186430b8d3522f637920fbc43509861cbc36f840f1bd6381436a855d1a6a133c30c81f70daa17fc209855b1bea20cc59d869110561d4431e823719f9157670286d50a0617fc20985bf0b7a17048bd8de50c2e133c2ad8df5083a446c4198da116761a440fd8829108e1ad41818cfc899f16ec2df85bd21ba2fd222ac55f0aba20ba207c72f0dbe10d4261840f0daa175c267440f8986103c30c86171491103e261802b0c0214044fb87d30fbe38a435587dd0ec61d34207872f0dbe16fc2de84cf0db6371c4f788330bda2ec420e911b1b6a07ec41484551a8e348c61e89ed1882093c70849ed806a09643aac04b00e111562dd85bd085e1d542a1854708aa27b25d8c5bf0b82110c70a49ef8b7616fc2de851d1c7a156c5f5854317d1175e01586010b7616f42eb86190c2e29245d8850d0a3a27dc5f68bef0fb215dc4f74bb1805616fc2de85c1083a446c59584eb13ee1f6441d86b5176245ec6d283031a052ec6695830319b529262df85c11a8e45ec70a44cf890600ac300840f0b7e16f42678e290a0227dc3e987df0d56292420e911b1b6a07ec4148bd1167716ec2df85c108aa2f8c5f08545167529262de851d1c7a156c5f648338b7e16f44b646ab8b7e16f42ee869118a225b471e44cf8056180439485bb0b7a14344fb87d91076133c28e8bed17de15dc2bc86b117e2292434886950d261c5c1eb8c7d1b4d133e28686010b7e16f408284e90d2217cc2f286ab0d6110d626185bf0b7a387c723807b0bfe10d42758bb1099e37e44198e31083a446c6d486950daa461c1818d169067387c03d84350986391c5d890f3099f130c72385ff0e5e324c71886df0daa322c20985bb0b7e16f42e08bcb0a52382c8bd8cdd1a7e30dc0fb8041048618f441988390e961d842678dc100c12f2e2df85bd0b822fd45f0844f17952ec62758c8b0002000c015801f1bf230dc6498cdd1c62382c349852917fd10d621a80291a2d10d67238b2b1c621a4c26185ff1c3e01ec682842d1bf213ec23c85bf0b7a17045de8bbf176210a42678455086a1f4a216c03d085934361498d8e9a0b07d468b4c8b8b7e170430c86171a7e45ec70544358fbe104c22d874b105200fc21a8c8a99e716ec2de857d0b0e2f3a668c249194d32766508289194d322e30891331c1531f608182ee98db15144e64c3b837e2fce20583748eab011430f843c8b532e3c2a28b92898716ec2df85bd1c9a) (ReplayFast.packedGroup 6 0x3706116800900a6367c4144dbb830e029a661c039198535062f185e11a81292e52684430022031c52591b1072e0aaa3c9c7930fce10ba6cdc0710e6a1ccc00890b71b3620826d8c32d045536be39686df06f1367e0408187015d366e1cb91b09b17010c9464d87a43648fc1fe4d7b8fa61d3421f4d79872e022c8d84d6d872e0a026b4c1990255357604182aa9aaf0f541774d279a4e35360e480e89a83447c0788d3f81821a1269cc1ef223134de34184c69987065466181289a5f066c0564d2b8e5a1b7a693c5e30bc21cd467480e9105202fc3424d1d804a3472692c04d16a5347e16582c714f9347602f912d10810fe61fc830b15e1208605f82aa8d13208441f86889a333f4436b8fb69a0b0a943424cf9817e07a40784cf3810602aa674c1b7038603a2673c0e319c300cc0554cd183d20672658c48f220132b60268446824304842124ca9892643b2653c1e901d1328e008827e8447031c1114c938402473a109c30304251cee3008e428e1f1cec387476b895a1daa0d5c2c1035532463a3919a90c749144314b498a0e2fb24bbc62116911d9e4bb8766816b079405a464d8af21932595c6031655104e0168412991b00ac6584ac1804e2b024fbc02b13ed322e2a7920c8cf302e433c4c1f8c12307a628c58f19e5313e1df9230987b076c8df47d18e921f4261bc5bd2181307e0188424981f06dc0e180ee98170a44142900497ff180442045f989fe17e25fcd21d048a094c73b4bed8c0a109a5f4c56308d904be867812e979b1b3489f4bcb8c42188c39c4bc78d7a0c8a5cdc08300fe0aba5a4c6570c1617ea526c629088d292e39a872d0b7e04fc29c805103a528ee12882572441281e0f480bd03a527d607b843493cb2794180831920c527967b583031e9d26c64d8830306023da24d8cf4d063241824b9c97320ca0c647a8497386060c047b9485b80b608d41188c1e9053170406081d2904b1b4490c47878f0e209457a81131361209608c811513251e1e4b18a07022e287a3b3cb4913ea2d242a08bf885871994046859f08d9036633d85fa816b0b0c05a84b501b244ba34cc74910b51a4604182808c9b055c326417b83b605ea326c1db02f917e6016831913c917be18c830519d5176e2df85bd0b1615e45e3457f8b7616fc2de8a3b149615d4526455d806232b2237c04b00d910d601690df040910561c8827a88270c34102440f9736113c5be43778002109a16fc391055d03f607e81fb8b7e17042ae40fd949207ec2ec80230c0618cc16f8b2b01fa0c6418785f906ee103a16fca4903f617641278603019e1e1c3a890c685bb0f5c38b41fb85be17bc52482dd19ba07ea16ec5bf0b7a1a4c34a85db223617e20fdcd0303ea34dc0258a490bfe0b7c2f885ef0bda17ac06786330afe0b740b783e1086a00d4419841308de176c7038415105219546ac8083003603d408181fb0bf10b766818a49063200b42ff8d7b04920b74102457f8bfe211c2bf831924c915fe42387851a6e17fc16f85ed0bc218cc1f08767006a104c10280311bca27b420786d70d6a13ac218441386060c3c2fc840f064e42ea16fcce91a060b7c2fc857f081e104c1878a4888270b7c2fc857f0825157e27f86b485bf33a416f840f1a060bd4209c55f149107ee6468e070826020c07981fb10520b84329864c8abf103c397863318150b7e6748d37156e340c2af8d3704b2012c2df85bd0c060c040168d7b049208143c280f305be1a4434c85db09d200340384767849235ea2afcd370c6627b41f040cf8c66184430c8617019e17646748d370abe0f843b385f9104a27b420747678c22186430b80cf0bb215fc2078bcb149115fe67489728abf186430b80cf0bb215fc3088d370abe0c0418685f90ece103a412c57f05ea157a067c6170c321cbc31980cf081e1b940a786db1389033e30b86190e5e18cc067814914921b7c41240cf8c66033a2fcc5bf0b8217e25e5c57f061e157a595c24f04090b7e18e83271b4a03dc16f4abf956608124b9cd370ecf096402582828aff186430b857f14911d2e58f85451635047e016811e8bf336948bd8d2a8bb716fc2e08d3d22f638222ecc5bf0b8230b48bd8c1a8aff1cbc3199268881f16fc2e08dbb22f634ba07ec24f1799033e1bb83e102de130c2de86110bb617642e886190c2e157c524843524f6033c2fc8d371a5644cc01f8011009a15fc60d8023179a1e143c587610fb6017c06687671a4a01f43a580fd1a7a324c5958d27081d1d9e01c8729038e19741408075032a0e9a2fcc03909861ca42df81c70b8245ec2fc865d01060a0465d83a68bf3185c6ac8617050a35ea21ac5bf0b8225ca1bbc16f098616fc2e084350c32185c4b984c3086a18642fc83e1020600e41bb90f50e52071c1d491ed064e34941458d3086ef00e426186190c2e292430886030cba0ddc0418d37050244cc1c8803f009a34c42bf8c1b062a008c102878b0ec243c402f44358bf20f84081816f0e66074421a8c9100721d9c0948195157e0ac41504abf9bc20a2c6b447678072040c39481c7064e0ddc55f91ec886b1cbc21a86df0ecd2ade12c91688ecf0f8419390bb0bca47b40818c610e5216ec0e385bd156e0ea43b38195213e105c588851c8ecf0f840b7876718d600f48f6810306f242f40944ab787c20c9c8f6810302de06fc0e3839106ee)))) (q (q (ReplayFast.packedGroup 6 0x292e1c882e893ff1364335498d97f2094490e495f8d5a1aa455148f1810e09fa475cc8b172615345d548e9822e04544ff477f8f7a1dfa15bc8e9056a0ada474cacd058a295a471c54f15310ade15b8a7a91c309241188e8491bf237c7ed82311fe5237e124823d1efd237612a823b048e3e0246cc59f2341235e1c8827c90af16d459b470f82820cfa375c2b914a5136626c89c311c61c3c37581ef1496102a387c8e311b21bac15d84d9131a1a0c42b813c8dd70b3c15d860b11c6236473284d911de236c3418adf169e237c35e88e90b7223742f288eb0952257c1d686eb11e244ec1ea871511ae02b447388e105d6162c04f82db1ded1bae39f86730d521c3c46b90bd0dd623824afc8e911d612a48c088d7079a02b447384c7013e3c1a387c3cd0e1d23664718b4f11c623640f7840b09b20b2409e913b07aa257a4bccb752361257e4bf898512be25e425792090b161d140ed90c91d1d236626c82c9059e2362387c6a90e1d283e6a08c5b141d350608981151641316e08b8a46969f292c8a0470b85263c6a375c6eb24821c2a59bc3eb18b5209e41385c495bf0db4564c21b04c527967c882891da525ce4b98adf169e3f824dac9e51fba3cac1828fae8f2f010c92e879700bd212642489b489b3136459b8e1f11c62cdc6a091410d062b226a0c8e31b36182c26c8d409407280c76582851db5280e14982891f1123f647e82b91405366e59b84d90c160b1c03986830992429c7468a8c966f136447181ef08162cdc525860b1a833994708485783de102c1ea8d390bc617843428857098202fc12c8e390d220aaa59bc8e303de102c5258b370c161cb44718d390dbe0dea59bc8e31a720dbc26c8e1095932cdc09e44d9959213646ae4ac991c607bc2058a4b15912d3e18283191f652b265a7868311c634e40f7840b09b2215c56480330982366a5a7cdc109b3238c30584d9169e3504732c72d06e61b825a7c4d911c639940f98e88966f1c547484acfa1de48ba485c2bb059e242a488c2bb059e244226cc8e303de102c26c8a4b827a209638a91ae89b3238c0f7840b1a722b3c12c922900d217a42f387350e66136415d8ad70d0602fc48381d31e622e843368b750982449226cc8e303de102c1d68d3906da2b3c12c80690bd2179c2f086730e5a1cfc15d8b3707d61af42a6854f104a2e4c5838ad30d06292c4108b8b0a7214cc2dc866d09b209e45d18c5b169d2cde2a78b369cf344ec09e4acf91c639e40f98acf1d130aec1678e8912213a46262922e9d131a0c9164e79959e238c305826906e63504732c54f059e24f26a0c2cf12812b3e305826511c609a40f78acf1a82102c341813d0e2a46bc26048e391c6270c305872d0dbe399416588e31c2239e449f81f10b96168409e4e79975a15345ca4e119c222ea2732c8e316c538be0f488289953168429248e3859a238a498d14b0279238e305872d0dbe3a2473c82cf11c638bc732872d027a151c2a689311c6621542d081b919521722744ce65027a0b343058d2b135a07c45b2854d0b9616845ae4e65859a2d8474482cd1cca26b273cce791af13a367468255049239ca3aec133178d1d3e02f875d0e9d3a3e0ed83bd23253a367ed82471d713a2e3a491130fa13a263058d2a95bf25cc79649b193622b7a73dc2cd15e139d6132821b1ce939e6499860b04ca086c39686df0c1639d61bc82689ce32dd491280ae885300c42144e6f9a7224ca734d0cf02852b3e2f185e10d0a07bc205836d0e6a09645674e65859a153c5b24e6183e248ea72fc10b03a539760b4816309cd39360a0833c9c9300c41024df1802601b221bc61f086d30f60748df101d930a608484e690af07bc2608d40909330a473083011d491c2e42b870a8e1f163461e88490e1d390e8c080ac9803111c06382aa97fb389402a8683149927e660089f90a8a2ff23c9c61f008a1e4c10c4e4196ca0b345d64e398bc6178469fd13d1a7d38de5b18b39069a270a719c2cd059e24ba717c2cd059e24d252cc1632171243e0198a59006633cc155490984a608e47c048f391e6236c08989088ebf1d7c16682cf0576243a705c053045536ee12882391cc5366e2f185e1224a34fe69f80ee9a3f0c1478e4adf9fae3ca41828fac92bb2b7c15c895c925b24b47054903810236ea480c08501550b1e16382cf05760b2448048539a3e214c16682cf12052b2605f84030eaa366a52cc0c3015524ce49982cd05762b22528ca59059a0aec1648a5095ab370454682b515a9370615d82c914a536c688f8d799af236c2693cb9f175215144e14acf9b82349a53ec169075529665678a7d056e2962712c0550451388e731823d1ced36c654682c516c5361e0298db09af30b241668a749abb0b241678904925b0b3c166892c96eb030c6ae49b5985239e24c7c74303be361a489cb77136a15145ba4907838635e415543e382d205841f142c7858e241c15a8912858f0ae41638a5891db23b415c898e957b247c15c8abc9c3f24fc15c8ad49c23153c5d64c8b9916482a499cb63056e2b523afc75f12660adc4894e0b927e0b2c5b14acf858a0ad45674e09927e0b1c5464d1f9a3e214c4834e078a9e2c2a5f7c82517dd3806583854f1329292e3418a4a9bff07a426080f09be307c42604def8e5a1b926f3c00b002201c2654cca90a7137960258049067d) (q (ReplayFast.packedGroup 6 0x44ce60f87d7096d44be313822a8faf1fe43eb512d8dea0eaa894c6c30d8217ea88dc4cb23d53e1e2d085c89d931b1436f4ebd9d7a0c147644d1f9a3e3e1a879c1e919a21c540cf4065833e024410440638d8a14e2000c0650002018a4f8c60508021a544f84b6f8c1a10c252ad0550a0240ea120ca5516de09341208f76a1bb19d40914f898c5a1ce24afcbcb0c8d24be497864e8d5f257c3574ab184ee0ac43418f88954348f400d917900960ac2357cb0b15421abc5584fed846209147f642b383fa0aca719cb09122e12b457f495183c63aaa497c2610c4e191a165c92f059638ca497c951125d0ede1db83c107622bb21dbc3b715e9254616689509c6738cc5b840518bda01427fed0f3206e41542898f4080df01bc023804d093d29568108a551f291f1632c866887f71c9436f41238e8e1f141fd411d806e1d52001c123000604727f4c6250c95393630585eb0cb21e8c324417782e605dc79b4e259de60a347fe4d05a0723bcc23c90428bf3181c2fc4cb18cc234123aec19721b90d561aa875c969300945a44b2b80462caa46cc6f311b12ff63668e4c97b718c4712465f8cbe32c2338c3d70ce111562da84548bbf03e42ef4b6f9fd208cc7d14a998c562ff2249c4931499295611b8fe2944b0b441608a5493a728945ed49af953226bc4e98b6e935f0d941b489aea22707c42e64a25944a2f52886c6d90db6415a4e9c36313a543fe006801300e143c623e84732061437e86f85070a123d12233c65f08cd3dbe5468a8b095e2a0246fc8df21e10056007801500e12b6e31d8b7a90c321848af850909de3dba15ec2bd15b543ae02590ea902f164c40b87d69e2711dc78950fd8b02162c5f54fcb9f9613ec7e85005851a401204bc6090062025a87ac481090640ca879d0f31e8a143479c50f38a22143c81d50f19f3e412c11b8fe6945328a451884a7144d03ae0f884bf01d529c60ab815514e1432605f80e8954f18ac1134aa58e8a44a434648dd91ba43223e7c7cf07d9261e4c38545154d15062a08aa48d131d1434485c49a0b18ac68250ed8c06010c50c50e3858a0b245b650778c52124c3424f8195062a2c2548a8c9e9f29d41e389fa9d571f3c8cc4e859e9e350273ed07717051f3e3e78e889c473f0c23c8fc691c3183c6a048dd91ba23847114e778c0a3f825efc54517bd2a664bf8a9906ce29da731c24b1cf926ae07c84fd1355095e12b8e851cee398c1208e6a9d0b3aac12682331d093aae8718eaa84af43b412b823f04963e02876d0ed1ef2090c7df50ed849e08d47f650eb8c5608a2871c2371d0126264c486070c1240ea35bc6950d6d437e81d850b1e71437601c8517231d432686e8ea12192399a86ed0dd21d63dda86ec24f046a3fa279fcea1049a399a6c5cf9b1b163e6279dcf3b1e823ce42718f3e8423003410850c9849e08dc73e50c78d261ada860cb95170e12a45c946218c4242d6305864a93832e742a089c0917f42d45c048b9917222f425788be9faf2a3c5458543150d3ece33d91171fe52e362528b8c8f871f0c5c24f2d951e2a2c2a7897c9b7f16842e64b47854a3cb250cc02321fe08124b1c2011b7d24a63518928877b286450e83bd168d1ede3db8962969b15e45df4a19878e0ec450c49b382ae05545a6496392c626ca5d0cfb31fae2e5c2a08ba0a16b428c5d44c8b991623ac4e043ed8e8e0fb283bc4a916f1084e07b82129d131d1c3464bc78e8e1a2c3e7919892df268c74491628f87153c4dc47b792c6077c0ec896e8e47043c29046bd88f241da0d7c3e90d7a0d2416d87230f6e1f0c5e381af071942ce2d08716944b153c4e843bb87720eec512417f822605fa84fc269065a099272fd07b0daa41f26dfc735003531ce6df90fa926b397c4d64929821e139a490c03300d923be4778c7306ce0d5449048ef926a23bc1a68928a13b041428e4e5f86c22bc2627c2db189d1cd639a8733020e397a832c0df22d529660b38a58a0c707c406084bf01dd41863a383fca0b70cec12c833e97ef05047b449f98e860ff24f4c9f917ee27a44f94bf78a9e151c5fb5059864e09927f9c0c10935258e0f381db03c2258a7ebc54d0a8e2e3a7d9c9bb137a14fc4e24fad979a3da27c8d17309813e2631484429a9b06e46a64f4f8bc23d3a732c2fd20b5286e8348f55060a41621e2c3af07860f1450d4a21837239924d9c9b303aa28827b9c5391ed3484c90c4bef935a2d942a78b608ecf1d9c6458bee9d4b0d9c1ad899482ff0f0c75291d302fd2d9e5b18b61095212bc5b34f518c16366a7a7c5e30d093d3606084c09c13020403f81d29abb35747044f31a27602b21c9c10b07260ba2028c051088d3cb6330827e9e5302fc5284f1d8116074a78dc181015d3bde0db91d89817302c7e482871f193bc60e183aa87a30f341e88afa9db707c442a4e39837238e256bc94105722b5a75dc91705722ae275cc04902853ade26c8dc09d6b16848d74eb389b235024f4c54313d13aa60ff81fd040247e2741ce83048e3dfa752c1d907860ff2749c1fd04c13a463b685aa9d1f06e429b4e8982ce09fa732c1c901e138e60e480ee9c2306dc2054dc18cae19a2627cc4f077e05548f24d9b8c42191a6a0c6570cd5036633f80d898b707cc9134bf98402107435185fa966f0db48f38adf843620d2566c03300e12a8e0ff81fd1041) (ReplayFast.packedGroup 6 0x16dc5c784190946435c0dd86f70b92165c2cc801d015210ac28a85318f2a19ec33344b78a2a13ac218803d0a0612dc2b1850b09e2331228ac5070a0613c46fb85631be5107600585ac883316e42d98b8b0dee00742d885b30946106420e851509ba22f406c84950a56110434585fb08c21e540e78738892b036424c849f08c207248bd85fa883316dc2d98b9d0dee128c29984190e5a1c9c24a92350a6d106625185330882106437b801d0b6614c445e868a8a63128c299856f0a6216c40e587388adf128c299844108321bdc00e85b30a6e1c94364856f0f2a118445e85fa8adf070c24b856e8a6714d429981c90e5a127a390d0d70d8a3a3a37dd1d307f91bde2da84a30dee45ac5d28b7f096624ea37bc5b50b662e8a356c16923551a2e37b86fb0bf5195630384f70e120c5486345958182127a2b3c03d086114562db85b3173912f65dd86a7177106ce0d98cfa8973024c0b987f11032165225bc50b199111663c68084884716e42da807d0caa117a035c5eb0cd50076307801d00d6108c8778dca884733ec1488d7683670a4c6bb41ad849a4a4a035c01d00d6182c6fe40d7807245da035c01d1bee02a467d85fd0b6e16cc36a85030aa2203c41b8d770d0e0924320401d815201ac00e85fd08b211f468a80310b6e16cc28386d5035a109a042c3191655007603580a90bfa007423f81b2803b035c03580a90bfa312c25b84fb0fae154c00e8025005e20043a987a50fb245fc21084710bd2179c2f185b11806305464a8d011a0e01340cb80852202006c07f8422896f02a403580d71896178c2fe8d0f24de341c23881b288b317f40d9c5b70b66141c36a8421035b20342a840d780d602a406b813d035a11c401885fd0b7216cc38a81b3019a11643438249097a1ff43fb87fb0f1a1f5441c881b084e1ab432044598bfa00c43eb8d7f08b217f401887d70bc649bc6c441b38bfa00c43eb85e5036631d470d80ad16d2167c2d384e6836717f401887d70bc606cc22ccc7f18c6158c39b828b18a506ce9379117186e02b20d6c4a3181244cc0668687027a06b40568c56835b16d42d9859f234a2f3a06bc5fd00621f5c23f842518121f4c06987df052e024c6bf90ef0b6a37542b18b7e812716e42da918a80d702a4035860b0bfa30e40498e3f08fa143428a80d51b21024e2fe80250fae38d42f285b70b66024c03b8ccf0a26109c3ec880f0fc5024e2dc85b50b66158c710847110821f4c3ea87df0fee116425c807b019a3224056859f027901ae03580a880ef145c89c406b896e17f43fc80310fae159c60491330c161fe460f87d30e9a1f743b987df00ae16e42db8093199e01ac01f804d0876383a035c5fd00621f5c71a8035183e1f4c3ef80771c7e307c3ec8819101e16d42db85b30a0e15442c986a900d608bc04b40938e4216e42da81ad03661c64167868b10861da406b8859051a024c14b84011ac611646ed8dad0722454c71040778bd2179c2f285b90b6a00d428b81052272006c2b1807708b238822b3c47d0acd1f5e27d87d68ff3182c68d44b78a0e12da2b3c47f08e2159a25bc0cd0bfa145423f847d08e212dc2b387d7884e440c2a945678bc6182c6448e3f1c4249bc71a45538b6a16dc34984d0896f182c25b45158b7216cc25c87d7084112de0188d1a884700cc88b8497010a159c87481d28153108c0548cd50b6a16dc25b8e03005e11fc23e8471191e3914713865b24de38ec07c84fd09a61d4c3ec84270c12348225bc0a919aa498461f85151c76183c86d84b7191d14562db85b3029213cc2a991890ffe202a25bc42308ea12047138e450cb614545f4800b0861108e2118e03096e498461f44b78b7216cc85084b71b8a02a466a81470ffa1d8c6ca80d504a2000203fc07f010a1e5225bc7f9096d1f8e0a48552896f1f8c25b8e4a8ff31f8c72580a919aa461c61f87fd0f1a36546908293050a2cac6478d6705220c040418ddf16b236ca3f1c0a919aa461c61f80210b7216cc3f1822f04b636546a280d5008212e402f87630ff91f8e8c38c3f0b7216cc70987e30ff2428685084b89c27108c701860d231e192c3128e12a30f108c9308e02a2ff16e42db9270884702a466a85b90b6e16cc28484230fa61f643ea874d101e1fdc2a984b90292033461f917f124234848c38c8ea31f16e42db8439087610bc30880431a8a192c12e8c3ea31701ec22c51898b6a16dc07c84d2896f16e42d984b70d0e36528c3c2931b29460e082801a815302a470191678c1e105a054cd21015230fc8b390a1181145de0ca9176a2cf11fc23e8471191e3914713803922cd30262dc85b3181145fe2dc85b7007e013421d8e12815334842dc85b31b2a02a4647847f01a6302660f87d7097102a66ca8d210b7216cc0548c1f22661f543fb82cf097102a601a8c090b6211f42388e451c4e065c32d8085220202a406080e1219e43ea899c5b90b6644ca8b3c19722ed428606a8d948e8b1d142e24e8b83ce3a2a35dc3f30d8e1ce2192c6bb0e5a0c9410382b08e6f023439b463180aa18c24f2c9e50526459a7a5d0a104593c9e793831906063d2a412c825228118c63188446a2f71b2c29c4fab873247da793cf27060a3eaa8bcc69d05d545b615682af018e08aa34dc69f0d361ce28b3c2851dc5457e3e390d3229b030c157513f8a2a469a5ffc48317fd))) (q (q (ReplayFast.packedGroup 6 0x2a5e38a840694ef3f7c7d882f91f7917d6807905506063e822f3c5e70bea19aa526c3d51c22458a0d0c1c103720682380c0cb21950cee1b786c7067606e4206448d8d5227921e5c3cb10b10f1642c83c515dd08f683e8fdd060e421a01bc073047a00dc3278d250f3e12348844569952e0b3453b4037847a013401b83e3017e01ca01bc073006e42fc318804d159a418c796848d8e0235e217ec2fd062a21ea17ec2fd1e5e0bfc79042fd85fa0c5c7da43e38f3e29341584037806e04f21cdc7390ad20e6a01bc23d07c642fc246863100e60134566906300e200dc01a8a9907ea337436f8a25155714946454a258e221ce23b7ce0116151c060f7840c87c708f41fa8cdd009a1e7c52682b1038606ec05f9143006600dc5958b8b098a0f8a11ec23d00e5124e8a084ca87c7237c069847f126d0e6e34d84e6856b0f8c1cd8700847b0ad42e184931e5a01346f38acd144a2f6c11e8b2a891b18b4366926c847b0a4c144823c856b01340388037159a28945ed8cdd1d661dbc5c5848d088e18b415a8c8507de33148a042b5856a2b4a246cbdb16560304831848d01de07bc15b448d891a2db423c82b515b11dbe0268acd0ede418c555476f9d66013466e84470c5a1dbc66482b68edf0134223862d0bda1dbc2498eb321fe2f6c66e8c8507de450486c873906f61c3c1ca82ee95572aac15d8a56904f076c2bc8826944b124c3128a668927285c5f380e7009a124c66e8a5107de102c39c87130279285e31686c524d9242650b8909144908f614c8f75047a3e3a665c04d241d33261f79137198b1ce465dc71319a52cae65d8231165532ee76a82491d852f9e0268a5107de07bc5668c0f1c7220a46928be70dbd1a9e79386a6991f195c32c8738990b29444298c679d66271a631c2a3238e1aaa61fd1490bf61974157499f8cb6207a4b8ca0f12e204644cf4c398d8e1b8a614c9e905923f5a60fc6570cba465a60ac2c5059a2aaa594cfab0e71136e26d813b129d247e59484b1123d304e0f880ee96972d2c7af85071ec12d2e284850b210125fe3cf90d2879f0f3c5a548e3952a238c4bf4c09a0de13c48394c039ece140c7b24be78c5a1b142254be588fe00ac2124bbb929e0dea4fbc65d13ed2e2e5c58f7b047a3f4a5c5c24904623fba5b6cb6d049208c47f84b6d9fb208f47be4b2b847a3b42235c0c1017611aa170c69505c12b2e83d847f1e012afe765847f1f75289650b8f79047a3efa50bc2491fd928167df86d51f81177e27985de93ef1aac13e8087056127ce304927c93b7441c80649d9a09a141c81949c7817e0ac24a7c6c50a6d2536257858b154924ee32e86908e1f1b3438748c3a0260c047a246a78d4e3f52234c737222211a2460c01108d11246044849108d10a7e242829e917b0c0c18a83191e9121ee43d83010626417243dcf6105f63d4a3abc1330eae0d5243cc34d05821f3a42cca05078a0eec50b484390720822420c50d13ed20e61f883ef19b10bc634e82f0906f0b542568eaa841b027c106481f8a4a2fa4290481b82821b34873833f04360dfa406c69301f234a2405cff5200e0e0c80a480183d206823fec03523051fee28285031e891fe63fc89f3139e129c4ec47f993b6271a2e2c05b182608ec67145618b8a207c2b047f3815a394a3f1c71b07191f5e1828fa48f4f180494646798fe619e23bec0cb0d3630a23b4c27b010e3c723a2c233046a3a52390ce631fc51c761b786e58d8e1b9238cc72d21d60cf2236c65b08d91bde32186450bf51af673481d2857f0afc77d8eff08e23bf215fc2bf20da11d483542bf88fe1af215ec2bd14ee2b2c15f8b6c857b289415e8a968d4f3c9c82f83011ecd1a2e3008e768d0313bc2838f188be3182c33385eb0bc619222d6c5f70bd2199a2b7c5eb0bc6191a159c1ff0565158e8e4819c8a6735d42998d2d050e3542299cdc90a6635d469682891aa114ce1f883ef18ce33641044515a19e05de01a812c82eb05dc76081751dd103ce0798d1689af16fc2e08418897b49e40b744b78a524972079c0f31ac20a146c740f381e6343464240f39c8e145418c84b709ae12f404185330ac636a42b780f305c20e04355456f863200b43038785040a363c12491910985158e0418b588a67020c26b8df90a662d646d445338a2a391c25b84bd0a260c6401686070d560e0417092890f4d145626b8ccb1b1e0a4c28a45318c0e2afc8634515990a020c26ec0391975135e6ec82911b1d12de07c80f7096d12f634a8693096f36a46308e30892b12bc3a2446181f213fc34984d6888719c40af9155034200e48ea444187ea1a0439c44198c4a110a0ebc1ef080906c60b486ff074d05fe1ac817e81531894936401d894602a400e86f70832172486b8599037612540d884b70a6106c624a84190946435c0de81bb03721bdc2e4859722d6145400e85b1088206c446188c103ad110643d887903af11040eb872d01b2137429b41d78d161ce43ca86c908c217ea0d8c41909461bdc2e485970b3215c48d185cf14562d745cc871d03621c641e5877d03ad125620c86f7094617242cb85b9170e106425190d7037a1bdc2e4859922d6145400e80a90b7216c424a86c50e4215946e08738892b125425e84b317ce1a9c5f24495929e1a9c4a644418bda17c422084948a2b16e42db8b8908321bdc25185c90b2e) (ReplayFast.packedGroup 6 0x27ba457c5bb0b82130470c8bf1090231da456c60f0cd522ae5f88c7a915300246fd48a78bfe180c691431f8b7616f418f8a45147e15ec527431f8b7616f4628831f1781176e2ed857e8efb1a0c2e083f50ef922962ba84949147166488948a1894e437244fc00b16610d4e69c8352913b22744ee854313ad22762a28d1291330c440a3880c89fb03e427e84d488431b5421088978fb21f5441d87510fc1224e18c8f4691231b14371488f8e1e0de2446d00d209a0c0c7cf488b9d8e3b941818ef49113408c7ca8303200d221e0898ec0910b3d1479983031e3d01960e281bd00c916262c4849491071fd40cf4881811a199413f487f8cea21f61668eaa90bb3f441828fa89063481c074456197b6127431841db82ae076c2b048138dd210fc21d861b090e20c4409885c8103020478d464183b6253231fc51709c9174632085d10c7d18a63148f888bcf179c61f47fd8bce1ff237bc5e70ded158e2f3856290ef179c55048758bce472a439c5e7239121c62f3912890db179c4b1486b8bce2962432c5e7239903662f380d890b7179c4bb484f8bce48ca420c5e7221d20de2f39148905f179c64947f58bce476a3f1c5e710c91f5e2f3884e8f77179c89a47af8bce448a3d5c5e7224104e62f381388cdb179c336476b8bce42e200dc5e7003517ee2f385fa8eaf055416d831b0f561ebc3dd87e28e8b1ed43d8877b0f5a1ef40bc831b051a0e2a234c469050a46e2234cf8d05123b3a233d0d308d2119c8a6468b8406114e2298b0a8b8b3afc18c8ee28b1f3af4769456d8fae3e4a29cc1c515dd0b461b282d0878b0fdc1e242fd875a0bf2245c2310e8906b630181ac85c7058c171448990b6171222ac60510811136304868a88671b0436f43e781063eaa00ec01d19810eee00e8d84876300746f643af803a38b21c7c01d1ab50e2600e8d0a870f007463c4385803a385a1c1c01d1c550c867d9859482ff077c0bf431f8b1e43f2169c24f21d90ace1d783ba83cb0d344c741e38e423ddc7ca823f1ccd05660ac838e83bb03043ca41af9db20a2c7634137803a374a05bc89903fa07fc41080b7113237046d984c6816f22640d780b7154621dc15984ab10fd02de0d782d3113202dc10081fd03fe2a8c91e82ab10da19cc393887f038606ec1d58137244e21ac2a78880826f21cc43a81e7059a0ec475540b785a6226410081fd03fe48f4155872d0e4e070c75483ab016e225c4498891026e223a05bc899035e02dc91e872d1d5207fc0fe82ab037607744509227110a153c45441dd913206bc05b88b3040248f439381ff03fa0aac0e183ab0376489c0ee8e071105077610081dd11aa04dc45841dd8402153c4458887026f0b6c167900c816f06bc0f285b3113237040fe81ff03ba02dc09b8837247a0aac396867301663aa40f188a2826f22640d781dd016e0b5410081ff201a0e0c7fd40b787020fdc15988b7016e07940fe81ff247a0aac39686730e4e070c0e48ea9114e04dc1a6888a826f1d241f387d11d161f342b887f509161224219844d0a7215b446688cf0d7e04dc22a41dd913206bc0ee820103fa07fc91e82ab0e4e3bc445742b39b8223220eec1e51b82080416a81dd232a20dc4558d0d118a15e42bb888d0ce2232a0eecdc1075a0acc455876b03fe0a3c14b8f8c835f36cc44c8dc1118e0b4c44a88d10cea16e410081fd03fe2a8c91e82ab10fa21dc39687270166070c0dd8ea90756229445683eb03c622d42059227075a2224469889d03ba1cfc0d782db20020e243ab41e387d608040fe81ff05aa1d1c0f1900d1ff63f9c1c28387063e0c84417486fa25a0f6a169c8991b822a8c6e582d310ee21fc25588c885a7080444c923d0e4e07fc0fe82ab03860eac3968ea9154608bc007918d0162227c169887310e221bc16d8b6d1f5d227e100887f115e229c4458dc9113d372e44c8aa3045e36cc0fe81ff001e234443e82d310ee46340584dc985b6016475148779b6622646e08dc910ee21f26e4cdb31132370425a84ad118d371633a87ce90ef12a443b48b7916e0ec445742b3840207fc1d183a503861c9c1594dc181961a0c1594db391322a8c0fe879f03fe0aac6d6c1bb245917de2fb85e90cd536a68028f069b1f3b341448f8a9b130a141498edc9aeb1bcc38b4d67895e162c8ca47e38fc60c8a6b0ce11074534360b48d0c9aa3354427784f31ead35467ad850920dd0b4616886370d1d3516363837497730dcc03942e385c60eaa4adcbd7177212a44ad4d298c4e09748b4468f83ce12a433a868e846f186430182370c79348630486011f45345e3fd8f4095f72bec878904108e240da57dd03f209211dc819417582ea40a21dfc3bf15f5343610081ff0dfe0eaa347c7470d1d199e30586668cf319dc33c8e888e773e7c39d90328e431d143904d018e4e1c5a67dc6c70679337604c8ec099b31c9438b420d82ae16041e3820c99ab0d0488c4cc98b4e148a501ca031991333e1ae8369161533267fa8f95051a3b9a662cf6d1eca13cc84848378cea20da604cf6d1eca13b47b14be79812141c277907e9717130426580c109411a260ed84a90cea1a225b6c247046239fa595c24b13e52bbe0e387388797182472443c587960f1256cc7250dc509064848240917b086c176487b917a21ea569c32f04552a660f592268ef304cc1f5877923e5)) (q (ReplayFast.packedGroup 6 0x1fa43ac87e703ea104401481cd047e04340798111033235a43ab851b1c0a30ac6d086070d26010c87c8c6b02de085469a861f046a1e0410c8653053a09bc46b8d54846f0bec014810d01e6348c2ad8d110a5213c411b8cfd080a1f943a984d501f2325c28d8d68880b011460b804305f63444294823f19d600a40e6873303a210bc25b843f19b6130c308832704b60854113801314960aba11bc045182e0bec6888529047e33ac691855b0052073408680f316921f4c3a687ff085e12dc27e8cdb0986325c10a81990ead085e2ec8c2d0896130c36a8236838f3134225816e808b071c10b81cd0b8210142f7857f19ae325c1f084f11a4a133465e8c9b008a187c25e8cb9006235ec90f44bd9a860f82202c2fb005208fc08680f3033200d46b4812917a213ac28d80f51b6a33ac6d38da10d26181c2ae41c785f600a411f810d01e616fc2e08405033200d45e88757088a071a202c2170b8215fc1f085291a4a32f210bc2fb0b82044443e81bf1a4a350c29082170a52385418c8d02842f0bec43e84f30b7e2e3a0dfc72f0dbe16ec2df8f68805300a46918de10522365a014c1bf097a08fc6ce8cf7063232cc0818405039a043407985c109e2085c01a8d2517a2373c09681970a3631946e68029243e1f4c3a6842f1a6213360258214842f06fc25e8cf7063232cc08680f3042e49d46e64217837e309c20284bd039a2d243e9874d042e096c698842f09ae373a10bc1bf19ee309c5a487d30f1e10142788607047e36740e684cd063a0c9c69886b70082085c94682b91ae5133661d81cc897b08fc6ce8cf7063232cc081810d01e605bc25e8c64837f08fc08680f3062a0c5c6758c97020606fc0b78c4d097b065c87d41bf880a0c5425e8cfd09f60c5c64b823f19d607342c387d30e9a133466d825b0c4e0c9c8b481be8b0f181411f8ceb021a03cc5a48c17006a2f440cb8c4d0056109a266c315080a17040df8d25085e340a10ac25b042906fe18a8c17080a12f467e823f19d607340df8b490fa61d342668cdb04b60c9c5f944cd885e135c68144bd862a0c5c64b810d01e6146c8da84bd1899101617d8d111c7a0c546eb42fb821a03cc26685d70afd07360e68dc705f636dc18a8cf085f7073408680f31b8e33c418c8405195d0b6600b8280847f08fc17f82fb1a4508fe16c823f0b0e17ba3abc00923d1161e08680f3080b066408680f30b7616f4588423f8b0e33da0e6c84d0eae08fc01a8341039a0d741ab835f0e5e1b8c5e8810d01e606fc0cc8405136d08fe0e6877f182e08fc0fd810d01e621342eb8d1106be0d741a085bf0e5e1b8c643477f861e092c62041cd909a0434079877f1a460c2c67b8199039a07ec2eb8d110eae0d042df872f0dc614a436c8857182e053c4f5477f909a1d5c08680f3039a0d04397830f060e29246f081990dc61dfc275851b1c0a182401884270fba1d8c67f8c4110af00d45e8477f8b7616fc3b347578eae1dfc6da484d909a348c1888c96909b0c341878cd6839b0d0439786e306821cbc0e68207067a0d040df8c5890670c146ee444b8b7e1704225477f861e33aa3abc2f905ea348a225c62508951cfe39f835d06ae26b239fc97d06b229d2394c0350251161e2c38de105f636d235fc6270c9507de0fb8ba68d6f34c411a8c268d2b306c619842f8a5210ba345cd3d186608d421b45db8b7616fc3458fd68b0f0c0c18a8d9c8aff16f42df85ef15ba21f466345778c0e0c0c35b455b8d261a546888c6119d5138e18289f087d323fc47c857711f50f2e1e58609235a10a218fc605230a10a20e3cda70a52369209ac4451a0502e61f480b90efe46da086c84d0b7615fc5ea855b0b7e21342dd857f1792273c09a831f02da22ac5ea86750b0e071c08885710e52138c458810d0e7e2f5c38b83d5115e2d5463e85db1b8e36641818cf08bb70f341b9836f152a2cf41018756821b16ec1e685bd179e16fc5e487290e5e0434371871706de0f5459e8b550d7e215a2bfc31f02da21342de85db0af231b218fc31f038e15fc0938571109a16ec2df872f021a1b7c45790c5106515fe4268e790afe16fc89589cb0a962ef22bfc5bb17aa156e5b58b150b76273c0ef85bf059a17045da86750e5e0f0408686df0c662f1a18fc84d12ce21342dd8a3f0a8a15fa0e3c84d0ae206fc0e3831f033e22cc2ed855b0a8a259a458c1bf19a9156e2b881c7037e0c7c0cf85bd109a22cc2bc88b10ab6138a459c8b10ae2071c0df831f033e21342dd8a3f09c6044c4e74587909a16ec2de858717b22f3c2c18a3e8b0f161c5218577147922c618f8c4707c2182c335865d1939161e2bc858d17a5156e08989cc89c721342dd85bd19990c7e2de85c1224e21342b887290b7e04f438b83ad063e0f642c385ef15ba22c48da84e310fa156c71483191a1121f671e83191a21156e2ad84f9177d138e2de8cbf198e138c65c45ef8bde335c64b83031955161e2dd85c1162e2c54586858715e619d40f3887c8bdf17bc6da83011a4522c62b8851e8b0f2c5c2548b0c863f22bc2b885bf0b7a0844274851f109a16f418f88b10b0e2d32458ca3d0ae628e2457c5f30bca19aa455c84d0b7616f42e08bb3176a15e451b48338a4a20cc28e484d909a16ec2e088af08e611dc5d8884d115e16ec2e084c108f611cc45548af8b7617044578deb08fa) (ReplayFast.packedGroup 6 0x24b23bfcc1f0cd51da63758d4117351bae01d80aa8d63307c4ff919681a324cc89b87690d620344499860b0dd51cf63058ab5050d1bae3c082871e6204f2068c77f01a1121e7e384871f8904863008120850f363c14382951d8903463af8e430ebe1da4358878f0f32034414382951d8a394414c865d04aa004400b827d0e7a1baa068c7690f1e1d7c8a086b11d9a39b412a80d10dd624f41b989410a9e23923ccc7690f460a1c14a87991d891e8e3b48ecd05123e2c3ccd0e505311e3e7e782951da11cf61b682650e721cf23b4c77f0ed21ac43af8e430c160a446c487818cba09f414c8017058e1ce491b47698efe1da4721875e8ed31da43bfd13712651da61488d890532197413e87690ebd1bae37589048ed3005c00886b1058e0db439c90e519a61d6611682648e730db475987388e7b334c116473987de176c526473383de03ba397c60b15691bee0198cf28dd30c447e846b18d62075c49946d38c1601ac32346bd926a2d9235dc21504591ade21f80aa8d63101c3af46298206006a2b6c6290ad91a7618683111f491a6e1868f9e8d2f1c4c17d46959f3e3bbc14b9026839f06f40e780ee8d17041c0a1467b861a0c447ee463999f60cf431186468c530c64461461f8c0e00b44df461d901e154230dcfbb203608c47f54609950e2a2c2a2897c847308e41228f7e8bdf46a404884691f3e0a347fd45db85be0bb20b5c6f302d51766434919d15b9175e18983151e8917065848aff09522c1a2dfc16702c6006a1f0c3e1240d16f6775903308ea40c22ddc76d125116c643d885d1e4901be2ca806e8b0f09e40b391bd055d15fe30785e68abb182c7f444298c1210a2029c053009e071a20dc1c3083642c433d849e8ab7043c35182728aaf180430b9259059218e2200c513080245145f64543806a074a2a0c2031f4514f61cb808b0d55145604581c689fb039411b44f38c161f5c3e244d789ae053c0a48f2289af39ac0a58e56800f001c31444d5800e220a269c00722f113460038c62899f001c647439b800e0e6a266c0071449130e0038b28897b001c35e44b7800e1da2178c00705e11106003844088af001c28a444b800e257a21fc0071c1110be003869a882b001c7a5440f800e3932202c0070d7504be003812e87c3001c50342fb800e2f2a16fc0070d3909be0038798847f001c9024237800e2102084c007021108d600387f48433001c85b4217800e219a10ac00722c907ee003886283eb001c3d141db800e1eea0e9c00721a9074600390ce839b001c39c41c7800e074a0dfc3411476263479f416f83b20ecc37d9170829b05340b78a9f0a8a2a720b7c54b0a8105364c089830a7a261209ac8710dc5046e003818121a9043632e827d1102467207ec0330ea903ee2a4853f164903e658f8543163503ce0a4802880bb270429e854b1379001e003805d1329033e5af85451359017600385bb0b7e1ea45814045804608d426740298c0a20ca003c045000e00a402e803f01e6348c6818c1703f6325c010814909ae130c06788a704861b548ae40f38052001c0df84d701e50176014800700ba06fc22580f3997a0c6470a405d8b7e170409a4029800e00a411f810d01e604440cc875700ba33ac68190f9038d01760228007005204340798d690a3613ac0cc875700ba310461582170c0e00c4415405d800e00a408680f303321d5c11f805d0896369487c8bd118e2002c1468b591ab1017602280070b7616fc39784c30dbe093c07e91b31fad001e02282fb0052073411f810d01e608dc0038da70afe21f461981991ad21d5c28d90f917a2008c2758df51902002c90f816f0fa608543c7868b053a0a3420a8d5e800f011411b800705f6017408d85290052043407985bf0b7a10bc07d81990bde03e40a68043081e10ea0a6cc410632304208dc10d01e616ec2df872f09861b7c25b8767188230ac18c851b182103ee003842f05f6011411b805d0052073411f810d01e603ec6b487570a36368410a8d3481f7001c21782fb008a08dc02e85290bde03ec08d40f9839a16f42e080f90632326c65f88c1042903e62de85c101f22304714411b9c0a0c6465c40fb8c1a07342df89bd145a430c0898009042a326a02ec5290b7e107c277805d0a422e3a02ec4ef0062487c3e987ff085e14a401481cd047e0434079811103321d5c07c869309aa001421f80cf0986017461282150d29017629484ef0062487c3e987ff0d261354002843f019e130c21d80fb09a21f64407883b0fba1d8c217860900520eb40e6823f00ba053408d821504b6301c0e886d10bb5074621f861d0c3604342d881d0823710fc30e861b021a16c4602811b03a3154435886e90e7a20b4409881c823700a408680f30b7616fc354854f0e2a2fea02ec5290b7616fc4f3896b00ba155c25586d3104d03e60e6823f1b6a31046a384b7042a130a003c237008a00a408680f30e9a1f4c0038d69080a13ac10540078fca203c3a987e90ec61dcc294823703ea1044022810d0b7616fc2e085ef03a2335c62080f909e60524010811b0086001c26a84d313ce275c02e855708ae1a5c255874103b507463f287530a5200a40e6873303a20c64303869309e230441f084d501ea086464d832704b60ba416f91588433010c3f487590fce07d4208861f046a1e0410c8653053a09bc46b8ca0880b))))) (q (q (q (ReplayFast.packedGroup 6 0x17ea135c09f013a23d212ac4cf099a19ba0d0cce919a1057e3178ad2828b081c02d82df066a133c2fd40d1a1c615a2055c20700b6071c09c8414811b04e40e3401f840e35e45d4829f16c6270c518821b04d21d2459c834107fa04cc3e487cd0a961ecc3bd8b9524560c943268b9f23e22e92000c01f01a20004633890f011a182c00080d10e5e025e6a082ac811b0004132800101a2319c6ae4001803e03442fb8295011a00046738eb31735023630582911a8244448cb84c48003007c14a8bf10122025c06883f51d6604f45cd87030156033405f8c1f232e057c89b808d0cd609ac7928e6d1f863f3c2fe829b005e09546bc8fd10f3609a42898bed0f960d0494687dd0fb21f54021876310761d447e280010fc218c42a7814513f212fc5b040ab827a132c26280ab015a07b42d29111019600e40d0823f1275023600f80d11d662e6c14a813d0bee465c0729137127604840464295852a007c0688eb3173633845cd803310ee0fd40709197127613440b1810722c604f216bc2d707a2287216bc3c9078e28d214ac01f027a0a54056913b12590a5600f80d11d662e6c143800d027a22bc60f91971dee447c3489163117a35e20c9c1930312071a143c0ab19f202ba0b4cc1f1159057e07286fa824302fc1fa80a502be19c411f882f00a619b434540d38cf63caa015cb9b19c1007e06880d3017e025c00f8ecd0056069c07481e9011b0a7c1668a1d079a2bc2015c0d1012e034c05f808d003e3b3489b8ed31af209641fc8eca803f025c143865d115a17dc06880d3017e0234148878f019a0a540158e6d04aa3f0c00f8fc501a6034404b82870cba02fc090808d0bee0a443c7802b034e0a54939866b0c1e388c5c182cd16b5023675982b08057025c14380d1054a048406980e7052a02fc1fa85f705ae00ac250813d011a454c39b913702d235e44149163020e1daa015c097052a034414380d302420b5c7e292611f8600ac3008487084a1f543a8855707be35e48a084c087bf096468c42d7a4c249cc01b8e23043609644dc8b3303ae3edc1a68b5a82430b5c04b812101a6034405f80ef01da1ccc60982870bee0a443cf82b116ce1884166825f0b8220d41e08e371f6d0b5e04b8fc9052a3b3a090c0d301a202fc07781e90e66025c3c781211d9a3b3c343829f94620f1c5b14121812e1e3c14a8fc901a6034405f80ed0e66033416b8687052a025c300802b08fe2f946bc87d5045e1d443fb8121184612ec3088fc5090a32b2069c0970e7a034a06ac943059e2eba069c0d3092624b2069c09701a60a547688ecf0d0e0a7c72880d5127d0a7e04b80d3052a3b3c068829f24021e6214fc09701a60a5476780d1053e1e7c3cc429f806e0964203892c81a7025c06980d10f3e12c43cf87991f910a46305865d0521034e04b82870cba4a3c04b82870cba034c14f88ad1f850a7e73683df1f9d007e300841f003e010c02f8d1d0eb6388c3a6829f21a50f7e12a813d0e061eec7e840d3812e034c16bd2611f85034e04b8fcf050e034415282a31d9a197401580d31f920b5c22d8fc50c2e12c4250808d0e6e0f7c49b809f090623d47e6859d17d23f2c49c4487a1a6388a22dc02b0c02107c93980370c623f1c7118259090a01ec2128fb70fa61f543ef875108b6175431e86d71fa10f7e167809d02410b5e04b822f006e3f14766802b0c0242247928509084e1f543a885570daa3f42069c601053a1a1c069847f17ca1f743ea87a10ea21fdc25d848707be174416b8fc50da20fdc01b821b04b223bc7db4487890a08bc01b90d3090d1bee01c84fd0102014a199c513063227ca07ed06906323d5204bc7a30cba03442fb8097017e1f9c07e860b05231fd433440fd8fd22fc43d1893b01a2025c05f80cd0cba0a441fa80fd01c604f4072866b0df644dc2f08333043a09a427e87d71d5a42047af861f0f161d840a480008faf1bd489b88af05221f5c38b85a116961f965ca82cd16b90cce3f281c11c160ccc8b140fd8fd21e8c49d80d1012e02fc07e813d10263bdc078826922c607a4457821104e5204e041893b07ea17dc070886b0ed61344083916281fb03f46d847e98f46197494787e88feb0fd415286270f511fa60688097017e1e8c32e87e705220a4c784824901a2025c05f85f70fd2087c3fa8e55027a1c0c457857f1e0a1eec78547f5812e1fa43018293052201a412c90cd1df23c14018813d0e063c2c18786d7035a1e2441d85070d711fa604b91371af11f9e4ff82b08faf08bc3eb839d038e041c13947d7a2c619c443d816913e613ac72e85ab0fae29fa3f2c08301a20fd411f81c7015e0e7401c887b0e73297c1668a648df709241238eb0812f1e8c32e80970e721bec94782651ab91ea6323887103b51ce604b87a31276034472187a880eb04f449d8a4d0e72041c03a47a990a6086c09e80ad16d219c43c0c8af05d9025e148829301a2025c3cf87991e0e12c63c084c8812f1e8c32e8293052203441fa85f7054a025c784860b09e6189c32381f50269025e3d1865d05260a443d480d105260a446ae821b043e24b48a0809709963c1a04bc2490d0e24fc5d48b39138603542588e55012e2adc1a38ef880eb020c1fa800d09a207ac03a47d78a2630223ddc6d50a0e225c5a447a9915a3c123d1c0d10d62034488884c518161e668538781a282) (q (ReplayFast.packedGroup 6 0x17c2164cc1f251d0b1616682c50592244a166c2cd09091a2e09c8374859b1a2c16689868d1725ec2a28a788cd3133c947463d8d2e299a282c505245218f2326c7c3170118f61f7801f0c2f112c00045d5832a124a2e2c0db03a21daa27ec5c509fa26ea2e2c8e912c204644c545a585463dc22c7c627082915a621785208a6b197409a4527899e19aa225c60b24be334c389844a8a0b007c305877f1265020601c808089b30a9413044c3938e123639686e2890f18948bd401f803e136215dc0331206439415d892087bf21c436f41a988e23c5200fc1a90986007c1ef875f17720fbc38e914704c6012c35d43df8352007c9148932871743bc8b9431b814621d215dc81504310a2637f8a7c8353007c00082890ebe2b5c15d831b22760f5475d91bb0aae0d842b4836d03510c6e00f82890986439414c801f0512149c15d8ad7091a3aea15dc01f05121d7c261813d2276370a144c01f1cde0c6c09e848706da000400f83d52376279475983ef09a644ec0f7871509860aec06f854305121414585428993ca0f7c2c782891a3d0aee15d81ef07de303c71c91130bde20a441e431b890e0fbc5f884c301b6038c0708001027a1c5489d922f0573150c55541a98986015c00f8001075a155c56b8ebb0a6a152c09982b905b60d543da87b10eee1eb43de8151063606a41c5459d887e02ba20fc011083d15a64f282bb0dae280a282c2bb0daa27921fcc41504c90b3e217916085770fe414282931dc10ae615d892b05722b1a15dc2cf05762432261c01f15aa121c28284c287170a141c5454b9216152a261c01f0986244470f452792ba0b3c15d89148987007c56a8001090e130c00f85268aaf23b416782bb11b514d629a8abd11da044c47e454b924e0ae45614535859e0aec479452783de03a405e83ef04ca143e1168cbb0429130e24384c309b214161b6826889fb2aec0898a008987130c26cc01f15a9134602982248987121c00f8265027a44ec903822d00d7178403544bb83d2067a258c20700b61c4c6cf8468890f007c4994469842a105219dcd6505d900fe07280dd038d007e01f801f0d6235720fdc00103f61c4c156c3f5055a0abc027845a83f7334c75b916c81ab25f4545854b150903467e08fa7060a3c8a01fc01f07ea000409e8713007e0f543558011002e22bc55a8d5709b207344fb845b02be0cec36690d9185100fe000813d0e2614f400f83f5156a214c2f084d9017e0734158803f07b624ec0f48ca708d203ba01fc01f10a602fc55a84d90562000409e871307ea0734066860f0bc2121c45787150a7a0e441eb80d10da21b1c1ba81fb217e116c4c6803f240e1d5c4b986a71c9e21244d8805f22b64962068c01f10a602fc15883f5039a121c068837f01aa0b141648203131a288c53b84690b16444c5bb40d5803e214c05f82b107ea0734066848701aa206c19b81c703e230a2249c21121f503560fd90bf08b61b3c90387570a4e25cc72780d51091121e39c82c505922bda242cc1514f511a68b480e7066e071a22dc215045511464c88a02884b143c60442e78dce322a14ec5f305010a1e17383ab0dfa17ea0f2c287053a0d1c0f243fd8212458219acb7113c20d345a142a38a12142c2829094853b239416789c2846f00ac58540d58f2e26c2015c9990a9e2c7a00fc01f24c200aa03ac9f7055901b632e85fa8057007c000802b00da24b491390e51d6606ec62182ae80db00ac00f86e704b2319a015c01f00023acc03a892d066a0a1c59b81e5069201b486c802b084a0ff435480d507aa4394355406d925a2cdc19a8eb3045e0fd414e800104b2100c3cf8907055a086487284c30d562484036839107aa00d466980d5246e111c35485e50d9e26c429387931f060a4c76b41e596720b3c49140759d66007c4e3821f04362adc03a8d390546390203ac29d016e3acc4e3821f017e086c00f8ab7040e019c8cb83f50002038c5cd80e112761dac11b8391021201d486c852110c22e5c5c9854f137501d600083ad00ea39044b989b50d0e2ce40f28b62884b444485384c908d1107e00b814287fb3c0c1498fc087f33e3c1448ed085470a8c36d86d90e163f82151ca05052605a678086d51e05033e7dd82852005007e067801f04ca3acc151919702d20aba1efc28505261712151c60f1569033e00f826504d20004067892d06e63acc0b482af027a0f5489d87150d5646bc005801702522aaa0b4c92d01960a8c2628168866b25041678bac82d300042f78acf214d033e00f826904ca086c0d383791a56069c00080bf194e0f941ed86f506f203a40f883f5039a1b1405382cd1a4d029e0678b6080eb39ec584401f803e183c0b48768803f099410e821b043e09a41fa8001003e100c1b98eb317360cd46978cc300ea44441578447098a07242e690a7050e029c1ef83d509a626d21efc6690be6133c36789b50ab614d2053c5e5136a09cc228800d07a6029a143cb09059e245a00fceb3125a02fc132821d053a02dc1fa80011736465c1f3893b072e007c09e90ef01ca13f409088af0422071c0e685250fca21842979160803f00044968265017e2e6c0488a21226233e43db801f059a2d844d6854b0fca0f9438a852500720a1a1e8ca0f12e226ea19acc49232d0c9638981cc853f2cb41a389ac8537350415841e583ca270a14ac66f0dde) (ReplayFast.packedGroup 6 0x379c08e87c7106a21262ae86210b29207e69585db09510af603982bd07de38e460781ef1052173c3f444ab8b9e12aa26ac18309a9203606087328f5b2c3c3d684f8895712ac40644df89be253a15ec07322d6207c01b82bc903f0dd41bf86c700e600546f390ff181e38e419f8835102a207c08e45a98b5226ea40fcd43103e437c5bd42bd857a48043f4433f87e60cfa41ac47306fd1e4e36386de8f1f3c3c23d908a895725144a584ab176d1a7634e8f1f061e3d1239fc3171f49094e12982451fb51a6e34d8f3c89f320d47d144418f1e1cfc27c8af0867f27b43c9833e842f11046c382168fc715dc803411d823a45ac03947999a5610141ba43df880a116a08ed26100020f7c0398e39023a018c14285bc8cf717dc0ed43df8aba0a1408e80731c720f7c33d4793806a1f8c5e845578aae3e5a1efc11d00e600541ef8d2b03b90f7e02684470bc217ac1ef467b80c616f633d8b808ac3041439444758f323eea08ec11d006e158432783539e5a3eb41bd8908823b212408e8793023a01cc4248ccb1fe6350c23a8bcd06f60d4c2de411d823a2122391c1030e4515860398e39039e012c2b0884d9ee63eb4392845a9093193c14280731c72303c0e78849109a215c0f7882910a5215e1bf824111c5214e47188df12b61fe42a78b80909b2f6c7d692429093449424e837f135e406c8108f8112b618dc4e947939a861e4c471837b0481210679e8319209920f618c9266906b3d0c18c905690670fcc36384ce905f2c5c48c84b5162912a62b68884894b12945ef44759fae27a446f84750952129c31b8be288eb3bcc23a9042905b3b1c7cc84791f3920ae0d88a4d217a16ba413ca15143e25a452385631401207688891530e01206e7948c12902b17ac2f1864a90271fe45b383631f0120364a48bb5095a2f523fdcf3d0a2241323fbc72d0e4e1a9406c47f5a05a3cdc28990248fd339f45c047e79a56271a3f2c5210a4a13a42cd86668fc707a411a47d794aa141c28190368f8b1fec68b850b20a91f0e305864b0bd64a3a3dec40f251d12a6254889c8f6b443481086d520451ece7798fa3052e40aa3d8ca81170a18dc5c1402f805e3e4a3d6cbc5152618dc5e147a38a4a14842cb84e88f27332c7d64695a076411423c8ef48aff17dc2bf44ff89fe1a52350c4a710fd19e625386788bcf17dc2f3456383be1e4a200c5f70ac506a625181a8805f00bc200464180021902106c0010419138e28984e28b0f17dc3f142398d4208e2061c0c30b0d085610382148ef307543bc4679858219e23d0c4ff10191e4e33b887888870f5c22142d585aa2542207c657081d16f63c9901a850b0a142de903f08f23bba3cecacb20e10c4e18983151eb9169628085a485470a8c60145a58a0e1692067c0cf1eb113e61b1899486d306a484c8f1708f2423a0d4c3690351109627c84252125091e75382471f751e6e55f8fb88f33092483d4793a03211d4773435786ae1e3e39f8a608eff0d845b9477786b60d644f1473586b22712385cd3b06860d644d2447f8216071a0b3c01702ce2cea1e7d01708fe3b9a1dfc3bf15d10ace15983ce83531c2c57c81a88cf719ec4dc472181ce037c0e3456d822215b230dc73505d1122e1ca8f951cd608ec7bc43958e42122c12382451d0108e61ca82ea8467186c11c82328ec7014c114475b8146029400d473da4c21f1c682473990de0f92397c207044e085602d821484e31c3c5ed82708e17423c57c8f108dff17dc0d181a5006a21ca37ec1c1011e04e22c0c3a902c6176c1d2448187e604e400d81c702160cfa239cd450dbd0da6240847308fa3c321b2c5810af22e020dfc1bf24390d5e667836506ae0d7c4db436596160da41b289928df70df412042339f3e3f9c119901a8daf3e6481d830320151b3e1f881c68d6300047758f99051a3fe2354c1d10212148234bc13906f91a5601088988cf715145be463992fa15145434617970246545ad4243a0563a5c1218fe48b8b3e5c815824f1d2d155e79b83192059050e76481428a9700046a4828b19c513ce0008f9f05163fea242c0010d2906be0008485035e0a5c1478f84835f00040d742c79a5a0b1a242c0010f3910d600090151dce0a5c7ca43318e261f12164c6c502850b1e0008d4923fe315215dc20700b6143a142c5bd08fe11c477641fb8c0e10d20f2cb0b132e153c58a414fa13e0de2069c33106f1025e07085c4803f052c0a78e5a8003000400f82c90c16025c1638853090a1aa4069836f1a8207ea069c6a9012e0b24000801f090a214c16391190376123415740cf81a619ec1878f6a812f007c06781e504ba182c354809683cb007c067825f05921d7c1f780010c16079412e8557050a489c15d81b9140618e4358854a850b0b2400f875f07de185a0f2c6cf246d033e00f82c900021aa434b83ef0896316c1b9828522222cdc26490a703ca033a142c01f0d2e00041f7844b06e6098454c86430d52007c279860b0bee0a143ab8135045a195c20242858592155c26b82851342052c0a78e588d9f46ec1ea875e8d630d1c75d46a98e5e007a353c08b1ad91a5e164892c8cd30e4417585f30d2118f68a583dc8be33eb41bc458f8a560732282c58f04c10b2600f80010a0a12142f882c914a117c61f78d390dba19a2242c60b22de32141f782cc8503022c14042cd8c7a))) (q (q (ReplayFast.packedGroup 6 0x3a347cf904b049e3a721dfcfa120a6093c74f408981121f1a1d0c32906560e8429c81c685670efc42c83c50565199e5ed8225154e013c25043bf878a0efc42c458f8b1e0732331c4cf20ee0732325cab3094918768548b828bb3127c062846c8ba73e4426241238cee048a2e7c18f030a071a005c00b1421163e10a86848acb188c26644e580ee15942c784e48b77452c26545b1932a2ae45848af10ac62b8a1d0c1c7074210d22c2c44d0c0e180c84b457b80260a0a272c42f09c915ce58e8575161d0d6e1ad8b130ae62c52207c9bb150a016449c437d86fa43843b343a58eda24a41d283a30d3e39721cfc6770f9d0d6e2c2857b164d0d4e2078666869f0d4c17642f18b764412151c82f0546247a0c5c18b0d6d05ae11382150dea081c02d8227044a134410a8011002605aa16cc663073e0b64178434986920d3c1ad834316890d261a78b2f06922dca2d4c0110d5514564a48099147d0d3e5858af5069e2b9220cc41906220be47a444199ec20bdc82e4087810e1452144c28911021ab2135c26b2119032620c8449002203242368794853f34ec385829e850f1e5414380c90891169635e8ea50e6a2c2a2a4c1c90df90bfe17f83171e8d151e38a852486af098403842cd951e25f42a38a8684a310bc2704245848a0944739405d80ba16a207dc60d0acd03e658580fb01f10b1658585490a9a2672038c0710dce01c4305864b0c461b8a00fc01f15cd06fe0df809f013a23da0dfca390132251a038c071000206fa038c00106ae01c486c82c5059906fe0df87b5151d168e548870d151114be10a8762884b14bc1fe435780e2102421280710c9e102400081bf17e20d5c53a897d151e40547ca9017078215344f94583847e0bb2245c4491562328a07cc0f916150e567cf8e9d0496406a0f1c1e309160e546dd45598c1a45ba29ac9f31ccd07ae0f590168a23003486144f980a61d6a26ac1ff0a6912ae3ec86d50c39129635c85d30d650d7e18a906686a3000480d43458b06254a038c3451e5a0d143b78345040600040388f94868b0d141a888910c110d461a8835c80e301c466789c506be2652038c071151d0d76448813486a300041018f94868b123456c8345080a0d421a2c48d15b21b8c20286c50c120d741a289a488ff0be47c9444182160ea21a8cae3132a0d4453040fd81fa3eda21ac23f05dd10961ab843488371764440876c86d31b9c55542fd8bb6441c081851e854712cc257891c850f036424c41a98b4a0a8a08bcb0515fa2bc455c8b090cf22bfa019c1a906d200cc3c7406f8232045c4b3403785fa16c2019c4831e25005600a83f507de294400a83f307de00cc5348d6e8067493c00ac01500e6038c8b58015159a01341438d43006e012403980e300661d540318d2b0c1216f4037841b11bd0a1e00a807301c645ac143441b8ff2428c25288be850f0054566804d009200dc03180730002038c0708219240e062420d8afb0b7900de1438073002a038488c8287002a01cc07185cf002a2b340268036850f01cc00a80e1159a013407180330eaa435c3278fad0df63cb20b1c163050d0f3e0c88187038d0d866f79196867f0af43da8b0a84831cfc78f423f820e11fa0f5c9f31f29073e0e8812c823b33146048511084901c6530836112f900560008014806f3eb41bd40159bce047487f8073039e005401b872903ae06640f54037806e047401a875521fe04b4038804d039e08fc39485a30092018c120881500e6037c07384c1009a123464c84a121620862120c2410c1108fe0e7811d21fe1ca401b807301ce00d4038864f06ae35bc77390210432061480f87b10906498480b41cf823a43fc394803700e6039c01a8071039e0fbc10c81830815073e08e90ff0e5200dc03980df01ce00d40388049047e04b400a837f06ea1b1c6f2833f18fa21a40c285e524a6147209acb07132a1514581411da4c2073c00a81350dce205408e4135a1fe04d40e783cf06ea0fbc3e190df103e2c021e7c7c30f26073a09ad0ff002a073c09a860b102a188432588710bda1f942928487039613346694135a1fe073c0398037133e0f3c7648134879f34ac06f84c10942285c36f41cf839e475c86f81cf006e01cc64584bf0c9e1eb43e3873d105a156434a8319056d0d4e08581070d9e0baa162c3571add073e93081ce857b1a747ca8f350632408a15bcb0b14c218dc58441cf8c9e267c0e78afd0f6213e20e7c5590d2a20b441e8d04826b14942d08bf50f4500de03980370e6602ec4068856823b182c09a4037823a00dc528807307ea02fc71c8c1306a6018c162411d8882047480d8d830f7a047441a901a823b073c08e82498cb622b20e7c11d222a073c03983cf0492436440d424984920f3c01b80731c7212ac0e782bd101a48042ca82b70e3212bc71b42bd84920af44094249879e12ac0e7879b0f3a1a1c1248a8c879f01cc25581cf023a196c235873308820f3a0f5c3ef0e5207ac26a914e89572124255880d00e512ae424811d10a612ac424c85d109200dc9008a50909301cc42e9063039e213442486e6909b0d5c7ca8f2d04061dba1a9c0370c9e0d4c025884c90bb01cc8b587e88a13405c2848f3490af1f1c08e42bd823a0af4429c73301761f1a15ec11d113e1f1a0e7c2bd00e6073c6078e3910a6173c0f7882921462e3445f485380e6) (ReplayFast.packedGroup 6 0xdc4585836d03b2045c132909f0d0e0cbc60c802b027a1c443318f7280573ff4292802a8717099408681d9022e08bc89b8379226e00dc22680cd09820e2c940893309bd0e2e2c18ec904ed0766086860f115a22bc55a865903b2416422041d9821a22b409e8c1f17e21d82086d0ef071633a425d826503b20eb408b84a3027a1c4c1e7836d065e0c9c19282530e722384000848f021a18ec1b243cf80d622bc877838b19d212ec13281d90a1e1054008801303de0a64139873887170764877822f019a0374072813d04ca1c4c1c5909f06da0dc419783cf0b3a0c943318d41000200ec2fe8ffd0b1e0b4a1c5c50f001212c20ecc1d904ca307c4568687022e069c1bc813d0d9e0a9419286c50593151c02e41d984ca08743438117098202fc09e80e5115e0d3c88886830a7a24ec192803f149a19c41bc82110591068634381a71b5e465a08bc38b07fa045c03584bf03e209948a08ce9034215fc193803703b1045e09e835f115e12fc0f880dd04ca4504499811709520c9c1a7457f8d6609921fec38b00d622bc09e84bf03e208bc06680bf0d0e179c8a0857f04ca17f4318834f06f200dc764885507fa218400082d28fd343241328ce904a60cbc20a408b8652022a0a0c70f0282022e04581c68f5b2bc457e899516122bfc0ef86a089bf437c169c7ad09be362c4f982d3205d1d3e1fd86ba87cf1c9c1f391968d6f259435b8a2e88231044021874e8e6b437c39a43f99dee0fe2118c2311d0507663f48a0915e22bfc57e81d91611001e0038448902b2e545ae881516f51cd65ae8699172518de39a8a848a0b1414134454180022e5c5ca8b010c6e150240dc9fb15062a3453a8f4f03b22a0240ac8a1170d0b465ae8b93172e2e541688b8690270b5c01b89a307651fee7e490851d5e0b4c84143a38e720e8a3fcc67510bd0e7630584c1222a3504250429d8bee1eac38b408b81160e7414e84348f4f3a5c7f28041204a3a5c3d3902a8fd30ef48b182d68c830f041e68a1c8c2f2a0452989fb151a190454543658c2e289c1b28b7e8a5714ac33147bd8f7a03b23f2c5ff17c11f3e1f78ce9034e13423e3ca2f16c208345d147bd9e9a03a2320c6770c81168e5418a8d13f6168c540411f90961dc408f41d983b21a8220dcadd083621a2301cd211f32180c81c47b19c4a3e8a3d6cfa313e640e239dd04b0e7640f23b6c46311b11d8636d81ae8e971d2c4cc47378a9635c2017c4a9005d0c2e185866195ea1a6458f45db8e4613d22c7d0ab095114d636a876c89eb1cdc2ed44df8a6a3a620c5c0ad0072062a017c02f1f323ce44fa900a805f27cc0178fa488eb493c3de43e18a1a13d48284395915e31f2017c9f3005e3c7a129c4cf0b1d091e2d985b70b722f72122c395048a091a126c24d04a611d2126d04b1f3e093480d41c5842a08b207fc12d249603fa030d04f09f64152002c761000a01820b1c3e11151046e0e2811a803300640b1413b8276137a153c661054d18a6100862880db07fc03641218146048205cc5b901711da63078768815707f405541458402051208dc1b702351ba63748f988f4703f45e882f28f3b03f485d82f285e30bc432e8bf88ae700042b946e9a04a0a5c775453b824e049400d444185da110417540ff81fe14ea210c5ff0a0e108236dc65d12de46ea2c1c69f036220722bec2d9039913ce27990268ae73e9481682971de90c2632e91bb11e2160c4b7410b85da0bac0859156851f0a3c1848da886bf16646ba4317941a2c845878af5163a1d1c106431392fe2202153c2a711e10c2e1ad8573163d0b1610d8bfc846f0b1411b4309852e0a2c76f428f9d9e3e341478fc8860f20dc15740fd81fa0c1c18486e91e490c2618583091e5d03f607e83131f820c5c791423d86be08f4185830f1f910c361868e5e86bf08f41af8fba861b1b6436d909a85d315f41744307861a0c1c1878f608833106450d44e58a2e13922bec57d1e8a0c24816457d86160c4479b42e9a02a408c18b8f3482df08fc174415d8afa05ba047c15d011d1e6e3ca82ea8b0319641f890d10b021e561f9832b099d1e3e9018e908cff1e5424d867f089117e62fc90468a8b28bc516854512c9199e85f87010ccd084e3fd9048808b3cf48268f9f06323cf48268e9d1f3e3f9c30381490089008601082128edb3e8c18190108eb740ac36a902c8eab097c00a428384e617b4141473f8e1e2e8239ec18d030608622c2c00d1be111362c2844d1faa17fc7e946a98d521e8a2b0c5610a391cde1f882e88e6b2e5431b8b968e33115c0ce470d875a324237ec5070a651be612c80148d9f02fc8888c3c890f096c35f44458a3a1b3c2744051a2220142063cab1018e032c222423b9ac20ea437c82ec80a3014431885e11801018e243806324bd08c611d82311ce51bee29b87668d9f4274292461ba04e0c5682683151f3d0aa66d184d30552186a35ec54d161d1ae61f7836d07f11ade2a78a328d6733a420a461d8c3a429425984af1279139621784e48d5b44448cb8dad055d13de81a903b09ee40da34fd1110e6e1c0234ec8bf0fd212bc5c64695864e368a2c3d0fb18e603fc080803e87672bac57883b31411014688886310b0e0144155468784360992342c68522fa4122342d0f51dd611f4777414d91ba053233cc20700b516be1328371082914e62d783be878b)) (q (ReplayFast.packedGroup 6 0x71c28e84450a5a1c04260401b8dce17a42f2845121ce07a40d1815701be1c8410c803504de1524096801b0982118c22240818c160fcc9268d2d13220de4067403f829a39e40fd860b0bd204f407180a50146055c0ad808109ba336436f803f0e561c5a01fc0e300321a5c01f415b8c1607ec0718157027a452c052814d1cf2183c2f485e50a4a0194010820902c2367c0ad8cd909ce1b7c1be420981460294345803e829b07ec307860b0bd2178409e914b0b4e09c404881970312038c05280a3041200fc0ab866d0032361c0a6427183f6178c13880bf11e21102138c13d0b3e07ec2d3827121e6182c8a585e500ee09ec0f4845701d109ee39881cb249a1bea138c1fb03d217a40e1824d01d10976674824d90ca0052123c00104631b9c19f41d187420d3a0b2c5e50bc215ec139415784d201c2094d1070ad60592058c2310161049e126901b0d361cea092c01500e1040613f873881730054076408d824a07bc89b8015017203a46a681a7017602f43148101020a02341388bba820300540f780e90252213c1ec85ac811b18e404640b9a26e02342e1812503de0fbc0ca90f721f204ac0e98105017e182426d827106f5023609391af024e049408881ef07de26140468aad06de102c53583ad026639e4095812903a62f444fe8101020a136c05980bf0182075452b8a9b048e055c5578a4d026229cc5548a710dda02e20abc1d5075a0dbc5358a630b22313c3bc8a7302ae0a24554408d94c6225400a812503de0fbc368837b04ba023489d812d00161abc85e81d114e602fc13d8a57000209b47ff425d8da207bc1f7812903a62f4408280bf04e23f5a11ec01501e1049e09283ef03de44dc0cc81d3018235a41d681270b2e16842d14127824a44dc0cc81ef07de074c05f86168237037408d803e824b00d401c8e7907de33a40f78d4d105203b4095813d1d6a1302046c125024e07bc1f7884f01d2046c051808c8107005403486d30c8a430c11e84490106037c369928f073a285c267423d802a1b4c12f8c98819f3174676828d1a9d020e00a825f08921b4c24780830c8a190c34e85ef00da1b043714083847a123c00a86d30892097c34e80152452020c12e83ad083a033c3d6408384ba020c34e800109e509762fb801504221daa11ec0db091e005436986452452190c224825d04be08bc051869d027a1c0c368823d09ba066c1eb80cf236230647fe904d1f3e3cf4325861e847b08f4457806d05363064279448f802a097c369848d0b2a11be50b86e288931b4c00a8645156a45ac25f80e30ba6110687781ae882b01cc03843fd8c161ea21c5c03508dd0d960e6832b09a50b4e4a08099146507de1df8fa50a6a07da164cb83126e12b45bc42bb809a47ba13ac28d1d0d094e1978226846f02b40fdc931099506867638e53049e3bca08bc05302bd00f605e883080330064076811701d6006413a8371092607a40cb8181223a04f4035829d082a19141324019822e03ac0fd85f7007a00640f490c906e201ac2bf40e5996a183c14e401981d6045c3ab841d03f600642fb803d06e222bc85d813d00d60dc4674826522c608b435581a0807b037407285870302074427c82648033045c07581fb06e2094c00c806b03d208da00cc11701d6094c035922907b60dc445790bb003211340958ec921de13ac3ab822f019a099415d90c903e2112400082d311161b5c2fa84830b790066456803d0c1e197400c812884eb17540764253832a161a02fc05f22b609d2075c6d301d5084e29d876681d7084c07580ec844307c46df40eb842601ac07581ef06da0e2a075c13d04260de4075822103d21a1c6748d4d04ca068c414832f0e22094a110c117083a0de4343829901d6084c0d740eb86f203ac109813d0e2643bc1d684a319d21a1c1328221065e0b24129800111c2123c060863b108a329c1b240eb842607c409e80eb00d61fa438885ca87f307bc42a42c9839a0cbc35d4237a19215fa109c5f7022e084c24980810146065c8898a2102c614ec6454213842617dc08b803901ba03942c3811b038e028c09c866d06f245047b442138baa045e010811703f7191436e8526822f1b4c010410d806e204c60c87f5062d00ee0f880c1097e03c2015c6a91741008601580ed0056008409e91a5014a07a411782651dee288467c80f1227607f4414884f01ea00ec40085a7021a01ac2d7410d800209942c78236807746940b6819b07ae1a5400084a90b8241341098f3d03f63e7a010c02b027a00841b8803b240e084408b806b0219045e13292290e9e3bdc132821f115e0bb401b9163076647ac08b4021807604f401582651dee44dc855837922c600dc1d98020807704f41fc922907b61bd41b88265042a00ec33484331a560bb48cb8d6480770fe409e922907b61bd40158ef7225a020c1328b47039a1b141b88215021a0ff401d82c887fb367c057808322590fe609e802b1dee0994389821507f20f6c1bc90ab225a086c15043f99dee07bc88f86b880430c7401b822f0d0e30648048e971e6e40b40108f96879f2d841e38a2e86772d740ecc3c71455045e06684470d3a1fea086c1f122620fe2015c02b20b200ac132810d115e01ac19d410d821a44dc132802b03b2045c2518341027a22bc08582a50afa33642b885db00021cd21c5c1a70afd00ae08680370716) (ReplayFast.packedGroup 6 0x1e2c01683190d26177c0ad409781ae025a090c1e90241068e2fb81a2822f1cc408b418b81ae062a169c1b905a505963968164850f0dc400a41fd845617b40fe85e1060e0892064c6250191036606c828685eb195c2c0429183d20c6a090c1fd024107fe0ff82908553383415442ef8be61e6a16cc72705b10b4e0e4842482ff4504415417b8e92170c0ef83c306b2044c0bf82b11d1602443e487cd09461dd43bd80ed02f6015c8fa42cf810e09fa159c3790d0e0dfa00bc01705be45aa0eec01906e9005e169808305be197409e82ef05ea005412c831305fe0a8413f88f101de005c0f482b306f234ac36f81dd02ca107434e89b50b610ace32e82df05a604f417782f505fe23c4150801504b20c4c033806b24c20dc4184869d0cfe0b3c1594309802a0bfc478837104b23eb424582cf09090bfe00a825900ce020c05f89c707c634ac2f842f58cba44dc1ea827d12764492177cd3905a6020c37382df05ea4984041865d04fa24ec8a986ab1bce2b244c882ee85eb0b4c04186e70b4a1dbc5f783c1000240541c8888885a70b7c16942ef857e1932169c65d251e04f46968ef701da28840fb8157054224ec0b18cf9223e1bd41bf82d31a560f7a16fc01b15690b5e3cf84c085a71e7c46e881a859f235c44742c783de0fbc00a88dd034e33a43b142c58c3a0a3e265828e857322bc88a885b03b90ace09e87030946000404180150f661ba40d7822f11020a142108572856341843e88ba8854f0a9c3a0874316c10a9e5d5874916c90a6e26685cc852b04f44578b6907fe02b2144c22f00290a0617a80ea84f700047a242718c163d44323856519a5011e4908dc3008e01240c9425d86320f2a129c0010e6d0516873814517f9092e20484ca839716341a241bd8fee128206bc8390002364c06b81bd0df9035e04881bd076a364c04881bd069635ac06b8197037a14cc01883f107de072c6b88dab0f1220ec2bb87030565035e04881bd069614cc0e583b5006200046c98d6b1b1a14341818dab07961e2423b883b1afa15dc06b87091ae1072e1178015091106f60de873123221b7a0dec42d039606f439885190a3614dc2e58f6884831c2c053420981061c8433c802a840f02fc11e419d8d220a040ce420389320a9c24d41fb80320dfa0fbc01904d107460a487a0835317dc11f82ef035216fc8de41a985be07420d1c5bf22ad05d6392821504a5059619584f482b71a4c2af415981921764403414d8cb20a520a0cd2d000235240a08ce3058e152c14688431ae105065f882c6825b0c741b541018c0e008c187824b040903ae000901281ab155c2eb8240819f014c89740cb88320bfc7328f5c811726ec04587770efd022e585836715e902063488080805f3ff401740818d4e067a032cb2102b22bb2030c4f707c20182015c2630029006e096801b005624b200dc01b00560194040801504b247ea00dc02b003602b40a082990882050414c860b0056019409680eb0ebe183c00d80ad0bca178c067883501961494040813d0b0a172c0db81af0e260404176837101162e82065c60b0bc21d5c06a91ef06e2032a0a0c02b025a1d7c8728080825b00ac5a784ca81ab1d5c8f78758810300ac00d80ad010204f2065c60b0ebe02041f282d70eb60b4c77440818c16183c381826b1de6394c7758ef503421eea032c02b0c16020406790d900ca1d7c0ab8263071608c2032c02b098a033c86c860b0dce006c01580ad0c1e179409e80cb1322019487785c70b3216843ce877d0256354418b4065a1b2182c30780650dce264409581a9037e05a45cb40cb819e04f4065868307ea0204015801b0c1e182c2f0821b058a47f413390e50b0a49b435587290e021a7c4cf8599059e15aa067c02b09950206015841480cb055c2b08ca880b716f404f8544807f185c25f881a80570194877813d007e016c07380df002a102c12c802b019e182c07585e5028202043f383788057006c02d80e701be182c01f8065027a43bc20580eb002a01a40e982590c1e179406780810f3e271c2608d2b005502060408308819f038c220405b807e0194877860b226e016a045cbcd0a564382040c08b0db5016e07580ce807f006c305815701ce037c00a8263040e016c01f406580ca34e4040806507de182c1fd8d2b039a1b1491480150e3a46bc0f7801b0c1e035446e805d0f9e161c29240d5a35e023429280d481030194305860f00360fbc0f791af01020db400a80010fae0db48d7876f025a23742a082031ed205948ef81f6825b02342928a8481030dec00c80df057101963058065010203ae1f9924d06f1020604080650c16033e00c88348103019400d860f0c1617a42f284a301c6039c06f80150102150c12c852500021f5c06783790e7e10d4194886b0e41033e695837105620d3c41384a902ea2bd4590870d1575019600d860b02ae038c07380df010200fe2a18246803704f401f814d1cf207ec0f4860f0c1617a48a5801b034a01940cf8713049a0da4010879906fd006e01f81fb0bd209748a5803f029a39e40fd81e90c1e182c2f485e503460f5c63e80810036033c3c9837f01d601a412c80df0e42130409c870f08ae1db422240cf86f20dd436f86c50032019c06f84bc803707ec73c814d007e07a40d1808107ae179463e914b0c1e182c00d91bb0d56454c05f800b11b2)))) (q (q (ReplayFast.packedGroup 6 0x2fc1fb806910ca038c028813f018e207416283dc80a307a405f8113083e005c87782af00a212ec39680fe833b1b9c1a4416f824207a405f815d02de271c155867d033905be0f480bf02ba04840ec821b02de0e2c1b4801904f10da60f4886501c60da21c5c1e9017e086c0b7815d19f21be413cc4191601048613c838b0186048409e438b87ae04f218ec017232d09e60f480bf07ee271c155872d04f20c74041806700d20c0409f8daf0dc22e8218ec01904c1076618e83f7076e07641d680c302420f041e48b22824307a405f81210ce2329c11f876a863b02fc102406f80de28e2181c0bf138e0c74155430180ce01a424041cf869a2cd201ecad116ba07bc05f815d007a073c0f780bf24520054074840b07ce10342058e711b3e0a0e02982ce839f07bc05f9229002a03a420583e7081a0024167820482bb073c01a803901d100f65ae815d027a02fc69c83012276000489b83d51a7202fc0f780e9007a00644bc8211050615b4580415d800234e405f815d1e8618dc00c83018df2081600b82aa82bb020c00c864e81a303440ae827b060203aa0aec3031125008e74a8f952046008c3038531040a40743c4910710761f8a08ac5a516162c045048b0515d62bc44ca8743022a0572043c0871f550df674e904d1e7a3e7c823860709fd07765ac85ee828305040ee41a9828206a20e7c141039d04be0a0812e83ef05040fb41fb828207ea14dc1410535011e0a0804684e30504138437b82821cf2043c141010d046e0a0811a86a705041a940cf8282033a00cc14100310db60a083fc86cb05041b240078282001a1b5c1410a0905be0a0816e86d3050438c4367828213921aac1410b9d09460a08250832705040c942d982820b62169c14105a50d3e0a0852e8697050421a42fd82820bf211fc141047d0a460a08290868b050433d432582820c9219fc1410e410ca60a08568864705042ce42fb8282112a16dc14108d10b3e0a0845a8563050426840538282014a12ac14104a9058e0a0816284df05042a142358282134a10cc141099d07d60a0839a83e7050426641e5828212f20f0c141096d076e0a0845683ab050421f41d3828210ba0e6c1411051071e0a082fa836b05041374109828204220bdc141046905e60a0821882ab05040fa41518282076a09fc1410f5d04ce0a081d2823305040e641138282071a032cabb00ca246a059c3cd02320ac204cc10b1345015e4dc809903de102c1ea83ad227604fc02b80b303aa289a059c34106da0dcc0f780b32276044c2a688551471044e1a0836d06e607bc059811307f21af2089c34106da0dcc0f780b308160f542a681e510aa2d42059c14102660fac20583d5075a44ec0008b0b14822d5c0ea811302aa0b6c16783230e3e1c6c75a838d02561f0479981b5016605ba02bc13307d607bc1b9834103c205ec5858a4116ae2f5c089815505b616cc16783230e360e343df87c10eea1dec0da815102f202cc02b885083c307840ea8a3e82f70d040bd81d50a9e2c545aa81e582260b6c1678354827f0dcc1b68b3f027e153c59e413f83de153442a8b3481330dcc1b6813f124a2cfc4d3854f167a07cc8a580ad1426026442a81e4827f44ec09f88e713a200044b380ad0132079475a89cf096a132c77741e5800204ac0378ec0827f0dcc5c2832906e6079448c800103e6452c42a8a0b015a04ac09f8cdc8653153419481f3229602b442a8001147206fc095888686530db42a78001227602b451f8515079a044c7608ee907aa2d548f682db1dc90c763418cb109b2020c13142cf85b60ee40aa874482f7153c51f406f82da04fc4e4806f132d04fe0898115161d026e0a086c51d921b8c0418018807700ec74e8b95013603b449c84b316f5026e01d831d027900ee09e814116f600ec2608b93027e394c04d8ce91a9a1ef44dd8e2f03de28ac5ae858b02f62c0204dcb7b013a24e201dd14b14560b3c74f859901360ca401d80ac86532e445bd8b87224e0ca204dcb9116f6394c04d8939007630f45c384910653113c74d42cf94562dec1948e53013611ec49c82cf1d350ca68da8e9908ee3a6c16780ac827f0c74265814117262dec18e88bb01ba01741948b910aea3a7c2d58193027e0a42194c31d09822dec3798141172626ec0f0805d172a0c748da8e990946005c8888ad10cee2a9464584770d8a3a6c32f81cc863b3a748da8b7b1d3211f42388e9f1d3643bc93d835f172612bc5ca431b845e005446e4203a40222041014313810603b2167c65b007611ac6998c3c858b452c26042b180023cda02fc05f0f2d094e3208af1078e28220bec141059d054e42d8dee81e7415c7a1901101e640e202fd28d0a7e017a04fc319000900860a9817d0bee22bc03585fb1a821eac26781f504a6008404f417d8c16183c0be82539d92094c2d085bc84a70fec38b417d8dbe027e1b98725216633642d38571013d00860be86df07f6493436190b301ca49845f8860f156a0084162417d8c8a1b74321829d1a8209540a9c0011ae1027e1b88341013e191436e8643053a350412a8ab504a5027e3db86df07f63b246958cd90a8a029c2ed859b05621f3404f877b02fa054c1d389b28487090c3d3405f8086017a184c06b0c910c1e34e914b14510016016861f24b600143c542ff8292000a0adc5a70b3e24a206bc7891076) (q (ReplayFast.packedGroup 6 0x445449980cd1ff640f48198e9d03f2009481f807d082208bc3e1405f812602f4045805f00d6111a02fc09301b602145f88001209640f48198e9d00be093c7cf405f804a180402180cd00bd024e0f4823d01e2019c05180a50bee04fc43280972296024c40085a700b9024e0f4823d01e2028c04285f70ed608fc0848067014a04fc04b914b0336498408e8523136a1d2a045c1e9018208f407885f7012502160f4914b010a022c060823d01e222e4049c095030e066c03380c1014602940f4876b027e042433f81310125025603380c1014602940f485f7012e219409f88010cfe167c049d117064217ac936408ba2961a72042c0ef01821a7203dc3d7115e01ec8a5861c80f722347cf8c7d1081018e1518919162e0b545794039a3de09a2013c601084d007601c8900800b14642b34003804e001400e808b0222006c00180630c0a141c0498c8308ee01ec2148c4a80f716d42d987d30fb21f7c40c842300f6164a031c1b318d1000e045801d000a009c088801b000604dc0638d4104aa03fc0428c69196e025427584f11be6074c31f82d30d96018c0368dfd016e354a04ac5b90b6e16cc04a8d5308461fc43f6880f0f4a15448bf84390da237f4308925e812b005c32e826b0cde169c093408581fe044400d8605010a141c04a85b90b6e1fb43ef87a50fa60ddc21d4111870e02141d840ff9bc6021463740c7800a04bc00d8d41011600740028003004e03fc1b382550c5a021463f86810aa6031c40187030fde2fd4211806d18a503fe65b80851889031e0458507003a1a4c2a987530ffe1f644238b490fca30340638c88810b18142838092804f04dc07f4003800a04dc00e808b0006044401380851bd2144c2db85b302410216045801d026e001408880030bfe02140d941118002315a001c5b70b66142c0018c751912182c9478ab51a8219642b78c5302aa1b442118c5f0fe2052c407855480f7314c38192368007142c03d8de91c42182c09e928f1a821c0c32c856f027605543688e1d1b7a43bc18880031ba101ee03d8605012501ee03d8dfd0c1616e42da813d251e350438186530cb215bc22f86d102aa1fc46dc883b06221292042c51301250016045801d000a04dc04281110c1e16dc470925302c2346c947856f0cb2055444884d719de0c444cd41618632058430f822f00021f0c6c841618f1220ec3c287df234e13ac30788ad027a2ad438184a50da215bc71084231ac502160429167188902163078417192a2ad41468c9e800b459c002800119490016045801d026e469c275860f24a616d42d9800502c205cc0428d0702e234520b9c5b50b6630bc61a817188f612e2042c31909d602143c5877102e238740b982fe82e316d43c2878910761f7c2dc807b08be17743c1416198ea312c60680850f0a1f7c04ac423156a314a002c08b003a04dc8d384eb219a183c92985ff227e00146258c7f02c23032002c60f011616d404a800508c205c440484591a0d00162ff8d0f049e0c640a4800482e316d4230880910061dcc3c687ef158202142118cf5158a337a0b0c0d7010904de00e8137070e0e2414983ba827716d42d984550906143440b41378cb6006c3354095812a30c2049c47901261fac646412189562fb2001c5b70b6605c40a585551022000a00ec0010776007488a8d33024216cc07184bf03ee30846c88ce5049e2a2a00ecbf1003a04be0008d76803b007407fc0011afd0076090801d01c6022c07f80011842352c21187df0fa62d22093c5b50b66452c46c8bea803b2fc41c283b10116049c28684fb0a260ebc1c1875d0039049e07f838f08461fc440c813d0e06049c1d790ef026e0a2c1c441278b6a16cc23b85928243000411b83ba81ff03fc00083ba81ff005c11b40c78c4a157492f825f08dd02de8bf88050845022e0008d94807b01445428b95007a022c07f80b7018d03fe0f381df13bd031e4dd803d0002022c1fb8ad11726031c1688b870d1e01743198ec8818f2e4c00083ed0f9a208c34180c717322dec24a88a50ae2162c5c888eb00ba28ac0b0813b108a04c436281f4818f16245bd408b807a0144568808b016f0d8c4dd408b81162e5405b81df137502de3a3800107da1f2c41f8b870cea2dec253868c811712fc0f8820680df01bc79d405195a200f41fb80b7018e04840288313000203fc1a0808b033903fe05f820501da1be480d81270d39014605b803d15a2014400080c7024203fc10d8019024e05bc860901a824f005c88840ff80320c0a028c0b7007a2b4409080c700a202fc117806700d2038409780ff0f3e271c00083e312f22dd434e886d07021dac7f3904d201a40f479e80f5060a0b843c8843681ff038407f80bf00a201a409781210df2049c3b5823f02de0344580412781062e6c6f78c8a8243031c8b540ff817e086c4e38b750e5a0c02063c05103b20fdc25180c7097e03fc0908127066a00040e781df069a1a845a041cf92d21fe44ea416f839e26a41a18998824f0d04045412193920d6458740ff818e076425f800107ee2052063c0c700321be416b40c79916123418e408b8436130c0454051817e08140b7812103d205b41fb821f00a233e489e91eb23ae020c37c8195195a0f741838001061a049a028c21d02de048405f83f700a2329c14880c7103a18f46ff4051843a086c0b7812103d2) (ReplayFast.packedGroup 6 0x93c04f40558002399c729801704e9014e00a8ea0809304ac0f4815c807b1cb401dc219251d00e628e81d3088900be39286c5000d008e1f481cb12aa15e44ac4021823a01ba001c0030ca1007600e8023032e066401d80390ec200f42f9802f0be6008c081801d030a063c01d802100fa470c172817d1d720daa01ec5a718fa470c0058298807300e400e8023030a063c0cb81990b4e00ec010807d007a012433890e706d6076c0e481e1035d012687090ba807b00e400e80230b4e00ec2f986ef0d921a9401e91c3001609fa01ed0e123d900e600e8023032e06642cf803b00ee056c2f98671005f09f40d74023803a169c2cf857100760084011913b22961d7c38a88af05d20a8c017803902b6139c36d8b69051d00e68d38a6c805f2c845688b0f12362c7c04e80b4803b00740108023007644ec3af82bd007246ec8a5802f17e20a8c26585ee805f00740108023007644ec3af82bd00723ff40178869186e332458e83b700c900be00e8023007644ec3af898900fa08bc0b6802e8073470c1eb82a10349007601d802100fa00f400e8183032a0634389803904c60b6c3728049064a018c00d8d408093014c2fb914b0d9a0cdc08980c5042500e600e8713007a008c2fb914b0c16071c17d8d41064a0db436286c10cb6132c06c401d9a0200ec01e802100fa008c024801d0072182c312829c8073007402a80110071007624f8499003a42ba02ac5f704c609a4940827700aa1ff48704049804616ea01ec0230076452c01e91c307ae0a8426490a7090900f601d91bb004644ec3af914b098e429c27981950bdd00ee01d802100fa00f4396867d1a0201d402491e115be086c04083950671012601e802100021a0c011913b229612344c88d37214e406a01ec049007901d637a82dc809300ec010807d23c6086c66c83d700e900f601080232276452c01e83d70092264488d84c9214e0d42024c03d07ae008419280750d8a09dc40e915f0dce0f5c03a803b00fa08bc011914b0e0605b40ff860b055e070c0dd807b033e1da4024407ba296008c30e84cb032a105c045403d80d600ec66c802100fa008c89d914b007a0a7432286e0807b264492f803d046e13240d2879f043a00e201ec0012036405485682a2807700f403d849d0e2a169c2cf802322961c0c0b690a70002121452d8b69007622bc273407b8b3e0b0c8888466807b008c8a84021812a0f5c01e80212276452c389807b0e5a0d9400084a906f21b34229407b8046452c2658095011e018e1928673004644ec0008715075a452c470807b0d0a018a04ac08f00420694011914b22a21874242408f811e008c010914b0e0605b42cf85a716d222bc27382370c3a000401d408f8046008403e822f2296025466c9175043249ec00080d5115a3ff411b82a315f6023a04ac03d004644ec010914b0e0605b43898191012a0464051804980020122051c6eb01a6075204ac8e100460004010914b0e0605b4024408fa09a3cf4819825d1f3d012611b82950c3a40348268f3d09c640ca01ec001009200841a080232276452c36f84330d8a023c2b8859f0b4e1c54270803d01aa0a8c0d782df0909023e02486df1a5601f41b88021045e05b466c83d7046a023c226802e811f008c02486df00fa10cc8a580211a560dc466c83d7046a12a415187c50d8a44ec1a0824911b2023c274851f0615023e3078510809301f42fb86450c861b746a08150804301f4011913b011e00840c681830e2606d40898049012a1b4c0a74095822601241b8809304ca014c0a140938c8a35040aa4021811e01f404a80a306e2024c10c8021251e0992010c07d0146008c8a591ef04be30740108ec90996187400083150269028e011916700fa025436982650576023c89d91ef0b0a01241aa8d0119b20de40bb822320b62f3420d851c809301248f7409580fa025412d8259004644ec85583791cea0cb436d818b035d025603e825b011e0dc436f809399b21b142d3818f030a30740f2408fa2ce0724011818b2296132c30e808f0112125c10185ee811f452c011861d099607240c5807d045e022c0cc848481172364011914b006642bc000807b20663e7c824835b079501f6092913b06ea0dfc36384750dbd017e397862f045616a4156403da36a035453682a30cc100ee7cf8f3d0bf24132012c40f0075008e01e84eb00fa009402f913b22961c0c00b806b115e2fc426091110a4a037405180a501c607a40ca8181023617dc055813902821e741b581e3183229a4011403d80fa009402f80dd012207a489d815d088646d4457834b000212a47fe803d16422bd40d58aec810b17a41008001086212a47fe889a80fb452c89d802500be066c0cb85a7014a17dc05180dd032619b409c81e9031217dc06e80e3002e1c443c7806b115e042c0a0803701f2054c8cb80ab06d630640f18a691016297202fc1e922961ef402f807d033217dc2d38025002a037c1b4407d80fa329c012914b1e9901f62fb805f03d2005403386ff0306009406f81b502f6452c260801700d622bc0478465003617ea02fc05f097633a42fb824c80bf07a48a587bd002a01a40338715080100960128c0f21e607a401280ef017602e40768069181e05e43148671017e38e404281e10bdd009600b8093014a021404585f7109e03d406d80bd017e44ec02f90c516a6))) (q (q (ReplayFast.packedGroup 6 0x20ec32a90270ae214740818b190016077201dc607061e1b645708100800b00ec82481051f3e182c028904d0a061d540028487206602c44f9888d0c361a8c85d816500b20dc417d405180a2146407d40518c16014401d90492066140480d8f9f25164132028c22f0d7e08ca01dc5170c1632d402b80510076413480d86d913b22e5c26a85ee80a332d4305805080af020c3ae80ec80a327648198f9f0eaa121c05889f31ad2186a013d03313b2009c36a8956807b3e7c74e8147201a0bdc07b822f007a496c285904c807b3e7c303904c807701d4056403789d63ff489c8060805f00bc01b8a97053d00de0108715003a00dc3058065015a2b248728299035d00de54b802f0cd620cc2d240218e221c5401b802f03ae12340104037805e1c540eb85a4805f00bc38a86e7003a00dc13580ad02d23be44a08bad170a28cc25983c71dfe092c5b24037803a00bc373871503ae00dc2d0859b054e19345f786b70f8e00041e3820d1ace2e9201bc71503ae005c00e802f0dce01ac45791a705ce2e841af8e6122d6000400d8d41028a00dc5f382f1074a44e40658114806f20542d0914b08120cea019c12b0f0e008a017c711038e182c38a85710c8e00dc2518033099600f40eb81f300021b1488a805d014e2e2c2d38699005e016c1e792071df100de01b8711038e182c32388910066017201bc711038e182c32386330ae216842cd85a7006e145c24688910192056424c869d20f241d42948b9d145a2e7c3448b88806f169c2cd80370e22071c30586470e2a12344488521065205642748add0422032c15f8afc806f1c440e3860b0c8e1c548d380e50b4203f41ae40338dce16848d387150812452c1af8891006602b445784e117ce06fc1658ee680671c4438a85f7115e054c2d091a703e61b141af840504a2075c3e18be722d6014459a89bb172a2d7425185628043101414f401f802a019c0418069115e005c930813d003a007c019802108ba098c69c803b034600dc45182210f460ecc5a58316806f0054033801700d204f4457801d003e0084041845d04c634e401b803b802e0f6c38a85bf222608248e28738804304f400f8021007644da010c01500d204f400e801f0066008401dc71522e500ce0f8906502650086457813d00d6007c01083790076005c37c882124c23b6c019403b802a019c00b8069034607c40d4832b05de037c06d8d3f053500de07181ae8043005c37c8821003e07c409e801d24c222bc00a8373050e2154010812b07b60bac019c01d06be043200fc13d0066037c07380e3003e498400e826f002e151c0d74033802e00ec0d78037002a498401d8033181e005c00f813d003a01a439c8bd10a8d00ce09e913700ae1ccc4068715011200ca01dc037027a007400a8069015e0384191803b050e026c20f403b827a007400a806901c20c8c2498037003e49845fb83790a8e44da01bc13d003a005c00a806900f600dc03e8081015e01fc01d4081802e280a01bc0150106098c01b8d390b4901ee00a808304c634e401b85a500f501f60718a0280f7005400f8083002e4984275813d1d66117400e822f00f6280c20e809680771a741a8403780d6005c00a8067010600da00fc06b002e00540338083003e098c64580378dca0d84116401f9916005c4579261027a007c00e828700420bac1ed86f9104204ac01b881318323fdc3fa8ad104da2bb2010c13d003a04ac9308017115e0054033806901321bd40b38715015e02142df876b0746043c094810708da0cfc00082850041007e00a81ef244e322a009c0131a5244bc117803b0002008c07a82bd1f2a408c303801f24b501ee15e81ea807713ac0068b6f00021422007c3250279002601d80090c1a430c00788af10b610ac006813d00f62b643718c39003a071c438806d0cb60bb45c58eb5216621540db873880131834861800f115e216c004862524ae191c3628151027900ee36986dd007501ee3069253125d01de187828080eb007409e406f8bee01ac307814d023202b48d785cb036e01bc0d787390f2a0bf2037c0ad0c1e10c400681af02ca1ce2032c60b04d1017e13b82608047000479a4011845e004400a802311ba017c36e805986a61884192402380460044117801500be100c037806500ee016439382a5059e0a0c2e080091b3e069c69b85ee80b308bc008805f080601bc03a83fb00b20a0c1cb82ac80eb033c03a815480ef004402f840321de172a032c06f217e019440e406f80de00740b54075838607043938087055d017e1178124804708bc00a8071045e0044000840300be0f4c03b80750386008c2544075845e0044201807480ef08e41c9828280bf00442018001055212a411780110806000402f818300eb0a0c06783fa80bf0aa42548757225e057c36f40238eae10741678fab03f9004611780230636004402cc6df1a560fec02f4023880e08bc23a4011845e004423a84068023102c0db822f0636008c11382250bd60044009827f0475008e117831b081607bc0db91812282005400080c300b208ac009823b168e13d40d89163004614e202cc22f0636102c0f781bb2302450400a80010d8618ac10a910b055e0b6437a802302fe0efa011c22f002a083c01180591d2e399c14b87f280cb199c1ea8065222201be11382b1056a1cba032c6650d4e0e6414140638bfe) (ReplayFast.packedGroup 6 0x3a00cc01f23dd005e00484ca801f1a74007401582de26ec597834715e9003e00480048017001c0ab4009800e005c005800924520bec0eb4009800e04f401080170016182c00a80090a4a147436988af00d617dc88a809b00a225b4007829c802f001c0174015800e006456c8015000e005c69c8029080a22441204017800e123200ac0290982005c00380c1222201240118075000e34e401484a30f6e005401984fd05820e7a00cc0291915002e00f800700e1002601a80310016002400f801908e500d6018800b003e07ea018c009005f007c0ab402d84e2172a014c007004b009400f8070804b001c0f8813d005e172a00dc00704d1005609583d10045003e8ce91a107b5001e003800f002a24b400d803c802b005409e401b801e132c003c13d00363e1c003813d004a0d7c8a5800f0c1e0054095802904a62d2a014c2cb01aa0c5a00dc01b000d0096003813d0e2a006c2e44007800e003e007801f0031001e335813d22962ad400380ad228200942628029077a44443af826b1dd10096335865b027a001c8a580ad0bee01ac0a68d412166469c0008003050a48e41644007827a1c542e4813d0e2a45cc09e80150cd6196c38a914b156a22bc05684c507b644448ce875f000e469c01b8ada800f19ac32d813d0e2a00548a583db233a2ad41988d41115e17dc007800701263b240378038800f0f6c10c865b001e0bec1bc87950d9a0cbc171873909d2070c0de804d000d0056412800b0c3a132c002400f8f8604f400a800f1d6a20d2007c00f000201cc00a813d2296469c09590df0049005600784cb000a1874007c00f0002002c00a8017005a02e477b8003012201d43e180310e4e0ea41de85c5151a29d453781ab14a644c48888f808063002c00a8001005a02e45f887c30c0601d400780cd006223747a789fb1d2e3e5c1218fe500822864275812b016500c618e8015005a02e45108ef700d6058c114402d801e005c02981ae801f005c018803500a6015c18e802d02ea003a01ac13d21de00c400a91130e260c9401f8ef70002005401a87c31442000c46e81cd1f0100fe0008015002e06ec3e182af000605d446e8f6e806300c432b8015002e03b4456802c806301d400a803f1dee43bc01f911300160f6c31087270002005c1d58375064e0c6c7b78002805b1f0c00086b1035e43bc00a802d151a06841df8483170500b60298017002a1b3c02980170682002c02b81af21de1f0c018801500aa128c000817517b600b431a824f03420efc7cd8f85008601e400786b117fe120c3e987dd0e9a1d9421e80a11b8a2d6a007c8e1001d00b600b802c80af014c3e1800b002e0d04410831b151a00b60d783ad14ea128c0168a5280a701d401fc47500d6481c00a800b007e08a40af86df056500fe00b8821063600fa028c6f10dde1bdc8a3404d809a0992023c0a900bd00ee01d87c304be04f4023802f0b91011e01d87c30106097c02886d3027a182c0358345142e2ad488a8047098a12840dd84410b950146305848d1b35011e028803b010607b402385ca80a3020c056403b81061874000803b000501162c291ef06f61ca2013c62324bd0076068801d061e009a01ec61d000500d608b80348077020c2654035842e0d3a018c0010f6100b616081228053197417a402785f20c44790401d84f603ac17b80d08023222403b847f1f49002e00b801f00320074005836f0022298200ec13d226e1c4c1ea88af00d6006423a800103de00740d380e9058e03040468e8506ca12a200ec01d000217541088d570951002e00f8019027a44dc00e88af08ea000415b87b100a617545f882111aae03ca002c001000741340018f3d1f3e0c6430380052066002c013802d1d3a02c40a48028805b0a240134029805226ac806855b208d009e002903300063cf41998f9e801700148198f9f00063cf4285901b2516000c79e901b1f3e142c002903306322cac1448e9c800b00140058d4320961b5400a80031e7a3e7c18c8b0b0c0e142c11783710c3e1e2406b883b208e49444ed400b800a000c6a18230800b3e7c30380031e7a0c6474e8149000a406c12284130db225d43c4837d007a1ee40969106800b000c74e804500063cf47cf80052096096c00586d10ab1002e0018f3d02923e7c3038319005a142c0e890470ab6403407b811f24a100160a4850b00c5000e8b3803b209240cc0058f9f000a082c3ea87510fb220ec01880352096360482680270daa184c30a87e10ba21c1c38280028077002c8198f9f000a082c3ee878d0062412c01d901b035a413201dcf9f000a412c01a9033001600ec7f389f3111a186c08182730e2a2fd201dd03300621864013904c806b08bc00a83c4801727648268503196a4122002c005208e002c27784ed00a240ca005c005208e3e7c005901b006a413434986070db200ec35a8e9d1096350c3ed820b206500d6187904c801700d40059049111a186c0cc810321f610740ee4051a4ea412201ac00b20923e7c01a822f13e649d481940359f3e002c824904d0c0e001482386930eaa3a7401a86b50c161b44184403590961f6c5a48cb52065002e7cf9279206615c40029047209a1a4c005901b061e1b6401d831f1d3a1a1457d803501062402005c755000a49e42b8851d00162234580400b9f3e4134002904724f240cc74e8b490fb2)) (q (ReplayFast.packedGroup 3 0x11c01d82610c16007c32d86c100da1b1c2468ad9169e1ab460c81c5009e1284004800f0005002e00680070016004c17980250039004e00386e7161600043da400d802e1e0400c8017000e003400d8124801b040c0038005001a43345a7910700261c8c43080148037008c00d40198046001c1ab4017800e049400380050032005c13440198042012c0028007002e00641234021800e2ff400280170dca00ac13382570599005e0038c39000e497c0138627067a06e401640058042005c0024009801238ca012c0090089008e00485848043002430e401f8bee21c2007c4c50013001c092801f00123a4c13482b9004a) (ReplayFast.packedGroup 0 0x2800b0da60034003800300020042001c00b000e224437186c3216a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25902 : (runProg 6 (evenMask 217) (s25902,get4 s25902 0) p25902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h120 h122 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,Z7416,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5095,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1631,(R Z5869 u120 120),Z1631,Z1631⟩,⟨(R u49 Z2544 49),(R Z6566 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4042,(R Z7696 u122 122),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1939,Z6080,Z1939,Z1939⟩,⟨(R u127 Z2850 127),Z6767,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4769,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1296,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1296,Z1296⟩,⟨(R u44 Z2147 44),(R Z6199 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3175,Z6979,Z3175,Z3175⟩⟩,⟨⟨Z702,(R Z4930 u76 76),Z702,Z702⟩,⟨Z1447,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1447,Z1447⟩,⟨Z2357,(R Z6373 u88 88),Z2357,Z2357⟩,⟨Z3463,(R Z7185 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7509 u88 88),(R u1 Z37 1)⟩,⟨Z951,Z5144,Z951,Z951⟩,⟨(R Z1733 u36 36),(R Z5975 u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2621 113),Z6619,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z269,Z4426,Z269,Z269⟩,⟨Z1153,Z5296,Z1153,Z1153⟩,⟨Z2029,Z6112,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z6803 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,Z4827,Z484,Z484⟩,⟨Z1356,(R (R Z5569 u90 90) u120 120),Z1356,Z1356⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6231 u82 82) u122 122),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3244 63),(R Z7040 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z720,(R (R Z4977 u76 76) u90 90),Z720,Z720⟩,⟨Z1492,(R (R Z5777 u36 36) u100 100),Z1492,Z1492⟩,⟨Z2386,Z6412,Z2386,Z2386⟩,⟨Z3551,(R (R Z7211 u82 82) u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7542 u88 88),(R u1 Z91 1)⟩,⟨Z979,(R Z5163 u102 102),Z979,Z979⟩,⟨Z1808,(R Z6028 u122 122),Z1808,Z1808⟩,⟨(R Z2673 u36 36),Z6692,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4594 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1191,Z5436,Z1191,Z1191⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6143,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3045 127),(R Z6887 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4866 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,Z5625,Z1394,Z1394⟩,⟨(R u44 Z2246 44),Z6282,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3270 63),(R Z7091 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u22 Z1511 22),(R Z5798 u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6482,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3595,(R (R Z7237 u82 82) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3880,(R Z7604 u122 122),(R Z165 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5225 u36 36) u90 90) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1911,Z6058,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R Z6747 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z390,(R Z4739 u76 76),Z390,Z390⟩,⟨Z1260,(R Z5510 u90 90),Z1260,Z1260⟩,⟨Z2130,(R Z6176 u82 82),Z2130,Z2130⟩,⟨(R (R Z3119 u122 122) u128 128),Z6943,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4906 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1410,(R (R Z5713 u36 36) u100 100),Z1410,Z1410⟩,⟨Z2319,Z6336,Z2319,Z2319⟩,⟨Z3357,(R Z7127 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5039 u76 76) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1550 u86 86),Z5826,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2525 113),(R Z6532 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3644,(R (R Z7291 u82 82) u122 122),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R Z7490 u88 88),(R u65 Z19 65)⟩,⟨Z922,(R (R (R Z5105 u36 36) u90 90) u100 100),Z922,Z922⟩,⟨(R Z1655 u128 128),(R Z5951 u122 122),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2551 49),Z6580,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4106 u76 76),(R Z7722 u122 122),(R u65 Z233 65)⟩,⟨(R u22 Z1079 22),(R (R Z5272 u36 36) u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2001,Z6091,Z2001,Z2001⟩,⟨(R Z2880 u54 54),Z6780,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4799 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1300,(R (R (R (R Z5548 u36 36) u90 90) u100 100) u120 120),Z1300,Z1300⟩,⟨(R u44 Z2151 44),(R Z6204 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3196,Z6989,Z3196,Z3196⟩⟩,⟨⟨Z706,(R Z4935 u76 76),Z706,Z706⟩,⟨Z1467,(R (R Z5762 u36 36) u100 100),Z1467,Z1467⟩,⟨Z2362,(R Z6379 u88 88),Z2362,Z2362⟩,⟨Z3493,(R Z7190 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7518 u88 88),(R u1 Z41 1)⟩,⟨Z966,(R (R Z5149 u36 36) u100 100),Z966,Z966⟩,⟨Z1737,Z5990,Z1737,Z1737⟩,⟨(R u113 Z2632 113),(R Z6628 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4462,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1174,Z5303,Z1174,Z1174⟩,⟨Z2038,Z6118,Z2038,Z2038⟩,⟨Z2978,Z6825,Z2978,Z2978⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4836,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1370,(R (R Z5581 u90 90) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2191 44),Z6242,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3255 127),(R Z7044 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4984 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1497,(R (R (R Z5783 u36 36) u100 100) u120 120),Z1497,Z1497⟩,⟨(R Z2395 u102 102),Z6436,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3561,(R Z7216 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7548 u88 88),(R u65 Z116 65)⟩,⟨Z983,Z5176,Z983,Z983⟩,⟨(R Z1815 u100 100),(R Z6034 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2695 u120 120),(R Z6706 u122 122),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4638 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1195 22),(R (R Z5454 u36 36) u100 100),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6155,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 Z3056 127),(R Z6904 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4872 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1398,Z5656,Z1398,Z1398⟩,⟨(R u44 Z2254 44),(R Z6294 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3274 63),Z7096,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5022 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u22 Z1515 22),(R Z5803 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6494,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3616,(R Z7241 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z179,Z3886,(R Z7642 u122 122),Z179⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5237 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),Z6063,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z6751 u82 82),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4743 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1282 u90 90),(R Z5521 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,(R Z6182 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z6948 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4914 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1414,(R Z5719 u102 102),Z1414,Z1414⟩,⟨Z2338,(R Z6348 u122 122),Z2338,Z2338⟩,⟨Z3397,(R Z7144 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5044 u76 76) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5838,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3651,(R Z7317 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R Z7498 u88 88),(R u65 Z24 65)⟩,⟨Z934,(R Z5114 u90 90),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5960,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z6598 u122 122),Z2594,Z2594⟩⟩,⟨⟨Z247,Z4202,Z7755,Z247⟩,⟨(R u22 Z1087 22),(R (R Z5276 u36 36) u100 100),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2007,(R Z6100 u122 122),Z2007,Z2007⟩,⟨Z2912,Z6790,Z2912,Z2912⟩⟩,⟨⟨Z459,(R (R Z4803 u36 36) u100 100),Z459,Z459⟩,⟨Z1304,(R (R Z5553 u90 90) u102 102),Z1304,Z1304⟩,⟨Z2155,(R Z6212 u82 82),Z2155,Z2155⟩,⟨(R u118 Z3211 118),Z6997,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z711,(R (R Z4966 u76 76) u90 90),Z711,Z711⟩,⟨Z1478,(R (R Z5769 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2368,(R Z6391 u88 88),Z2368,Z2368⟩,⟨Z3500,(R (R Z7201 u82 82) u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R Z7523 u88 88),(R u1 Z45 1)⟩,⟨Z971,(R (R (R Z5154 u36 36) u100 100) u120 120),Z971,Z971⟩,⟨(R Z1763 u102 102),Z6007,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),Z6660,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4506,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),Z5312,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2045,Z6126,Z2045,Z2045⟩,⟨Z2986,Z6836,Z2986,Z2986⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4853,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1377,Z5606,Z1377,Z1377⟩,⟨Z2235,Z6252,Z2235,Z2235⟩,⟨(R u127 Z3259 127),Z7070,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5005 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u22 Z1502 22),(R Z5789 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2401,(R Z6446 u122 122),Z2401,Z2401⟩,⟨Z3574,(R Z7223 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z7556 u88 88) u122 122),(R u65 Z127 65)⟩,⟨Z987,Z5211,Z987,Z987⟩,⟨Z1874,Z6042,Z1874,Z1874⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6714 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z365,(R Z4710 u120 120),Z365,Z365⟩,⟨Z1200,(R (R Z5466 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2104,Z6160,Z2104,Z2104⟩,⟨Z3071,(R Z6914 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z586,(R Z4886 u120 120),Z586,Z586⟩,⟨Z1402,(R Z5673 u102 102),Z1402,Z1402⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6310,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u22 Z1520 22),(R Z5809 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2509 49),Z6503,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3620,(R (R Z7247 u82 82) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3998,Z7649,(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1031 22),Z5253,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1925,Z6068,Z1925,Z1925⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R Z6756 u82 82),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4750 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1287,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1287,Z1287⟩,⟨(R u44 Z2139 44),(R Z6188 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3152 127),(R Z6955 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R (R Z4918 u76 76) u120 120),Z688,Z688⟩,⟨Z1429,(R Z5735 u120 120),Z1429,Z1429⟩,⟨Z2348,(R Z6358 u88 88),Z2348,Z2348⟩,⟨Z3418,(R Z7169 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z793 79),(R Z5050 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5852,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6546,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3666,Z7374,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R Z7504 u88 88),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5128 u36 36) u100 100),Z940,Z940⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5966,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6604,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4330 u36 36) u100 100),Z7799,(R u22 Z261 22)⟩,⟨(R (R u22 Z1100 22) u54 54),(R Z5283 u102 102),(R (R u22 Z1100 22) u54 54),(R (R u22 Z1100 22) u54 54)⟩,⟨Z2024,Z6106,Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R Z6796 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,(R (R Z4817 u90 90) u102 102),Z478,Z478⟩,⟨Z1308,(R Z5561 u90 90),Z1308,Z1308⟩,⟨Z2171,(R Z6222 u82 82),Z2171,Z2171⟩,⟨(R u63 Z3235 63),(R Z7026 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,(R (R Z4972 u76 76) u90 90),Z716,Z716⟩,⟨Z1482,(R (R Z5773 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2377,Z6404,Z2377,Z2377⟩,⟨Z3527,(R (R Z7205 u82 82) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7528 u88 88),(R u65 Z66 65)⟩,⟨Z975,(R Z5158 u102 102),Z975,Z975⟩,⟨(R Z1786 u36 36),Z6019,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6670 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1185 22),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2052 u36 36),Z6132,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2991,Z6866,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4861 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1389,(R (R (R Z5614 u36 36) u100 100) u120 120),Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z6264,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7085 u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,(R Z5794 u102 102),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6455,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3585,(R Z7228 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z158,Z3874,Z7567,Z158⟩,⟨Z1004,(R Z5219 u120 120),Z1004,Z1004⟩,⟨Z1893,(R Z6048 u88 88),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6733,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z377,(R Z4734 u76 76),Z377,Z377⟩,⟨Z1235,(R Z5477 u102 102),Z1235,Z1235⟩,⟨Z2110,(R Z6170 u82 82),Z2110,Z2110⟩,⟨(R u44 Z3087 44),(R Z6932 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4900,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1406,Z5688,Z1406,Z1406⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨Z3328,Z7111,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z5032 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1542,(R Z5813 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2516 49),Z6520,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3637,(R Z7269 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4022,Z7667,(R u1 Z200 1)⟩,⟨Z1063,Z5262,Z1063,Z1063⟩,⟨Z1931,Z6075,Z1931,Z1931⟩,⟨(R u63 Z2826 63),(R (R Z6763 u82 82) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1292,(R Z5540 u90 90),Z1292,Z1292⟩,⟨Z2143,(R Z6194 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3163 127),Z6971,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R Z4925 u76 76),Z692,Z692⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5753 u36 36) u100 100) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2352,(R Z6364 u88 88),Z2352,Z2352⟩,⟨Z3452,(R Z7176 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5054 u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1617,Z5858,Z1617,Z1617⟩,⟨(R u113 Z2537 113),Z6556,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3691,(R Z7401 u88 88),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,Z7427,(R u1 Z5 1)⟩,⟨(R u22 Z875 22),(R Z5099 u120 120),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1644,(R Z5887 u82 82),Z1644,Z1644⟩,⟨(R u49 Z2545 49),(R Z6567 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4066 u76 76) u90 90),Z7698,(R u65 Z226 65)⟩,⟨Z1075,(R (R Z5269 u36 36) u100 100),Z1075,Z1075⟩,⟨Z1942,Z6087,Z1942,Z1942⟩,⟨(R u127 Z2852 127),Z6772,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1297,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1297,Z1297⟩,⟨(R u44 Z2148 44),(R Z6200 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3177,(R Z6981 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z703,(R Z4931 u76 76),Z703,Z703⟩,⟨Z1452,(R (R (R (R Z5758 u36 36) u100 100) u102 102) u120 120),Z1452,Z1452⟩,⟨Z2358,(R Z6374 u88 88),Z2358,Z2358⟩,⟨Z3465,(R (R Z7187 u82 82) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R Z7511 u88 88) u122 122),(R u1 Z38 1)⟩,⟨Z960,(R Z5145 u120 120),Z960,Z960⟩,⟨(R Z1734 u36 36),Z5978,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2622 113),Z6620,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z275,Z4438,Z275,Z275⟩,⟨Z1167,Z5297,Z1167,Z1167⟩,⟨Z2030,(R Z6114 u88 88),Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z6811,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z485,(R (R Z4828 u36 36) u100 100),Z485,Z485⟩,⟨Z1364,(R Z5571 u90 90),Z1364,Z1364⟩,⟨(R Z2187 u122 122),(R (R Z6232 u82 82) u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3247 63),(R Z7041 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,(R Z4980 u76 76),Z721,Z721⟩,⟨Z1494,(R (R Z5779 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2387,Z6414,Z2387,Z2387⟩,⟨Z3553,(R (R Z7212 u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7543 u88 88),(R u1 Z92 1)⟩,⟨Z980,(R Z5164 u102 102),Z980,Z980⟩,⟨(R Z1812 u100 100),Z6030,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,(R Z6698 u122 122),Z2682,Z2682⟩⟩,⟨⟨(R u79 Z340 79),(R Z4596 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,(R Z5440 u120 120),Z1192,Z1192⟩,⟨(R (R Z2078 u100 100) u102 102),Z6146,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3049 127),(R Z6901 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4867 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1395,(R Z5635 u120 120),Z1395,Z1395⟩,⟨(R u44 Z2248 44),(R Z6290 u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3271 63),(R Z7092 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1512,(R (R Z5799 u102 102) u120 120),Z1512,Z1512⟩,⟨Z2454,(R Z6490 u122 122),Z2454,Z2454⟩,⟨Z3596,(R Z7238 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3881,(R Z7617 u122 122),(R Z166 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5231 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1912,Z6059,Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R Z6748 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z392,(R Z4740 u76 76),Z392,Z392⟩,⟨Z1273,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1273,Z1273⟩,⟨Z2131,(R (R Z6178 u82 82) u88 88),Z2131,Z2131⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z6945 u122 122),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4910 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1411,(R (R (R Z5714 u36 36) u100 100) u120 120),Z1411,Z1411⟩,⟨Z2326,Z6339,Z2326,Z2326⟩,⟨Z3359,Z7131,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z766 15),(R Z5040 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5833,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3645,(R Z7308 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7491 u88 88),(R u65 Z20 65)⟩,⟨Z925,(R (R Z5106 u90 90) u102 102),Z925,Z925⟩,⟨(R (R Z1656 u88 88) u128 128),Z5954,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6588,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4110 u76 76) u120 120),Z7741,(R u65 Z237 65)⟩,⟨(R u22 Z1081 22),(R (R Z5273 u36 36) u100 100),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2002,Z6092,Z2002,Z2002⟩,⟨(R Z2881 u54 54),Z6781,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4800,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1301,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1301,Z1301⟩,⟨(R u44 Z2152 44),(R Z6207 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3199 u54 54),(R Z6991 u122 122),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z708,(R (R Z4952 u76 76) u90 90),Z708,Z708⟩,⟨Z1468,(R (R Z5764 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2363,(R Z6380 u88 88),Z2363,Z2363⟩,⟨Z3495,(R Z7191 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R Z7519 u88 88),(R u1 Z42 1)⟩,⟨Z967,(R (R Z5150 u36 36) u100 100),Z967,Z967⟩,⟨(R (R Z1759 u100 100) u102 102),Z5992,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6631,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4482,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R Z5307 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,Z6120,Z2039,Z2039⟩,⟨Z2980,Z6826,Z2980,Z2980⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4846 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1371,Z5591,Z1371,Z1371⟩,⟨Z2229,Z6244,Z2229,Z2229⟩,⟨(R u127 Z3256 127),(R Z7046 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4989 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1499,(R (R Z5784 u36 36) u100 100),Z1499,Z1499⟩,⟨(R Z2396 u102 102),Z6438,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3563,(R Z7217 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7549 u88 88),(R u65 Z117 65)⟩,⟨Z984,Z5178,Z984,Z984⟩,⟨Z1817,(R Z6035 u82 82),Z1817,Z1817⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6707 u122 122),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z4646,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1196 22),(R Z5455 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6156,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3061 127),(R Z6905 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4873 u102 102) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1399,Z5662,Z1399,Z1399⟩,⟨(R u44 Z2255 44),(R Z6295 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3317,Z7097,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5023 u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1516,(R Z5805 u102 102),Z1516,Z1516⟩,⟨(R (R Z2503 u108 108) u128 128),Z6495,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3617,(R Z7242 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z3974 u76 76),Z7644,(R Z188 u76 76)⟩,⟨Z1023,Z5243,Z1023,Z1023⟩,⟨(R Z1920 u102 102),Z6064,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R Z6752 u82 82),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨Z401,(R Z4747 u76 76),Z401,Z401⟩,⟨(R Z1283 u90 90),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R Z6184 u82 82),Z2136,Z2136⟩,⟨(R u63 Z3128 63),(R Z6949 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R Z4915 u76 76),Z669,Z669⟩,⟨Z1418,(R Z5721 u102 102),Z1418,Z1418⟩,⟨Z2344,(R Z6350 u88 88),Z2344,Z2344⟩,⟨Z3399,(R Z7157 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z787 79),(R Z5045 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5843,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3661,Z7336,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7500 u88 88) u122 122),(R u65 Z25 65)⟩,⟨Z935,(R Z5118 u102 102),Z935,Z935⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6599 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u22 Z250 22),Z4206,(R Z7758 u122 122),(R u22 Z250 22)⟩,⟨(R u22 Z1088 22),(R Z5278 u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2009,(R Z6102 u82 82),Z2009,Z2009⟩,⟨(R u49 Z2920 49),(R Z6792 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z471,(R Z4810 u120 120),Z471,Z471⟩,⟨Z1305,(R (R Z5554 u90 90) u102 102),Z1305,Z1305⟩,⟨Z2156,(R Z6218 u82 82),Z2156,Z2156⟩,⟨(R u118 Z3212 118),Z7009,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z712,(R (R Z4968 u76 76) u90 90),Z712,Z712⟩,⟨Z1479,(R (R Z5770 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2369,(R (R Z6398 u88 88) u122 122),Z2369,Z2369⟩,⟨Z3505,(R (R Z7202 u82 82) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R Z7524 u88 88),(R u65 Z62 65)⟩,⟨Z972,(R (R Z5155 u36 36) u100 100),Z972,Z972⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨Z2647,Z6662,Z2647,Z2647⟩⟩,⟨⟨Z300,(R (R Z4514 u36 36) u100 100),Z300,Z300⟩,⟨Z1181,(R Z5418 u90 90),Z1181,Z1181⟩,⟨Z2046,Z6128,Z2046,Z2046⟩,⟨Z2988,(R Z6838 u122 122),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z518 15),(R Z4856 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z6254,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7082 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5008 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1503,(R Z5791 u102 102),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6447 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3575,(R Z7224 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R Z7561 u88 88),(R u65 Z128 65)⟩,⟨Z988,(R (R Z5212 u36 36) u100 100),Z988,Z988⟩,⟨Z1879,Z6043,Z1879,Z1879⟩,⟨Z2700,(R Z6717 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z369,Z4714,Z369,Z369⟩,⟨Z1201,(R (R Z5469 u36 36) u100 100),Z1201,Z1201⟩,⟨Z2105,(R Z6166 u122 122),Z2105,Z2105⟩,⟨(R u44 Z3083 44),(R (R Z6916 u82 82) u122 122),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z618,Z4894,Z618,Z618⟩,⟨Z1403,(R Z5674 u102 102),Z1403,Z1403⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6311,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3324,(R Z7106 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5027 u76 76) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1529,(R Z5810 u102 102),Z1529,Z1529⟩,⟨(R u49 Z2511 49),Z6507,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3632,(R Z7254 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4002,(R Z7651 u122 122),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1032 22),Z5254,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1926,Z6070,Z1926,Z1926⟩,⟨Z2806,(R Z6757 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z405 u88 88),Z4753,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1289,(R (R Z5533 u90 90) u102 102),Z1289,Z1289⟩,⟨(R u44 Z2140 44),(R Z6190 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3153 127),(R Z6956 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R Z4920 u76 76),Z689,Z689⟩,⟨Z1438,Z5736,Z1438,Z1438⟩,⟨Z2349,(R Z6360 u88 88),Z2349,Z2349⟩,⟨Z3420,(R Z7171 u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5051 u76 76) u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5853,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6547,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3680,Z7380,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7505 u88 88),(R u65 Z34 65)⟩,⟨Z948,Z5137,Z948,Z948⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2606 49),Z6607,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z262,(R Z4394 u90 90),(R Z7831 u122 122),Z262⟩,⟨(R (R u22 Z1101 22) u54 54),Z5288,(R (R u22 Z1101 22) u54 54),(R (R u22 Z1101 22) u54 54)⟩,⟨Z2025,Z6108,Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R Z6798 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z481,(R Z4819 u90 90),Z481,Z481⟩,⟨Z1309,(R Z5566 u90 90),Z1309,Z1309⟩,⟨Z2180,(R Z6223 u82 82),Z2180,Z2180⟩,⟨(R u63 Z3237 63),(R Z7035 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,(R (R Z4973 u76 76) u90 90),Z717,Z717⟩,⟨Z1483,(R (R Z5774 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2380,Z6406,Z2380,Z2380⟩,⟨Z3531,(R (R Z7206 u82 82) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R (R Z7530 u88 88) u122 122),(R u65 Z68 65)⟩,⟨Z976,(R Z5159 u102 102),Z976,Z976⟩,⟨(R Z1787 u36 36),Z6020,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6671 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4562 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1186 22),(R Z5424 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2053 u36 36),Z6134,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,(R Z6880 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4863 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,(R Z5619 u102 102),Z1390,Z1390⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨(R u63 Z3266 63),(R Z7087 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1507,(R Z5795 u102 102),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6460,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3589,(R Z7231 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z3875,(R Z7577 u122 122),Z162⟩,⟨Z1005,(R Z5222 u90 90),Z1005,Z1005⟩,⟨Z1894,Z6050,Z1894,Z1894⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6734 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z380,(R Z4736 u76 76),Z380,Z380⟩,⟨Z1236,(R (R Z5478 u102 102) u120 120),Z1236,Z1236⟩,⟨Z2113,(R Z6172 u82 82),Z2113,Z2113⟩,⟨(R u44 Z3091 44),Z6934,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4901 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1407,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1407,Z1407⟩,⟨Z2300,Z6323,Z2300,Z2300⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5033 u76 76) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5814 u102 102) u120 120),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2517 49),Z6523,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3639,(R Z7275 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4024,Z7670,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z5264,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1933,Z6076,Z1933,Z1933⟩,⟨(R u127 Z2846 127),Z6764,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4764,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1293,(R Z5541 u90 90),Z1293,Z1293⟩,⟨Z2144,(R Z6195 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3164 127),Z6972,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R Z4926 u76 76),Z694,Z694⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5754 u36 36) u100 100) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2353,(R Z6368 u88 88),Z2353,Z2353⟩,⟨Z3456,(R Z7178 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5063 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1628,Z5859,Z1628,Z1628⟩,⟨(R u113 Z2540 113),Z6558,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3694,(R Z7404 u88 88),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,Z7437,(R u1 Z9 1)⟩,⟨Z888,(R Z5103 u90 90),Z888,Z888⟩,⟨(R Z1653 u88 88),Z5890,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2549 49),(R Z6568 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4070 u76 76),Z7715,(R u65 Z227 65)⟩,⟨(R u22 Z1077 22),(R (R Z5270 u36 36) u100 100),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1977,Z6088,Z1977,Z1977⟩,⟨(R Z2855 u120 120),Z6776,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4774 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1298,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1298,Z1298⟩,⟨(R u44 Z2149 44),(R Z6202 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3183,Z6982,Z3183,Z3183⟩⟩,⟨⟨Z704,(R Z4933 u76 76),Z704,Z704⟩,⟨Z1464,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1464,Z1464⟩,⟨Z2359,(R Z6375 u88 88),Z2359,Z2359⟩,⟨Z3488,(R (R Z7188 u82 82) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7512 u88 88),(R u1 Z39 1)⟩,⟨Z964,Z5147,Z964,Z964⟩,⟨(R Z1735 u36 36),Z5980,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6626 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z284,Z4454,Z284,Z284⟩,⟨Z1168,Z5299,Z1168,Z1168⟩,⟨Z2032,(R Z6115 u88 88),Z2032,Z2032⟩,⟨(R Z2961 u122 122),(R Z6817 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z492,(R Z4829 u102 102),Z492,Z492⟩,⟨Z1366,(R Z5573 u90 90),Z1366,Z1366⟩,⟨(R (R Z2188 u108 108) u122 122),Z6236,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3253 127),(R Z7042 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R (R (R Z4981 u36 36) u76 76) u100 100),Z722,Z722⟩,⟨Z1495,(R (R (R Z5780 u36 36) u100 100) u120 120),Z1495,Z1495⟩,⟨Z2390,Z6416,Z2390,Z2390⟩,⟨Z3555,(R (R (R Z7214 u82 82) u88 88) u122 122),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R (R Z7545 u88 88) u122 122),(R u1 Z104 1)⟩,⟨Z981,Z5174,Z981,Z981⟩,⟨(R Z1813 u100 100),Z6031,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2688,(R Z6699 u122 122),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z341 79),Z4630,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1193 22),Z5447,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6147,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3050 127),(R Z6902 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z576,(R Z4868 u102 102),Z576,Z576⟩,⟨Z1396,Z5636,Z1396,Z1396⟩,⟨(R u44 Z2249 44),(R Z6291 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3272 63),(R (R Z7094 u88 88) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1513,(R Z5800 u102 102),Z1513,Z1513⟩,⟨Z2478,(R Z6491 u122 122),Z2478,Z2478⟩,⟨Z3613,(R Z7239 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3882,(R Z7631 u122 122),(R Z167 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5232 u90 90) u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1913,Z6060,Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R Z6749 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z394,(R (R (R Z4741 u36 36) u76 76) u100 100),Z394,Z394⟩,⟨Z1274,(R Z5514 u90 90),Z1274,Z1274⟩,⟨Z2133,(R (R Z6179 u82 82) u88 88),Z2133,Z2133⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z6946 u88 88),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1412,(R (R Z5715 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2327,(R Z6346 u122 122),Z2327,Z2327⟩,⟨Z3380,Z7133,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z767 15),(R Z5042 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5835 u120 120),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3647,(R Z7309 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7494 u88 88),(R u65 Z21 65)⟩,⟨Z926,(R Z5108 u90 90),Z926,Z926⟩,⟨(R (R Z1657 u88 88) u128 128),Z5955,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2570 113),Z6590,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4158,Z7744,(R u65 Z239 65)⟩,⟨(R u22 Z1082 22),(R (R (R Z5274 u36 36) u100 100) u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2004,(R Z6098 u122 122),Z2004,Z2004⟩,⟨(R Z2883 u54 54),Z6782,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4801,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1302,(R (R Z5551 u90 90) u102 102),Z1302,Z1302⟩,⟨Z2153,(R Z6210 u82 82),Z2153,Z2153⟩,⟨(R Z3201 u54 54),Z6993,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z709,(R (R (R Z4956 u36 36) u76 76) u100 100),Z709,Z709⟩,⟨Z1470,(R (R (R Z5765 u36 36) u100 100) u120 120),Z1470,Z1470⟩,⟨Z2364,(R Z6386 u88 88),Z2364,Z2364⟩,⟨Z3496,(R Z7195 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R (R Z7521 u88 88) u122 122),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5151 u36 36) u100 100),Z969,Z969⟩,⟨(R (R Z1760 u100 100) u102 102),Z5996,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),Z6639,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4498,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),Z5308,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2040,Z6122,Z2040,Z2040⟩,⟨Z2981,Z6829,Z2981,Z2981⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4849 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5598 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2230,Z6246,Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R Z7050 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1500,(R (R (R Z5786 u36 36) u100 100) u120 120),Z1500,Z1500⟩,⟨Z2397,Z6439,Z2397,Z2397⟩,⟨Z3564,(R Z7218 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R (R Z7551 u88 88) u122 122),(R u65 Z118 65)⟩,⟨Z985,Z5179,Z985,Z985⟩,⟨Z1871,(R Z6036 u82 82),Z1871,Z1871⟩,⟨(R Z2697 u100 100),(R Z6708 u122 122),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z353,(R Z4682 u120 120),Z353,Z353⟩,⟨(R u22 Z1197 22),Z5460,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6906 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4881,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1400,(R (R Z5667 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u44 Z2258 44),Z6298,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3318,Z7098,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5024 u76 76) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u22 Z1517 22),(R Z5806 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2504 u128 128),Z6496,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3618,(R Z7244 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3982,Z7645,(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1025 22),Z5245,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1922 u102 102),Z6066,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R Z6753 u82 82),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4748 u76 76) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1285 u90 90),(R Z5525 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),(R Z6186 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3140 63),(R Z6951 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R Z4916 u76 76),Z671,Z671⟩,⟨Z1425,(R (R Z5722 u102 102) u120 120),Z1425,Z1425⟩,⟨Z2345,(R Z6352 u88 88),Z2345,Z2345⟩,⟨Z3412,Z7159,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z788 79),(R Z5047 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5845,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6543,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3663,Z7340,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7501 u88 88),(R u65 Z26 65)⟩,⟨Z936,Z5120,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5963 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6600 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u22 Z255 22),Z4238,(R Z7765 u122 122),(R u22 Z255 22)⟩,⟨(R u22 Z1090 22),(R Z5281 u102 102),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2015,(R Z6103 u82 82),Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R Z6794 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,Z4812,Z472,Z472⟩,⟨Z1306,(R (R Z5555 u90 90) u102 102),Z1306,Z1306⟩,⟨Z2167,(R Z6219 u82 82),Z2167,Z2167⟩,⟨(R u118 Z3223 118),Z7012,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z714,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z714,Z714⟩,⟨Z1480,(R (R (R Z5771 u36 36) u100 100) u120 120),Z1480,Z1480⟩,⟨Z2370,(R (R Z6399 u88 88) u122 122),Z2370,Z2370⟩,⟨Z3506,(R (R Z7203 u82 82) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7525 u88 88),(R u65 Z63 65)⟩,⟨Z973,(R (R Z5156 u36 36) u100 100),Z973,Z973⟩,⟨Z1783,Z6015,Z1783,Z1783⟩,⟨Z2654,Z6663,Z2654,Z2654⟩⟩,⟨⟨(R u15 Z308 15),Z4538,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1183 22),(R Z5419 u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2050,Z6130,Z2050,Z2050⟩,⟨Z2989,Z6860,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z519 15),Z4857,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,(R (R Z5610 u36 36) u100 100),Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6256,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7083 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5009 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1504,(R Z5792 u102 102),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6448 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3578,(R (R Z7226 u82 82) u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7563 u88 88) u122 122),(R u65 Z130 65)⟩,⟨Z989,(R Z5213 u102 102),Z989,Z989⟩,⟨Z1885,(R Z6046 u88 88),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6720,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z372,(R Z4722 u120 120),Z372,Z372⟩,⟨Z1202,(R (R (R Z5470 u36 36) u100 100) u120 120),Z1202,Z1202⟩,⟨Z2107,(R Z6167 u122 122),Z2107,Z2107⟩,⟨(R u44 Z3085 44),Z6929,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4897,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1404,(R Z5676 u102 102),Z1404,Z1404⟩,⟨(R u44 Z2265 44),Z6312,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z5029 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1530,(R (R Z5811 u102 102) u120 120),Z1530,Z1530⟩,⟨(R u49 Z2514 49),Z6511,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3633,(R (R Z7256 u82 82) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4006,Z7653,(R (R Z193 u76 76) u100 100)⟩,⟨Z1037,(R (R Z5258 u36 36) u100 100),Z1037,Z1037⟩,⟨Z1928,Z6071,Z1928,Z1928⟩,⟨(R u63 Z2814 63),(R Z6760 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,(R (R Z4758 u36 36) u100 100),Z406,Z406⟩,⟨Z1290,(R Z5535 u90 90),Z1290,Z1290⟩,⟨Z2141,(R Z6191 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3154 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R (R Z4923 u76 76) u90 90),Z690,Z690⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5740 u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2350,(R Z6362 u88 88),Z2350,Z2350⟩,⟨Z3434,(R Z7173 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5052 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5855,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6548,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3686,(R Z7399 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,(R Z7506 u88 88),Z35⟩,⟨Z949,(R (R Z5138 u36 36) u100 100),Z949,Z949⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5970,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6615,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4406 u90 90),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z2027,Z6110,Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R Z6799 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z482,(R Z4822 u90 90),Z482,Z482⟩,⟨Z1341,(R Z5567 u90 90),Z1341,Z1341⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6224 u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3239 63),(R Z7038 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z718,(R (R Z4975 u76 76) u90 90),Z718,Z718⟩,⟨Z1490,(R (R Z5775 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2381,Z6408,Z2381,Z2381⟩,⟨Z3536,(R (R Z7207 u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z7532 u88 88),(R u65 Z70 65)⟩,⟨Z977,(R Z5160 u102 102),Z977,Z977⟩,⟨(R Z1788 u36 36),(R Z6026 u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6672 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4574 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1187,(R (R Z5428 u90 90) u120 120),Z1187,Z1187⟩,⟨(R Z2055 u36 36),Z6136,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3025 63),(R Z6884 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4864 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,(R Z5621 u102 102),Z1392,Z1392⟩,⟨(R u44 Z2243 44),Z6272,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3267 63),(R Z7088 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1508 22),(R Z5796 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6463,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3591,(R Z7234 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3878,(R Z7587 u122 122),(R Z163 u36 36)⟩,⟨Z1006,(R Z5223 u90 90),Z1006,Z1006⟩,⟨Z1896,Z6054,Z1896,Z1896⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6735,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z383,(R (R Z4737 u76 76) u90 90),Z383,Z383⟩,⟨Z1248,Z5489,Z1248,Z1248⟩,⟨Z2121,(R Z6174 u82 82),Z2121,Z2121⟩,⟨Z3106,Z6935,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R Z4902 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1408,(R (R Z5710 u36 36) u100 100),Z1408,Z1408⟩,⟨Z2303,Z6326,Z2303,Z2303⟩,⟨Z3352,(R Z7117 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),(R Z5034 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5824,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),(R Z6530 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3641,(R (R Z7277 u82 82) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R Z7672 u122 122),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R Z5265 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1935,Z6078,Z1935,Z1935⟩,⟨(R u127 Z2847 127),(R Z6765 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4765 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1294,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z1294,Z1294⟩,⟨Z2145,(R Z6196 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3165 127),Z6974,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R (R (R Z4927 u36 36) u76 76) u100 100),Z695,Z695⟩,⟨(R Z1445 u76 76),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2355,(R Z6370 u88 88),Z2355,Z2355⟩,⟨Z3458,(R Z7180 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5069,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,(R Z5860 u120 120),Z1629,Z1629⟩,⟨Z2541,Z6559,Z2541,Z2541⟩,⟨Z3696,(R Z7408 u88 88),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R Z7489 u88 88),(R u1 Z18 1)⟩,⟨Z917,(R Z5104 u90 90),Z917,Z917⟩,⟨(R (R Z1654 u88 88) u128 128),Z5902,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2550 49),Z6572,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4074 u76 76),(R Z7717 u122 122),(R u65 Z232 65)⟩,⟨(R u22 Z1078 22),(R (R Z5271 u36 36) u100 100),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1978,Z6090,Z1978,Z1978⟩,⟨Z2878,(R Z6779 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),(R Z4781 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1299,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1299,Z1299⟩,⟨(R u44 Z2150 44),(R Z6203 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3189,Z6985,Z3189,Z3189⟩⟩,⟨⟨Z705,(R (R Z4934 u76 76) u120 120),Z705,Z705⟩,⟨Z1465,(R (R Z5761 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2361,(R Z6376 u88 88),Z2361,Z2361⟩,⟨Z3489,(R Z7189 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7515 u88 88),(R u1 Z40 1)⟩,⟨Z965,(R (R (R Z5148 u36 36) u100 100) u102 102),Z965,Z965⟩,⟨(R Z1736 u36 36),Z5988,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6627 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4458 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1171,(R Z5300 u120 120),Z1171,Z1171⟩,⟨Z2033,(R Z6116 u88 88),Z2033,Z2033⟩,⟨Z2977,Z6822,Z2977,Z2977⟩⟩,⟨⟨Z503,(R Z4835 u120 120),Z503,Z503⟩,⟨Z1369,(R Z5577 u90 90),Z1369,Z1369⟩,⟨Z2189,(R Z6238 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3254 127),(R Z7043 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,(R (R Z4982 u76 76) u102 102),Z723,Z723⟩,⟨Z1496,(R (R Z5781 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2393,Z6428,Z2393,Z2393⟩,⟨Z3560,(R Z7215 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7546 u88 88),(R u65 Z115 65)⟩,⟨Z982,(R Z5175 u120 120),Z982,Z982⟩,⟨(R Z1814 u100 100),Z6032,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6700 u122 122),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4634,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1194 22),(R Z5451 u120 120),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6148,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3051 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,(R Z4869 u102 102),Z579,Z579⟩,⟨Z1397,(R (R Z5653 u36 36) u100 100),Z1397,Z1397⟩,⟨(R u44 Z2252 44),(R Z6292 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3273 63),Z7095,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5021 u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u22 Z1514 22),(R Z5802 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2495,(R Z6492 u122 122),Z2495,Z2495⟩,⟨Z3614,(R Z7240 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,Z3885,Z7636,Z173⟩,⟨(R Z1020 u82 82),Z5236,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z1918 u102 102),Z6062,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R Z6750 u82 82) u88 88),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨Z397,(R (R Z4742 u76 76) u102 102),Z397,Z397⟩,⟨Z1280,(R Z5519 u90 90),Z1280,Z1280⟩,⟨Z2134,(R (R Z6180 u82 82) u88 88),Z2134,Z2134⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z6947 u88 88),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4912 u76 76) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1413,(R Z5717 u102 102),Z1413,Z1413⟩,⟨Z2330,(R Z6347 u122 122),Z2330,Z2330⟩,⟨Z3395,(R Z7136 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z768 15),(R Z5043 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5836 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3649,(R Z7313 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7497 u88 88),(R u65 Z22 65)⟩,⟨Z927,(R (R Z5112 u90 90) u120 120),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5958,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6591,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z244,(R Z4198 u90 90),Z7750,Z244⟩,⟨(R u22 Z1084 22),(R (R Z5275 u36 36) u100 100),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2006,(R Z6099 u122 122),Z2006,Z2006⟩,⟨Z2884,Z6784,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z452 65),Z4802,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1303,(R (R Z5552 u90 90) u102 102),Z1303,Z1303⟩,⟨Z2154,(R Z6211 u82 82),Z2154,Z2154⟩,⟨(R Z3203 u54 54),Z6994,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z710,(R (R Z4963 u76 76) u120 120),Z710,Z710⟩,⟨Z1471,(R (R Z5768 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2366,(R Z6388 u88 88),Z2366,Z2366⟩,⟨Z3498,(R Z7199 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7522 u88 88),(R u1 Z44 1)⟩,⟨Z970,(R (R Z5153 u36 36) u100 100),Z970,Z970⟩,⟨(R (R Z1761 u100 100) u102 102),Z5999,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2635 113),Z6644,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4502 u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),Z5309,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2044,Z6124,Z2044,Z2044⟩,⟨Z2984,Z6832,Z2984,Z2984⟩⟩,⟨⟨(R Z510 u90 90),Z4852,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1376,Z5601,Z1376,Z1376⟩,⟨Z2231,Z6248,Z2231,Z2231⟩,⟨(R u127 Z3258 127),(R (R Z7052 u82 82) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5003 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1501,(R (R (R Z5787 u36 36) u100 100) u120 120),Z1501,Z1501⟩,⟨(R Z2398 u102 102),Z6440,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3572,(R Z7220 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7553 u88 88),(R u65 Z126 65)⟩,⟨Z986,Z5183,Z986,Z986⟩,⟨Z1873,Z6040,Z1873,Z1873⟩,⟨(R (R Z2698 u100 100) u120 120),Z6713,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z364,(R Z4698 u120 120),Z364,Z364⟩,⟨(R u22 Z1198 22),(R Z5461 u120 120),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2096,Z6159,Z2096,Z2096⟩,⟨Z3068,(R Z6910 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u44 Z585 44),Z4882,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1401,(R (R Z5668 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u44 Z2261 44),Z6302,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5025 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1519,(R Z5807 u102 102),Z1519,Z1519⟩,⟨(R (R Z2505 u108 108) u128 128),Z6500,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3619,(R Z7245 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3994 u90 90),Z7646,(R Z190 u100 100)⟩,⟨(R u22 Z1027 22),(R (R Z5248 u36 36) u100 100),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1923,Z6067,Z1923,Z1923⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),(R Z6755 u82 82),(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4749 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5531 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),(R Z6187 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3151 127),(R Z6952 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z686,(R Z4917 u76 76),Z686,Z686⟩,⟨Z1427,(R Z5723 u102 102),Z1427,Z1427⟩,⟨Z2347,(R Z6354 u88 88),Z2347,Z2347⟩,⟨Z3417,(R Z7162 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z792 79),(R Z5049 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5848,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6544,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3665,Z7359,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R Z7502 u88 88),(R u65 Z28 65)⟩,⟨Z938,Z5127,Z938,Z938⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6603,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z256,(R Z4242 u120 120),(R Z7767 u122 122),Z256⟩,⟨(R u22 Z1093 22),(R (R Z5282 u102 102) u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2016,(R Z6104 u82 82),Z2016,Z2016⟩,⟨(R u49 Z2929 49),(R Z6795 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z475,(R (R (R Z4816 u36 36) u90 90) u100 100),Z475,Z475⟩,⟨Z1307,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1307,Z1307⟩,⟨Z2169,(R Z6220 u82 82),Z2169,Z2169⟩,⟨(R (R Z3226 u122 122) u128 128),Z7018,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨Z715,(R (R (R Z4970 u76 76) u90 90) u102 102),Z715,Z715⟩,⟨Z1481,(R (R Z5772 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2375,(R (R Z6400 u88 88) u122 122),Z2375,Z2375⟩,⟨Z3525,(R (R Z7204 u82 82) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R Z7527 u88 88),(R u65 Z65 65)⟩,⟨Z974,(R Z5157 u102 102),Z974,Z974⟩,⟨Z1785,Z6016,Z1785,Z1785⟩,⟨Z2665,Z6664,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z309 15),(R Z4542 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1184 22),(R Z5420 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2051 u36 36),Z6131,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2990,(R Z6862 u122 122),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1387,(R (R Z5613 u36 36) u100 100),Z1387,Z1387⟩,⟨(R Z2238 u108 108),Z6260,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3262 127),(R Z7084 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5010 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1505 22),(R (R Z5793 u102 102) u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6452,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3579,(R Z7227 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R (R Z7565 u88 88) u122 122),Z141⟩,⟨Z990,Z5218,Z990,Z990⟩,⟨Z1886,(R Z6047 u88 88),Z1886,Z1886⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6731 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z374,(R Z4733 u76 76),Z374,Z374⟩,⟨Z1207,(R (R Z5471 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2108,(R Z6168 u122 122),Z2108,Z2108⟩,⟨Z3086,(R Z6931 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4899,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1405,(R Z5678 u102 102),Z1405,Z1405⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6314,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R Z5030 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1536,(R Z5812 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3635,(R (R Z7264 u82 82) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z194,Z4018,Z7660,Z194⟩,⟨Z1049,(R Z5259 u102 102),Z1049,Z1049⟩,⟨Z1929,Z6072,Z1929,Z1929⟩,⟨(R u63 Z2815 63),(R Z6761 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4761,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1291,(R (R Z5539 u90 90) u120 120),Z1291,Z1291⟩,⟨Z2142,(R Z6192 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3162 127),Z6967,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4924 u76 76),Z691,Z691⟩,⟨(R Z1442 u90 90),(R Z5747 u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2351,(R Z6363 u88 88),Z2351,Z2351⟩,⟨Z3437,(R (R Z7174 u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1606,(R Z5857 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6555,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3690,(R Z7400 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7508 u88 88),(R u1 Z36 1)⟩,⟨Z950,Z5141,Z950,Z950⟩,⟨Z1712,(R Z5974 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6616,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4410 u90 90) u120 120),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1130,Z5294,Z1130,Z1130⟩,⟨Z2028,Z6111,Z2028,Z2028⟩,⟨(R u113 Z2955 113),(R Z6802 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z483,(R (R Z4823 u90 90) u120 120),Z483,Z483⟩,⟨Z1355,(R Z5568 u90 90),Z1355,Z1355⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6230 u82 82) u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3242 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z719,(R (R (R Z4976 u76 76) u90 90) u120 120),Z719,Z719⟩,⟨Z1491,(R (R (R Z5776 u36 36) u100 100) u120 120),Z1491,Z1491⟩,⟨Z2384,Z6410,Z2384,Z2384⟩,⟨Z3538,(R (R Z7208 u82 82) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7539 u88 88),Z88⟩,⟨Z978,(R Z5161 u102 102),Z978,Z978⟩,⟨(R Z1789 u36 36),(R Z6027 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),Z6691,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4578 u36 36) u100 100) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,(R Z5430 u90 90),Z1189,Z1189⟩,⟨Z2065,Z6140,Z2065,Z2065⟩,⟨(R u63 Z3037 63),Z6886,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4865 u36 36) u100 100) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,(R Z5623 u102 102),Z1393,Z1393⟩,⟨(R u44 Z2245 44),Z6280,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3269 63),(R Z7089 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1510,(R Z5797 u102 102),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6470,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3593,(R Z7235 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3879,(R Z7596 u122 122),(R Z164 u36 36)⟩,⟨Z1016,(R Z5224 u90 90),Z1016,Z1016⟩,⟨Z1897,Z6055,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6737,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z386,(R Z4738 u76 76),Z386,Z386⟩,⟨Z1259,(R Z5507 u120 120),Z1259,Z1259⟩,⟨Z2122,(R Z6175 u82 82),Z2122,Z2122⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z6939,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4904 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1409,(R (R Z5711 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2304,Z6328,Z2304,Z2304⟩,⟨Z3355,Z7118,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z764 15),(R Z5038 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1549 u90 90),(R Z5825 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6531 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,(R (R Z7289 u82 82) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4038 u120 120),(R Z7677 u122 122),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),Z5266,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1937,Z6079,Z1937,Z1937⟩,⟨(R u127 Z2849 127),Z6766,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1295,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1295,Z1295⟩,⟨Z2146,(R Z6198 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3166 127),Z6975,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R (R Z4928 u76 76) u102 102),Z697,Z697⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5756 u36 36) u100 100) u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2356,(R Z6371 u88 88),Z2356,Z2356⟩,⟨Z3462,(R Z7181 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5088 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1630,Z5864,Z1630,Z1630⟩,⟨(R u49 Z2543 49),Z6560,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3697,(R (R Z7410 u88 88) u122 122),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25902 ok25902)
