import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s40352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 8560118003799113007142) (lf 57349)) (node (lf 188431) (lf 963877534855512118) (lf 188431) (lf 188431)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 14966882372) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 40133852209157) (lf 3490135) (lf 16375513136) (lf 40133852209157)) (node (lf 31338833174565) (lf 1080987066810892384) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197523471) (lf 963865983540854830) (lf 61028197523471) (lf 61028197523471)) (node (lf 7718199347) (lf 8117315064743311228936) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854089) (lf 102265520676922) (lf 134153707094086) (lf 26939175854089)) (node (lf 1071961176664260750) (lf 9297978747454954586128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104575551798932480008470554) (lf 105012756471820) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712114409) (lf 7231871351402665394188) (lf 16712114409) (lf 16712114409))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 1116992771199516696) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 108864469516324) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 111060607123476) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3309875) (lf 127554489745446) (lf 1335435)) (node (lf 2214830105) (lf 981891933633462330) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 819747495990444072) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943787) (lf 1098989372571549770) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3539297) (lf 103366441533496) (lf 1138699)) (node (lf 57728186064937) (lf 837748699420622864) (lf 57728186064937) (lf 57728186064937)) (node (lf 63227757748243) (lf 9150593962542034059310) (lf 63227757748243) (lf 63227757748243)) (node (lf 1675407238955417700) (lf 97865662087176) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1543675923) (lf 837759150552727568) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 8265069165716397735952) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 891817738707189768) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 101164465455116) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 1080981565829988376) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 12819185706) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 101158828245028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 108863060230186) (lf 9463472261)) (node (lf 352291) (lf 131952334995528) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 1116985074618269736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 1099005865245966440) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3539313) (lf 120958627840056) (lf 1155085)) (node (lf 10994736874783047434250) (lf 8264843985735028801552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728661) (lf 1080966172667084858) (lf 1728661) (lf 1728661)) (node (lf 2007269) (lf 7453376393276635529224) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 819740897712504856) (lf 12685090965) (lf 12685090965)) (node (lf 14832853149) (lf 882810539720867852) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025498824769596) (lf 9003001976861882023948) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51129237020685) (lf 1080956280485314600) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 7895963154052764991516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927751) (lf 134153237332016) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 1044938474622779428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 990895278289027120) (lf 9597689991)) (node (lf 100617059377319) (lf 1135020368882270286) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461643) (lf 9150666016837537234984) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657386792662138928) (lf 9002677715489687502856) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3154255887) (lf 3375485) (lf 7453376426261984362564) (lf 3154255887)) (node (lf 61026184060971) (lf 6862972500923845558288) (lf 61026184060971) (lf 61026184060971)) (node (lf 47834326425623) (lf 1117012562409111624) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 9003001974662858768392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910035) (lf 117658683621400) (lf 1677910035) (lf 1677910035)) (node (lf 65424633258023) (lf 1116985074618007576) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585337444088922204) (lf 860290892853379092) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 14093889000144529899614) (lf 1044916484390125588) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 121508719763613) (lf 981880387217866798) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091037) (lf 8043600157037493141532) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642313) (lf 12348809272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 1099005860212703268) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 7453367402570055188518) (lf 155659)) (node (lf 1319063) (lf 1008913531129298998) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449384) (lf 1098986074036666436) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 40134926082057) (lf 3440987) (lf 103366038880306) (lf 40134926082057)) (node (lf 26940786663433) (lf 1135030262339436640) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644899552838074382) (lf 1116988373153153070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 8117333079141820743688) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244966473436872716) (lf 131954482479139) (lf 120959835799626) (lf 10035244966473436872716)) (node (lf 26941189333009) (lf 8264979093723850162192) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003542139091) (lf 127556167467103) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 765688905688498188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598996) (lf 107212853280796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772715033) (lf 1008908577555300376) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 1826852) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 134150351650836) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 8560280133385698639910) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 1080971125435793466) (lf 2214797329) (lf 2214797329)) (node (lf 98530627489893313900199942) (lf 8855256902879259574312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980517099) (lf 14765514844) (lf 16980517099) (lf 16980517099))) (node (node (lf 5033287691) (lf 3342691) (lf 107764488110136) (lf 5033287691)) (node (lf 128105521160359) (lf 981863889643962384) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668770955282) (lf 9298276001523035996206) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114419) (lf 7305739390291907379208) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570256915) (lf 927848735286345744) (lf 5570256915) (lf 5570256915)) (node (lf 16308986035) (lf 8265123208911926280208) (lf 16308986035) (lf 16308986035)) (node (lf 8389369947) (lf 945860934235734024) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 103363488743436) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 878297596123529256) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 1135026961187029016) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 105015306240048) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 393252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 134151828045866) (lf 13221601413)) (node (lf 1466531) (lf 136352529055816) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 8855364989270316662824) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 6272523563778688778248) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946296333) (lf 3309941) (lf 8560280143281303289912) (lf 1946296333)) (node (lf 15772016811) (lf 6420223621556246741008) (lf 15772016811) (lf 15772016811)) (node (lf 1810629) (lf 9150593969139103825978) (lf 1810629) (lf 1810629)) (node (lf 7986667575) (lf 9002902895471056437256) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243008891927830546) (lf 107212852920344) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 103366442500244) (lf 1008892084880637976) (lf 103366442500244) (lf 103366442500244)) (node (lf 139103322218653) (lf 9396019212) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050869) (lf 990873288056274964) (lf 17249050869) (lf 17249050869))) (node (node (lf 85837127537679366701088780) (lf 1116999921246863400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 9150341751067296202780) (lf 4094124061) (lf 4094124061)) (node (lf 16577798375) (lf 891817741525762098) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 945864778902454308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 13153894448) (lf 11208351879)) (node (lf 127005875314855) (lf 1008923977362178134) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 819750794525327406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194345) (lf 828737101985251336) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 3473789) (lf 8117477227315245695044) (lf 5301985295)) (node (lf 61026049810471) (lf 8043564121643404345360) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650887) (lf 1117024657037197384) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 7231790286609372577804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838659591) (lf 123158389325848) (lf 5838659591) (lf 5838659591)) (node (lf 11437512781245968695318) (lf 95662343831576) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 17248821469) (lf 12819005460) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 101165002326036) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 1080959579020197934) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 9297978754052024352796) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820872) (lf 1098983324787834936) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440927) (lf 846767993437683750) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 108862791794726) (lf 1204357)) (node (lf 1269903) (lf 1116999922186387510) (lf 1269903) (lf 1269903)) (node (lf 6778593349) (lf 6862972514117985091624) (lf 6778593349) (lf 6778593349)) (node (lf 8255266859) (lf 990900782491205702) (lf 8255266859) (lf 8255266859))) (node (node (lf 92918464454791) (lf 3293533) (lf 7748542335944778924082) (lf 92918464454791)) (node (lf 57727112241161) (lf 1135039058432458864) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 9150512897748741242926) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 846751500763267080) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 734172510832263184) (lf 120960372670546) (lf 88520417976457)) (node (lf 3288670225) (lf 927820693310603280) (lf 3288670225) (lf 3288670225)) (node (lf 138003407855819) (lf 105012487553032) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 846753699786522636) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 123151745351704) (lf 8120639513) (lf 8120639513)) (node (lf 1990891) (lf 134153237332004) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 828753594659684388) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 11408900138) (lf 2483101701)) (node (lf 6509830161) (lf 1135014320964337722) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 8264979106917989695528) (lf 127008023109831) (lf 127008023109831)) (node (lf 2072817) (lf 16376127604) (lf 2072817) (lf 2072817))) (node (node (lf 11476770955) (lf 3457387) (lf 9002893914660080746552) (lf 11476770955)) (node (lf 127555698237606) (lf 1134986279256260624) (lf 127555698237606) (lf 127555698237606)) (node (lf 16309248211) (lf 1080963973643829302) (lf 16309248211) (lf 16309248211)) (node (lf 16980582645) (lf 103363220307976) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 8855446040869469945872) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321693) (lf 1098953083654496264) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084829) (lf 108861046964236) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8043618171440365453450) (lf 878304193193394216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104750433446281242) (lf 1117024657037197336) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15638241477) (lf 107764957872176) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 11945787428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 11945787440) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 963883583041880142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7181295691) (lf 9298122875837170237480) (lf 7181295691) (lf 7181295691)) (node (lf 16040911055) (lf 8559919828922833928200) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 3408249) (lf 108864268189756) (lf 10537246859)) (node (lf 12684976269) (lf 7600815242275805528080) (lf 12684976269) (lf 12684976269)) (node (lf 1613973) (lf 9298276008120105762874) (lf 1613973) (lf 1613973)) (node (lf 16712130743) (lf 8560199052099731406856) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 100066497314840) (lf 10537312403) (lf 10537312403)) (node (lf 134153036513428) (lf 783718697226534936) (lf 134153036513428) (lf 134153036513428)) (node (lf 778331) (lf 1044940126306500620) (lf 778331) (lf 778331)) (node (lf 16980549821) (lf 7453250299084138692628) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736230924) (lf 878301994572759086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548475) (lf 783712101901647900) (lf 1548475) (lf 1548475)) (node (lf 16040911015) (lf 945860937054306354) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 14093533220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 13288128560) (lf 13356032135)) (node (lf 127005875298439) (lf 1135024766928781398) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241738765) (lf 9150404811357684154414) (lf 6241738765) (lf 6241738765)) (node (lf 7986913395) (lf 990866690986508296) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892722831) (lf 3383707) (lf 134153572876356) (lf 13892722831)) (node (lf 11142328842871013425166) (lf 9297942718657935556624) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 2040023) (lf 9150593984532266614870) (lf 2040023) (lf 2040023)) (node (lf 16712130805) (lf 747674506507878412) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 136352529055768) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 1080959575597105176) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 1044940126843371540) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7748479269057321205780) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 1135002774548742190) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8657510449) (lf 9150422815860589019164) (lf 8657510449) (lf 8657510449)) (node (lf 136905372803303) (lf 945860937725395004) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 11140464678) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 8560199068592405823526) (lf 1204359)) (node (lf 1564823) (lf 927843788759089210) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 8855220874082240544808) (lf 1630279) (lf 1630279)) (node (lf 2056427) (lf 13556768842) (lf 2056427) (lf 2056427))) (node (node (lf 756683911430455428) (lf 3440993) (lf 134152364916786) (lf 756683911430455428)) (node (lf 31338833158153) (lf 702640708586242064) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 8265123225404600696878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 945830694041813000) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170764) (lf 783715955024183312) (lf 134155988795496) (lf 87970662170764)) (node (lf 1466419) (lf 1080943082922901520) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 801715506838388744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 990868890009862156) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 1008913529384468508) (lf 3959644171) (lf 3959644171)) (node (lf 16711622839) (lf 1008919572671741976) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 105014769352746) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 11140382756) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 6936804527508742930474) (lf 4630618117)) (node (lf 15100813457) (lf 119859854393416) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442498) (lf 927833887450136616) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 1044950575089516626) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3441009) (lf 8117459206319666413624) (lf 11476885643)) (node (lf 127555698237576) (lf 6862891436130552741904) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929206034056095482002) (lf 9150593966940080570422) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2040053) (lf 7305793433487435923464) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 12013756563) (lf 12013756563)) (node (lf 16443187379) (lf 9298239956233342550032) (lf 16443187379) (lf 16443187379)) (node (lf 15101305051) (lf 105012756086796) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619388) (lf 120955675049996) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51131384569883) (lf 981877088682983464) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001260109995) (lf 6715371533333206204444) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 778288) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 990893079265738788) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 891813885987192880) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 1080977171206242382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607051) (lf 9298140890235679752232) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 7305577260705321746440) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3506553) (lf 127555966140476) (lf 702640716170477700)) (node (lf 12617859212) (lf 8855193839290336739344) (lf 12617859212) (lf 12617859212)) (node (lf 16443285653) (lf 1080981565829988424) (lf 16443285653) (lf 16443285653)) (node (lf 16577781943) (lf 127552476479496) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 10939334680) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796951) (lf 927833887449874456) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827035) (lf 860280997248581652) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 891794094777827348) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730843) (lf 107214061240366) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 8855220867485170778140) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 882810542673657912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 990907372917112868) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 990902974870536240) (lf 22541666164743)) (node (lf 8486322021408760414342) (lf 1080983770423492698) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 182525104783372) (lf 8264979110216524578862) (lf 182525104783372) (lf 182525104783372)) (node (lf 7986896979) (lf 6789149491433807593480) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706439) (lf 3539327) (lf 8560199086184591867974) (lf 13892706439)) (node (lf 131403384971407) (lf 7896026197850478526480) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 9150666047623862812768) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 945832893064970252) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 878294296783290396) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 927841584031383576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 97862910623780) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 8117450179329202356244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 100066497462326) (lf 270359) (lf 270359)) (node (lf 1441222253529661472) (lf 1116978477548503068) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 132506789388457) (lf 891820491177246788) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 6936804525309719674918) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 103365233573926) (lf 155653)) (node (lf 778263) (lf 981884785264377910) (lf 778263) (lf 778263)) (node (lf 614467) (lf 8855446047466539712540) (lf 614467) (lf 614467)) (node (lf 1080992019110461608) (lf 945863686705791044) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 22541666230281) (lf 3539287) (lf 1044956066809086000) (lf 22541666230281)) (node (lf 22542605918217) (lf 1080987068958376032) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322848423038629232654) (lf 981880382318772270) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 8560036922513145774088) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 13086818339) (lf 8117513257211776352326) (lf 26939175837705)) (node (lf 1071961176664227982) (lf 837748700360425488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 105013293342740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 91268860657676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338296188937) (lf 837759151358033948) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825655849) (lf 1135007169977434136) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 111063492804644) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 115458653700116) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1597579) (lf 3326259) (lf 134151559610406) (lf 1597579)) (node (lf 2214830097) (lf 1008908582051905594) (lf 2214830097) (lf 2214830097)) (node (lf 47833655336967) (lf 7600878305864728363048) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250187) (lf 14094426194) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3162467) (lf 8560136028093227171896) (lf 1812045835)) (node (lf 57727649128457) (lf 79169669234704) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470512453668972421186) (lf 9298167915131978907694) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407239156768868) (lf 8117369107938839773192) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1812111379) (lf 878304191582781456) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 9150512881256066826256) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 909832137216704520) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 7748461250260765179916) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 1117010363385823256) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 11409285162) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 103358119936036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 111062083518506) (lf 10000343173)) (node (lf 417827) (lf 131948912115779) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 1134999473396187176) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 5460866824533992112136) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957195) (lf 3178869) (lf 127555697705016) (lf 1140957195)) (node (lf 10994736881380117200906) (lf 8855139796094808195088) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832787653) (lf 1135009369000837178) (lf 14832787653) (lf 14832787653)) (node (lf 2023543) (lf 108860778528776) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 1134986279256612880) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443220153) (lf 837755296490422296) (lf 16443220153) (lf 16443220153)) (node (lf 139103053766813) (lf 891817738975625228) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599029) (lf 9003056020057410568204) (lf 16980599029) (lf 16980599029))) (node (node (lf 51131384569877) (lf 1080956277062393896) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 8043537106642709839900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798663) (lf 860288695843356722) (lf 7986798663) (lf 7986798663)) (node (lf 3522833) (lf 13153894436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 1044938474622779440) (lf 10134560903)) (node (lf 96218610196615) (lf 981902377450422358) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 9298239969427482083368) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200722992) (lf 747672307484622856) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 5301739535) (lf 3391869) (lf 108864805060676) (lf 5301739535)) (node (lf 26941189316623) (lf 783705504831881232) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104422856248672278) (lf 1080987063388209224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 9003056017858387312648) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910023) (lf 117660831105048) (lf 1677910023) (lf 1677910023)) (node (lf 65424633258007) (lf 1134999473395925016) (lf 65424633258007) (lf 65424633258007)) (node (lf 12987084341976450695200) (lf 882810540257738772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 97866467393556) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 981891932828155950) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 8264961085922410414108) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642281) (lf 945860937456959544) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 765703199339659302) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 1080963977066709046) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 909835989198389318) (lf 1925227) (lf 1925227))) (node (node (lf 79790579942186610048679940) (lf 3473755) (lf 107764085456946) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 1135030264486920288) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717255) (lf 1135002771931070510) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 8560054936911655288840) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035244966473436872712) (lf 136352529055779) (lf 127556905664586) (lf 10035244966473436872712)) (node (lf 3288719377) (lf 8855274904083629555728) (lf 3288719377) (lf 3288719377)) (node (lf 138003542139083) (lf 860264503768612872) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 7305676342096147333132) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428896601853558792) (lf 927831143905607708) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 1080966172666970136) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 115461539381284) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 8117513229723985657876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3522871) (lf 9003056034351061729318) (lf 1089541)) (node (lf 270361) (lf 1116994973108994106) (lf 270361) (lf 270361)) (node (lf 98531217785703672605851654) (lf 9150404808059149271080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974507) (lf 14764728412) (lf 1974507) (lf 1974507))) (node (node (lf 5033517067) (lf 3178857) (lf 7748515317645549535288) (lf 5033517067)) (node (lf 128104447402121) (lf 1008885487810838544) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698602707) (lf 8855274924974350483510) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 101164197019656) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570453523) (lf 963859940119330832) (lf 5570453523) (lf 5570453523)) (node (lf 16308920467) (lf 8855419019271705673744) (lf 16308920467) (lf 16308920467)) (node (lf 6241869853) (lf 990896930509520904) (lf 6241869853) (lf 6241869853)) (node (lf 16846119099) (lf 8560136003903971360780) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 819747502097350696) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 1080987063388209176) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 105015708942384) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 120952453464100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 9003056036550084984874) (lf 13221666949)) (node (lf 1315073083908046852) (lf 138549404860488) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1477237857281687560) (lf 8265105207707556298792) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194287) (lf 7231754255613330292744) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946263557) (lf 3342709) (lf 9003002001051137835064) (lf 1946263557)) (node (lf 12550758539) (lf 6715371526736136437776) (lf 12550758539) (lf 12550758539)) (node (lf 2007261) (lf 9298167921729048674362) (lf 2007261) (lf 2007261)) (node (lf 16712130803) (lf 111059801817096) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243006692703223812) (lf 107213658325016) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134153036562610) (lf 1080949679992307736) (lf 134153036562610) (lf 134153036562610)) (node (lf 16980353181) (lf 14966423564) (lf 16980353181) (lf 16980353181)) (node (lf 17249050845) (lf 1044916484390027284) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736280084) (lf 1134999476013858856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 9297915703657241051164) (lf 8389107771) (lf 8389107771)) (node (lf 15638257863) (lf 909832140035276850) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 13556596772) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 990899676335603760) (lf 13355835527)) (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 7600878309163263246382) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 846751500763168776) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 3506557) (lf 115461874925636) (lf 9731956875)) (node (lf 61026049777679) (lf 8264925050528321617936) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 1135039055815114824) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 81373255860236) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 131952334995480) (lf 5838921751) (lf 5838921751)) (node (lf 11437512781245968597014) (lf 927837185984806936) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15101304993) (lf 9932890132) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 7305757411287486660628) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 1080971124630487086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094107697) (lf 837755297430192156) (lf 4094107697) (lf 4094107697)) (node (lf 108807751488355205487820840) (lf 882810542942093372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473695) (lf 882796790993518630) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 8560181054193896308774) (lf 1335429)) (node (lf 1564827) (lf 1135007172595253302) (lf 1564827) (lf 1564827)) (node (lf 4899512325) (lf 783718698971414568) (lf 4899512325) (lf 4899512325)) (node (lf 7181262891) (lf 1044943978019749958) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454789) (lf 3318163) (lf 115460666966066) (lf 92918464454789)) (node (lf 31339370061861) (lf 1135039060579942512) (lf 31339370061861) (lf 31339370061861)) (node (lf 999912930287337614) (lf 9298086850338686091310) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 878287698908119056) (lf 127557442535506) (lf 720655664502898824)) (node (lf 7583703081) (lf 963849490866438160) (lf 7583703081) (lf 7583703081)) (node (lf 120410684874907) (lf 860280996443275272) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 882782497342357516) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 3959660571) (lf 3959660571)) (node (lf 66524279021593) (lf 131948912115736) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 1004406082137194534) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 846767993437601828) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 990885382684278826) (lf 4630585349)) (node (lf 794657) (lf 113262784528456) (lf 794657) (lf 794657)) (node (lf 118211393151111) (lf 8855274917277769089064) (lf 118211393151111) (lf 118211393151111)) (node (lf 2072805) (lf 16375513183) (lf 2072805) (lf 2072805))) (node (node (lf 13624254603) (lf 3285391) (lf 7453376419664914595896) (lf 13624254603)) (node (lf 127554691580040) (lf 6198808649475800924176) (lf 127554691580040) (lf 127554691580040)) (node (lf 16309182611) (lf 1116992771199664182) (lf 16309182611) (lf 16309182611)) (node (lf 16980582645) (lf 8117414143935113560072) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 14161191059) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9150593946049359642640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 860268902083624972) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084797) (lf 111060070252556) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 107213658587176) (lf 1286173) (lf 1286173)) (node (lf 11585104750433446215706) (lf 1135039055815114776) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 2007269) (lf 108864469516336) (lf 2007269) (lf 2007269)) (node (lf 3260681) (lf 846777889042399268) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1044932977064558640) (lf 2617319431)) (node (lf 1315106069256880132) (lf 981897981551394894) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302214667) (lf 8265123222106065813544) (lf 5302214667) (lf 5302214667)) (node (lf 16040911023) (lf 9002641686692668473352) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 3424633) (lf 8117459208518689669180) (lf 9731940485)) (node (lf 1548459) (lf 7895963147455695224848) (lf 1548459) (lf 1548459)) (node (lf 2007189) (lf 1080977167783411784) (lf 2007189) (lf 2007189)) (node (lf 16577880279) (lf 9002920909869565952008) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 107214597963800) (lf 10537312403) (lf 10537312403)) (node (lf 134153036562580) (lf 819747494782369816) (lf 134153036562580) (lf 134153036562580)) (node (lf 778327) (lf 1098983321835044876) (lf 778327) (lf 778327)) (node (lf 16980353213) (lf 8117333085738890510356) (lf 16980353213) (lf 16980353213))) (node (node (lf 86322065875085) (lf 837765199141748782) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 7600842270470639566876) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 990896933328093234) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 14764703780) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 990900775847247920) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 1008926174237950042) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241689613) (lf 9297978763947629002798) (lf 6241689613) (lf 6241689613)) (node (lf 8255348851) (lf 1044909887320260616) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222795) (lf 3408255) (lf 9003056050843736145988) (lf 11745222795)) (node (lf 11142328842320922066958) (lf 6863008529720864587792) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16711950551) (lf 8855446081551400173658) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 76969035464716) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 138549404860440) (lf 14429642887) (lf 14429642887)) (node (lf 100617327796375) (lf 1116988373152940056) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 1098983322371915796) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 8117414150532183326740) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 1135014320159031342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441184869865881632) (lf 981870486714122268) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 132506789404841) (lf 990896933999181884) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 1044926379994775590) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 9002920926362240368678) (lf 1335431)) (node (lf 1564815) (lf 927848738104918074) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 9150368779262130241576) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925323) (lf 14966931530) (lf 1925323) (lf 1925323))) (node (node (lf 92368171745412) (lf 3473761) (lf 8117513246216660074546) (lf 92368171745412)) (node (lf 57728185999397) (lf 756683904919994384) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 8855419035764380090414) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 990866690986606600) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662170760) (lf 878297594512916496) (lf 8560280157574954451026) (lf 87970662170760)) (node (lf 11289668611578869858322) (lf 1116971880478736400) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675162) (lf 860288693024784392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1098955282677366796) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107127819) (lf 1080953531236483100) (lf 6107127819) (lf 6107127819)) (node (lf 136901614297257) (lf 1080977167783411736) (lf 136901614297257) (lf 136901614297257)) (node (lf 1597603) (lf 860290894329774122) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 990883183660941348) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 101166478721066) (lf 2483200005)) (node (lf 123156108116112) (lf 123156241842248) (lf 123156108116112) (lf 123156108116112)) (node (lf 963883583311200390) (lf 981877083783888936) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3457393) (lf 9002902921859335503928) (lf 13624369291)) (node (lf 1400875) (lf 702640711539064848) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 9150666024534118629430) (lf 1810643) (lf 1810643)) (node (lf 16980549861) (lf 7453367386077380771848) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 1116982327450206224) (lf 14161240211) (lf 14161240211)) (node (lf 12685041813) (lf 9298275985030361579536) (lf 12685041813) (lf 12685041813)) (node (lf 139103322218715) (lf 860285394758287372) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 127552744914956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143888187405) (lf 981891932425502760) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001260109979) (lf 6862945485923151052828) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 115461539381296) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 1044936275599491108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 12348489776) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 1080977173353726030) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385788735498) (lf 8855446054063609479208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913457) (lf 7453151213295266594824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 3539321) (lf 8560280145480326545468) (lf 1171471)) (node (lf 1433647) (lf 9150341744470226436112) (lf 1433647) (lf 1433647)) (node (lf 1098999269451923604) (lf 1117010363385823304) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577650871) (lf 134149546344456) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286293) (lf 13086818328) (lf 1286293) (lf 1286293)) (node (lf 65424767508531) (lf 981877083783626776) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827031) (lf 105013292957716) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 909808493555744788) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 927837191689322542) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 9150368772665060474908) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 891817741928415288) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 1044950569250865188) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852209159) (lf 3408215) (lf 14093533232) (lf 40133852209159)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 8855274920576303972398) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 6936723444023752441864) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 89619861889040) (lf 115462009143366) (lf 13892968591)) (node (lf 131403384938639) (lf 8264961079325340647440) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278219) (lf 9298240000213807661152) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 990868890009763852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759301653) (lf 783715955829489692) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 981884780365135896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 105015708942372) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 108861583835156) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 107214598111286) (lf 270351) (lf 270351)) (node (lf 1441222253261226016) (lf 1134992876326420508) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 136904835899561) (lf 909834889686761540) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 7231952430489609371686) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 8117414160427787976742) (lf 286725)) (node (lf 10551960966120767406094) (lf 981891933365026870) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 680003) (lf 9150593952646429409308) (lf 680003) (lf 680003)) (node (lf 1117020816129425576) (lf 990899682979577924) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 40133852274697) (lf 3359067) (lf 1099005860212703280) (lf 40133852274697)) (node (lf 57727112241189) (lf 1117015863829921888) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339945998) (lf 1008901980485648430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 9002758780282980319240) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 113262784528419) (lf 9003002008747719229510) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 7600896307069098344464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 12818571312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 8560036924712169029644) (lf 16712114361) (lf 16712114361))) (node (node (lf 84626873552489231146975240) (lf 878304192388087836) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 102259413696536) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 1564708) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 120956211920916) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3359031) (lf 8560235097389424853030) (lf 1335443)) (node (lf 270365) (lf 1008913531397734458) (lf 270365) (lf 270365)) (node (lf 56630687883271) (lf 7896026211044618059816) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 14093639762) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3260771) (lf 7305793459875714990136) (lf 2885787659)) (node (lf 57728185999369) (lf 927820693310210064) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470404365078690807826) (lf 9150666020136072118318) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028083) (lf 6936804508817045258248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 107212047974416) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 9298086833846011674640) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057755) (lf 12818907144) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 8117396131735627300876) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 14698127515) (lf 14698127515)) (node (lf 33539064422427) (lf 1008926169741606936) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258149) (lf 990896932791222314) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 107756703318052) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 120957688315946) (lf 13221568645)) (node (lf 1368227) (lf 131954482479176) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 7896134297435675148328) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 630578717038575624) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946263563) (lf 3195253) (lf 134152767569976) (lf 1946263563)) (node (lf 12550791339) (lf 9150287701274697891856) (lf 12550791339) (lf 12550791339)) (node (lf 16443482323) (lf 9150566947541339553850) (lf 16443482323) (lf 16443482323)) (node (lf 8121147479) (lf 7748524298456525225992) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496389) (lf 1135014318145765392) (lf 15944596496389) (lf 15944596496389)) (node (lf 16443187349) (lf 85766739034136) (lf 16443187349) (lf 16443187349)) (node (lf 16980386013) (lf 909832137485139980) (lf 16980386013) (lf 16980386013)) (node (lf 16980599005) (lf 9932406804) (lf 16980599005) (lf 16980599005))) (node (node (lf 51131384569869) (lf 1080971124227833896) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 8264898035527627112476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 860290894866645042) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 1044942872669356068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 891820483057057840) (lf 11208302727)) (node (lf 127005338443943) (lf 981902379597906006) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 9298275998224501112872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323209264) (lf 765686706262540296) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 3154239499) (lf 3416479) (lf 7748524331441874059332) (lf 3154239499)) (node (lf 61026184060967) (lf 7600842263873569800208) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248573974) (lf 1117015860944044104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 666609713080860684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 119859854393368) (lf 3691192343) (lf 3691192343)) (node (lf 65424633159703) (lf 819750793317302296) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084341976450695200) (lf 891817739512496148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8117369114535909539860) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 1008901984982138926) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 8855256896282189807644) (lf 1564859) (lf 1564859)) (node (lf 62129453998121) (lf 990896933730746424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 801731996492890150) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 8560172046994641551398) (lf 1106053)) (node (lf 1564833) (lf 1080971125167358006) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 13289119814) (lf 7449960523) (lf 7449960523))) (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 7748515314347014651954) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 1117024659922944112) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 7896134300734210031662) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 9002776794681489833992) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035244966473436856328) (lf 89619861536784) (lf 134153975529546) (lf 10035244966473436856328)) (node (lf 7583703087) (lf 9150422809263519252496) (lf 7583703087) (lf 7583703087)) (node (lf 121510733373595) (lf 860268901815189512) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 8560054939110678544396) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428900450345598984) (lf 927848736091652124) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825541145) (lf 1116994970222805016) (lf 3825541145) (lf 3825541145)) (node (lf 1892547) (lf 120959097602084) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 8560280123490093989908) (lf 1056881) (lf 1056881)))) (node (node (node (lf 872488965) (lf 3277113) (lf 846770192460939306) (lf 872488965)) (node (lf 6509830169) (lf 1116999922454822970) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 9297978760649094119464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2072811) (lf 14967079004) (lf 2072811) (lf 2072811))) (node (node (lf 9597722763) (lf 3211625) (lf 8117450199120411656248) (lf 9597722763)) (node (lf 128105521160329) (lf 1080943082922508304) (lf 128105521160329) (lf 128105521160329)) (node (lf 16309215443) (lf 963870381587365942) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 8117396129536604045320) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 9150566924451595370512) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1044940126038065160) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 9002857861673805905932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 878301994170105896) (lf 14698111115) (lf 14698111115)) (node (lf 11584825526706189451290) (lf 1117015860944044056) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1908965) (lf 105015977410608) (lf 1908965) (lf 1908965)) (node (lf 3482023) (lf 127550328537124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 882786900221427845) (lf 3293509) (lf 846774590507466800) (lf 882786900221427845)) (node (lf 1315106069458231330) (lf 138551552344136) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663051) (lf 8855401018067335692328) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 76974940848136) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 107764756545596) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 6862945479326081286160) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810581) (lf 9150666026733141884986) (lf 1810581) (lf 1810581)) (node (lf 16712130791) (lf 7748542312855034740744) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 95668450738200) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1098981675520901268) (lf 1116978477548142616) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1135030266232520860) (lf 945860934504169484) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050813) (lf 747678905225494548) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127663781805736280076) (lf 1135014319756378152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 6715398554930970476572) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 12819251250) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 990902974870536228) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 1044942872669356080) (lf 11208417415)) (node (lf 127005875364007) (lf 1117010368419266646) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241738821) (lf 8264961095818015064110) (lf 6241738821) (lf 6241738821)) (node (lf 140753663541480) (lf 909801896485879816) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 3539325) (lf 120959433146436) (lf 9731956871)) (node (lf 11142049619144025096206) (lf 8855220860888101011472) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 9076798001593970114710) (lf 1135043453861691464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 8117234002149041668108) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 131954482479128) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 981880382318559256) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248821409) (lf 14966489108) (lf 17248821409) (lf 17248821409)) (node (lf 2056431) (lf 7453331363877431509012) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1116988376039227438) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8657543217) (lf 8264979100320919928860) (lf 8657543217) (lf 8657543217)) (node (lf 108807456308923179341512744) (lf 891817742196850748) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490079) (lf 891803990382477350) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 111061815083046) (lf 1597573)) (node (lf 1826971) (lf 1135014320695902262) (lf 1826971) (lf 1826971)) (node (lf 11953940559313576148996) (lf 7895990182247599030312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13355992209000575352874) (lf 1098987173548294214) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 756683911430455428) (lf 3375457) (lf 120958225186866) (lf 756683911430455428)) (node (lf 26940786647049) (lf 1135043456478969976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998050958) (lf 8855401021365870575662) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 891787497708060680) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 756694357259911184) (lf 127558113624156) (lf 720655664502898824)) (node (lf 7583703057) (lf 981863889644355600) (lf 7583703057) (lf 7583703057)) (node (lf 138003407790235) (lf 105012487651336) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 909804095509233676) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 6107144219) (lf 6107144219)) (node (lf 11511308765289750265880) (lf 136347495497752) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925283) (lf 12819152934) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 882796790993436708) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1098971775351783466) (lf 1409392645)) (node (lf 10805813393) (lf 117658683621448) (lf 10805813393) (lf 10805813393)) (node (lf 127007486173319) (lf 9150422822457658785832) (lf 127007486173319) (lf 127007486173319)) (node (lf 138554573144292) (lf 16376389748) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 11476787339) (lf 3375473) (lf 108863999754296) (lf 11476787339)) (node (lf 1044936279962468488) (lf 6420169578360718196752) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 8265069186607118663734) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 8560136001704948105224) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 12013723795) (lf 12013723795)) (node (lf 12685090995) (lf 9298167898639304491024) (lf 12685090995) (lf 12685090995)) (node (lf 8389369885) (lf 105012755988492) (lf 8389369885) (lf 8389369885)) (node (lf 68727329235005) (lf 8117477196528920117260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944730714125) (lf 927848736896958504) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393267) (lf 1135043453861691416) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876165) (lf 111063492804656) (lf 1876165) (lf 1876165)) (node (lf 3293449) (lf 882806686598234148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 846777889042399280) (lf 4764803079)) (node (lf 1368103) (lf 1008919577168183374) (lf 1368103) (lf 1368103)) (node (lf 7181393995) (lf 8855419032465845207080) (lf 7181393995) (lf 7181393995)) (node (lf 16040714415) (lf 666607514057605128) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 3449251) (lf 111063291478076) (lf 10537279629)) (node (lf 1400973) (lf 8043537100045640073232) (lf 1400973) (lf 1400973)) (node (lf 16443482309) (lf 1117005965339246664) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 115457848393736) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220755) (lf 102265520603160) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 837761893560287256) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 105013292859412) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 828743699055116308) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230805) (lf 878304193596047406) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 7895990175650529263644) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 1044940128856637490) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 15570108452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3293523) (lf 1044943972181000240) (lf 1122313)) (node (lf 8486322024707362447522) (lf 1008926176385433690) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 182525104832580) (lf 837765193034842158) (lf 182525104832580) (lf 182525104832580)) (node (lf 7852679251) (lf 1098953083654012936) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 3441023) (lf 111063962566726) (lf 13892706443)) (node (lf 96218744414351) (lf 819734301850910736) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040033) (lf 9298167939321234718810) (lf 2040033) (lf 2040033)) (node (lf 16712130793) (lf 828739301008506892) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 138551552344088) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 1135002771930857496) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 12818186276) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 107762072190996) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615890572) (lf 837769597188259894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1441222253529727024) (lf 1008892084880998428) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 136904835915945) (lf 1044940129527726140) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 1098969576328527910) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 115459861659686) (lf 1597575)) (node (lf 8191210140627507527822) (lf 963872585778118714) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630151028807) (lf 9297942731852075089960) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925291) (lf 990902981514461258) (lf 1925291) (lf 1925291))) (node (node (lf 92368641532038) (lf 3490145) (lf 7231970454783723536440) (lf 92368641532038)) (node (lf 57727112224777) (lf 783705503086870544) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 9150566940944269787182) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407239156768882) (lf 1044909887320358920) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 87970662154376) (lf 819744752043212816) (lf 9003056058540317540434) (lf 87970662154376)) (node (lf 11289920813158002606098) (lf 1134986279256653840) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 860290892048072712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 6789203536828359393292) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 1117005965339246616) (lf 16711622825) (lf 16711622825)) (node (lf 8929278100447367282850) (lf 882810541734133802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563659344281824) (lf 1044926379994693668) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 103365502009386) (lf 4630683653)) (node (lf 303139) (lf 123158389325896) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 1008898681950765096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960527) (lf 1044956072647655516) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624500363) (lf 3482023) (lf 111063023042616) (lf 13624500363)) (node (lf 10994520702000933650442) (lf 7600761199080276983824) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728709) (lf 9298239977124063477814) (lf 1728709) (lf 1728709)) (node (lf 16980549861) (lf 107761266884616) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 1116999919636250640) (lf 14161436819) (lf 14161436819)) (node (lf 16443220147) (lf 756690501989793816) (lf 16443220147) (lf 16443220147)) (node (lf 123709890977949) (lf 860288693293219852) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227422780) (lf 134149814779916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537319477269) (lf 1008898686447255592) (lf 33537319477269) (lf 33537319477269)) (node (lf 7010609527555859234970) (lf 756690504137375772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 120959097602096) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 12616957988) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3457353) (lf 1044936275599491120) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 1117005970372755534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 9150593959243499175976) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 81372987424776) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 3187075) (lf 9003002003250161090620) (lf 1140973579)) (node (lf 26941189349415) (lf 9297915697060171284496) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 1008926169741606984) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 8117513223126915891208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220741) (lf 113260637044760) (lf 1220741) (lf 1220741)) (node (lf 65424767508519) (lf 1008898681950502936) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827023) (lf 860285395295158292) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 9932505108) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 927848737299611694) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548445) (lf 9297942725255005323292) (lf 1548445) (lf 1548445)) (node (lf 66528037642343) (lf 909832140437930040) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 1044956066809085988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 14764703792) (lf 13745036271621)) (node (lf 1384489) (lf 1135026963804553306) (lf 1384489) (lf 1384489)) (node (lf 61028197556295) (lf 9150422825756193669166) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332435) (lf 7231871349203642138632) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187857) (lf 107212852977692) (lf 120959567364166) (lf 1187857)) (node (lf 855780147877691534) (lf 8855256889685120040976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626072694859) (lf 9298276029010826690656) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 1044912086343516172) (lf 17249018101) (lf 17249018101))) (node (node (lf 31337759301641) (lf 878297595318222876) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 1008906378532012056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 105015977410596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 7748524305053594992660) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 927848737836482614) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 8265123215508996046876) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 13154902084) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 7305739406784581795878) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 8560136018197622521894) (lf 155655)) (node (lf 1319067) (lf 1008906383028650038) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465768) (lf 1044942878508122180) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 40134926016521) (lf 3391835) (lf 101167015591986) (lf 40134926016521)) (node (lf 31339370061863) (lf 1117015865977405536) (lf 31339370061863) (lf 31339370061863)) (node (lf 12322920488879339913230) (lf 1080959575597318190) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 93467615510536) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035244958226898321416) (lf 123158389325859) (lf 115462277578826) (lf 10035244958226898321416)) (node (lf 3288719401) (lf 7896044212248988041232) (lf 3288719401) (lf 3288719401)) (node (lf 121510733439179) (lf 105015709261880) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 9002758782482003574796) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330320810210796666888) (lf 89620667236380) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639543) (lf 981886979388424216) (lf 8120639543) (lf 8120639543)) (node (lf 1876131) (lf 778276) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 127553281785876) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3424567) (lf 9002956955159259398182) (lf 1597587)) (node (lf 6509830173) (lf 1080966176089964602) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 8264961092519480180776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 14966997074) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3309923) (lf 7453367412465659838520) (lf 5033271307)) (node (lf 101716168335497) (lf 963849490866044944) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512451469747699730) (lf 9298239972726016966702) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 7231952413996934955016) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 8855401004873196158992) (lf 12550824083) (lf 12550824083)) (node (lf 53332555816989) (lf 9127583752) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 9002839847275296391180) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 783718705078321192) (lf 12550627475) (lf 12550627475)) (node (lf 67624059232299) (lf 1117012562409111576) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564549) (lf 1044940128319766570) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 111055640854564) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 127554758180906) (lf 10000375941)) (node (lf 1400995) (lf 136350381572168) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 8265069178910537269288) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 6124949611188743929864) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957189) (lf 3277173) (lf 8117513249515194957880) (lf 1140957189)) (node (lf 11745452171) (lf 9297861653864642740240) (lf 11745452171) (lf 11745452171)) (node (lf 16443400341) (lf 8855446063959214129210) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 8117459179931387346952) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 89620666875928) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443220117) (lf 981870486713761816) (lf 16443220117) (lf 16443220117)) (node (lf 15101304989) (lf 12818939916) (lf 15101304989) (lf 15101304989)) (node (lf 16980598973) (lf 945837291111481364) (lf 16980598973) (lf 16980598973))) (node (node (lf 85835946946058649289785356) (lf 1116985077504344104) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 8855193845887406506012) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 882810542271004722) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 13288128548) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 909834881834975280) (lf 13355786375)) (node (lf 100616656707719) (lf 1008923975214694486) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 6863008546213539004462) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200673840) (lf 74770012209160) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 3154239495) (lf 3441021) (lf 111063828348996) (lf 3154239495)) (node (lf 25841409253391) (lf 7895990169053459496976) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134471) (lf 1135030259721961544) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 666609713886167052) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 123156241842200) (lf 5838675991) (lf 5838675991)) (node (lf 11437233557518980268054) (lf 837765192095219736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1585337444088922144) (lf 909832138022010900) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 7231952420594004721684) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 1008913530592428078) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 9150404801462079504412) (lf 1564855) (lf 1564855)) (node (lf 66527500509225) (lf 1044940129259290680) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 828753594659766310) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 9002893904764476096550) (lf 1138821)) (node (lf 1269911) (lf 1116992774085738550) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 6715398561528040243240) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 13288333382) (lf 7449960491) (lf 7449960491))) (node (node (lf 79791760605869319544422404) (lf 3539291) (lf 108863597101106) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 1117024662070427760) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 8265069182209072152622) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 828737101985349640) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 107212047581200) (lf 9003056054142271029322) (lf 79724190736521)) (node (lf 62125695688721) (lf 9297996761853464100880) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139035) (lf 666607518017028104) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 9002776796880513089548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345582600) (lf 963859940924637212) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639529) (lf 1135009369000722456) (lf 8120639529) (lf 8120639529)) (node (lf 1892515) (lf 127556167467044) (lf 1892515) (lf 1892515)) (node (lf 1056865) (lf 91262686642212) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 909820588183650346) (lf 1409359877)) (node (lf 270353) (lf 1135009371618508858) (lf 270353) (lf 270353)) (node (lf 98531217821735768159698950) (lf 837761894499958824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974501) (lf 15570108511) (lf 1974501) (lf 1974501))) (node (node (lf 10403029131) (lf 3342697) (lf 8560172056890246201400) (lf 10403029131)) (node (lf 101166412513416) (lf 1116971880478343184) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430134419) (lf 1008906378532159542) (lf 14430134419) (lf 14430134419)) (node (lf 2007283) (lf 8560117987306438590472) (lf 2007283) (lf 2007283))) (node (node (lf 10403094675) (lf 981874338628845584) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 9298140877041540218896) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389402717) (lf 1098983321566609416) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 107761535320076) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 837761900606865448) (lf 14698373275) (lf 14698373275)) (node (lf 11585104750433446281258) (lf 1135030259721961496) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16443580645) (lf 103360468844592) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 134148203610148) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3342661) (lf 882803388063301680) (lf 1105927)) (node (lf 10773348921001831055364) (lf 963883580894396494) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107553867) (lf 9150548923247225389096) (lf 6107553867) (lf 6107553867)) (node (lf 16040943791) (lf 8117197971152999383048) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940491) (lf 3375481) (lf 8117450201319434911804) (lf 9731940491)) (node (lf 8633913991695749628042) (lf 756683907067609104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2007237) (lf 9298239979323086733370) (lf 2007237) (lf 2007237)) (node (lf 16712130775) (lf 8117477194329896861704) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243008891927830532) (lf 107214061027352) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 134152768077972) (lf 1134992876326060056) (lf 134152768077972) (lf 134152768077972)) (node (lf 794719) (lf 990896930777956364) (lf 794719) (lf 794719)) (node (lf 16980549853) (lf 7453232284685629177876) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663780156267462668) (lf 819750800632234030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 6862972507520915324956) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 11946156082) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 1044946171204288548) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 1098986069003108400) (lf 13355901063)) (node (lf 127005338427527) (lf 1135024764781297750) (lf 127005338427527) (lf 127005338427527)) (node (lf 5033730061) (lf 8855256906177794457646) (lf 5033730061) (lf 5033730061)) (node (lf 1990771) (lf 9127100424) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 3359103) (lf 127556503011396) (lf 11745239183)) (node (lf 11142328842871013457934) (lf 9150368766067990708240) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1843415) (lf 9150593980134220103758) (lf 1843415) (lf 1843415)) (node (lf 136905775554793) (lf 8559955859918876213260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 136350381572120) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 1008901980485435416) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564941984) (lf 945860935041040404) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 103364025614356) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 1116999921649516590) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825606689) (lf 8855274910680699322396) (lf 3825606689) (lf 3825606689)) (node (lf 108807751456828358694338600) (lf 12617244732) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522847) (lf 909818389160394790) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 7748542329347709157414) (lf 1138823)) (node (lf 1237135) (lf 107214866546746) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 8264925063722461151272) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958123) (lf 13557555274) (lf 1958123) (lf 1958123))) (node (node (lf 79174032212100) (lf 3408225) (lf 127555295051826) (lf 79174032212100)) (node (lf 57727649128485) (lf 1135043458626453624) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998018190) (lf 9150548926545760272430) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 9127198728) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79724123619464) (lf 878294295977984016) (lf 134155183489116) (lf 79724123619464)) (node (lf 11216124826914795094032) (lf 1008885487811231760) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956933029675210) (lf 860285394489851912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 9395634188) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127827) (lf 1008895937198424092) (lf 6107127827) (lf 6107127827)) (node (lf 12416639145) (lf 138546787188760) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 11140849702) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 909818389160312868) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 6936777505910978658346) (lf 2483134469)) (node (lf 15100813469) (lf 117660831105096) (lf 15100813469) (lf 15100813469)) (node (lf 127008023044231) (lf 9297996775047603634216) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 990907379560972370) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3408241) (lf 7748524324844804292664) (lf 13624270987)) (node (lf 1044936279962468488) (lf 6715317483540607893520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 8855446061760190873654) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114405) (lf 9002857859474782650376) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 14161207443) (lf 14161207443)) (node (lf 12416606357) (lf 9150666003643397701648) (lf 12416606357) (lf 12416606357)) (node (lf 12839492374438441861148) (lf 860280996711710732) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619420) (lf 115458116829196) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 33537051025429) (lf 963877533915988008) (lf 33537051025429) (lf 33537051025429)) (node (lf 102816351084699) (lf 6420223628153316507676) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 1564720) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 12348489764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 882806686598234160) (lf 2617368583)) (node (lf 30239724216359) (lf 1008919579315667022) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107521035) (lf 9150566937645734903848) (lf 6107521035) (lf 6107521035)) (node (lf 8855513644349823500462) (lf 666607514862911496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3473785) (lf 120958896275516) (lf 10537246853)) (node (lf 1548429) (lf 8264898028930557345808) (lf 1548429) (lf 1548429)) (node (lf 16443482261) (lf 1008923970718318664) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 120955406614536) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 107214866432024) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796967) (lf 92363808899096) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 747678908379611156) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 846758097833033748) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230797) (lf 95668450951214) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 8264925057125391384604) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 860290895269298232) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 16375513124) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 13556596784) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 1080983768276009050) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 182525104832524) (lf 7896044228741662457902) (lf 182525104832524) (lf 182525104832524)) (node (lf 7852679219) (lf 747672308155727880) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 3506559) (lf 8117477228414757322822) (lf 11745222791)) (node (lf 131403384971431) (lf 7600878292670588829712) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644833494) (lf 9298276025712291807322) (lf 16644833494) (lf 16644833494)) (node (lf 136905775456441) (lf 9395535884) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870385950048390) (lf 756694358065217564) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 100060390408216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 105015306240036) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 878304194132918326) (lf 270363) (lf 270363)) (node (lf 1441222253529727008) (lf 1080949679992668188) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 136905372803301) (lf 1098983325056270396) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 6936777503711955402790) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3277107) (lf 120957419880486) (lf 1204363)) (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 43435608825863) (lf 6863008542915004121128) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943819) (lf 1044946177043005514) (lf 16040943819) (lf 16040943819))) (node (node (lf 92368641532036) (lf 3514795) (lf 7305757431078695960632) (lf 92368641532036)) (node (lf 31339370061833) (lf 819734300642705424) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618214931) (lf 8855446057362144362542) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675405039932162148) (lf 1098953083654111240) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1204243) (lf 878301992559493136) (lf 9003056064037875679324) (lf 1204243)) (node (lf 11289920815357025861650) (lf 8043708236831480463376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 882810539452432392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 6936804511016068513804) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1116982328255512604) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 1135020364117164056) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876069) (lf 909832139498405930) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 11408850980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 107763548586026) (lf 4630814725)) (node (lf 319523) (lf 131948912115747) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 1080956277062434856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960495) (lf 1098999268176199772) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 115461069619256) (lf 7453250302387237781643)) (node (lf 10994736881380318601250) (lf 7895909104260166680592) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 2007251) (lf 1008908577555415098) (lf 2007251) (lf 2007251)) (node (lf 2072821) (lf 8117450172732132589576) (lf 2072821) (lf 2072821))) (node (node (lf 7748434236364146507923) (lf 1134986279256350736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 783712100156669976) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 860290892316508172) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675216444) (lf 8560280119092047478796) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537050976269) (lf 1008913530189774888) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 7600815248872875294748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 127556167467056) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 990895278289027108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 12616958000) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1135020366734786638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 9298167911833444024360) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323209264) (lf 8117233999950018412552) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1140973575) (lf 3219847) (lf 9003056046445689634876) (lf 1140973575)) (node (lf 26941189349391) (lf 6715398548333900709904) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003847) (lf 1080983764853276744) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 8560280116893024223240) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 113262784528408) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 1080956277062172696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 860288693830090772) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 990873288056373268) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 963877534318641198) (lf 121506840682637) (lf 121506840682637)) (node (lf 2072765) (lf 819740898920677404) (lf 2072765) (lf 2072765)) (node (lf 66527500738633) (lf 12819300408) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473693) (lf 1098999263142838308) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666164741) (lf 3473751) (lf 15570108464) (lf 22541666164741)) (node (lf 26940786663461) (lf 1135026965952036954) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435743043599) (lf 9297996778346138517550) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 91268592222216) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175854093) (lf 107214597963811) (lf 127556637229126) (lf 26939175854093)) (node (lf 1071961176664260774) (lf 9150404794865009737744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626072629275) (lf 9298276037806919712880) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283577) (lf 747674507178983436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 18143619751945) (lf 819744752848519196) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 1080963973643681816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 107764957872164) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8117459186528457113620) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 963870386754863158) (lf 221199) (lf 221199)) (node (lf 565315) (lf 8855419025868775440412) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 13154115652) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211559) (lf 101166210285606) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p40352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c8da51bb8d2246ea8d0c40b2341469e20591a6a31710048c54417880e105a8cfc559233d45761f4915ca40b01248a2412f87ca04ba17fc3e905fd0c161f483048933157424c45178ab2145a235c40b08d51196205846488c7102c23144938aba124a248c55d0921125e2ae849686f30f9c1bc437d87ce0df21bfc3e706fd0f161f283c4877f0f941df43bd87ca0ef213cc24504f109d6122827484f7091413d44b9881a12e2139c24504e510fe204843e89db156c276437787ce0dda1bdc3e706f50cce1248332859f091c16744418812110221ec409087910e620484388877102421d44678816119a234c40b08d1147e2ac851e8a37156428d45198ab2146228ec5590a3915be2ab856e8b37166c902517987ce45e2929c049228d454e1229152a4a3192c336524f823601a413b524d8312492e44c87d191aa1f42180c27304f21744180524985fa03dc07780948fcf1f9c1025247807a1052440c89f1101209e46a8826a48b01a410e5243858a0ef2920c69f247f105442688c8a47b1f2c464523b80d248d413b52398baa173438742fb8ef20bec10e523784921c8438d8332a46b03dc0798028882b0ffc20a52338b1a007413b52318a9e1e3c2b1522f9ebe41840df8f18a3eb47d45ab922d870a30828fac38d23e948ae38f85430ea948a61f480ef22b9489e11283c9244b064c0e5522381d60872910c5ad0c09487e11388a103961f8e42287e2a41708cc905521d8e420efa2b3c54f0acd486e2e68604a433191c322859ca42f067c01452159132234e46a88d296a70e3c1c8838716a5484e1c783911295480e06a81f2a403480c9005209a4122682908c0c9155d483e1e48b8ca41b27241c68970a417153c3c7856323360fe2904c3c91459481e20586270b3948162c6801d04f10f061f283c0a4070e341c28c2aa4032e041c18b60a3ff005400e8094a3fb019413c51fb8baa17443bc51f9858a0efa18ec243063947de39083c0a3eb0e0c5bb47b591261ed28f9c9b5071a257a8f8c6170b3947be021809aa3db0df40b8809aa3d710242e5843c90bf09142e68274901f217c40751e981c20bc21e1c3e50785479e1f28721078547960d181f0a3c708d406a811886070fa418151e18b4617ba15ec241014a0af28efc2ff23bb194c327859ca3b7090405282c2a3b311242d18414a3af32241858b1aa3ab0f943428687077d474e12080ab05852136449884ca3a3049c01d9173232345ac0a547cb91261f2a3e6c8370f9922762c4858b0e591f6e3c783c9044a067444a8897113a23c4472889f105e1f6c42091910396448418c814107020d3289bc5d7226d473e2d685cd0e3947363c5863b0f5922de3bf87130a521cf433188e311ca22da8e5c0ef023147263c183f6a38f0354068912500d200a28e2c8050fe1470e38e87910ef1470611c91aa8def1bdc3848778903302ac160411d91ba206208bc11d0416045a8dfc0f1022946f62ce86a50c6946ee09e84b8a3731ec442451b7805244f4197837aa36b02cc23251b391e2203a8d8c20d043604522b2c54f0aca07248d7c897235b23943ed471d8e3a1c6c2ce51ab81de046a8d4cfa91fe20a0c74b4277848a09da8d3c0b308cd44de1229136a34b188c233846300421c8c2ce51a3832a141224ac55d01f612528d0c0b308d1467e39184b10a3546760778116a33721048ccc89f1139465e1c1919584660fea8c9c047025a00a28c8c719033a0ec28c7c3e50e5219143bc44178096105a0fac6b10ea907ce0f9820703e94636092814c84a31694128518b8b8a017c21651898172163c2c68589059e069c0145187849e461604688df8fe61ec646f87b0a30721e447887cea3031e84423517f852e093a129c23d006e094a8bec1b3029945ee11e82528f531ea446386a0a2f31b6c0ba837aa2ef19ac3348778a2eb049c0a651738b52094a8b8c227040a158c3f288f1112945be2028675024e12a28b6c14d22d71fdc3e4c8b30f9145a637786fb0ef1459e397862d0d3619bc2ce516582ce1b140c691638dd645863ea889f11b1457e105820906061dc41be515d8c960c0a8adc1650d8e0dac3759159904a23c4467409f8e3e146a04ec09f001a02728abc5ff22ab1bd43838778a2a3102c8a851538b9a0aa41b8806d04f1454631380bd08cd04be39483be825b04bc096821c892b195424a514f87d20c028a6c55d0caa1262892c1d303b6034410e812d048a036401481d303b644928a5c55d0929215e449885690bf23c445a485191ba217a3d0c7a110a1214e002800310a5201646e880490e71ea443948ad8b7a10aa3d2c7a51159214e1d18677063d207e3d4881e90371e9442947ff8ffe237c40d514991be1ffa8a3c4070b62105a17ec3e905f9201e3ff88df100d1ff646e87fca28b101c20b5143903a20264668808a28316fc2f7513f91361efe45e87be82e705bc0b98028a27b05c40b68028a2770384185810aa27316b4336513780e209e289ac82f11e223823d6c89b0f5a22ec33151338122024c01451318412083c0f8512f848a00742c6827aa25b082c10881f0849f08f4127432d848a162c196827aa25344a44f5830b127144ae186831515c144a618683151235449e034912580da0872891c30d062a2bba772d123224a00b40188ee4a24b448c72a80371c85448e017803500763912890c23307ed) (ReplayFast.packedGroup 6 0x57c18c837aa6af098417f82fd0ee2085c1be5355858a499607d9264a6a708dc98252d9a5b20fea993c3e5264d4d4602191ed00514d3e9209256a69b084408d534b8fa220f41fd5349834a14f40f85347835e0f029a2c87d11314d0e76c8e6f050a39fa9a0c887112d4cfe1fc933d839a1f8442052e5a5ca10528ecc63901c6476294ec79525394cee3b692b4a67321e444a8566a66f44cc0cf812d03d54cd616291e6a66705040c4533185764c1e0c993068343067c0d08028a60f0f34983532f82ca0632432c88710c9492e45a8662a42f068c8f351258ace492c0c74f1981a2035c1f4915d224a098c90b81ee9e273c64789846d1e294cb63698778a657113c994c64309094c9e39283c10d171a2c3bc53258c860bba986c5ef20f31e943f9506b83464c32833d06b08e611c4833506ba0d611bc83c53238c4a0b3a990c72907854c7e3cf931d8fe245ea98dc0e10c76476298cc2c5256a08448f3531783260f240e65315879e1e0c1fc53139132216c22552c3879a4b0a988c0e106160422987c2c50ec61d9c1e182112569473618791cca61b0b14985d2b50eda0f0a984c193260f1c541d953058f3615ba981c0c108ed4c06119878f0acd4bfe3c192fd87f24bee39e92f9918e20ea97bc85d11354bd6130837d042e4572979c87d09c94bc606d81ff0ccd4bbe118808525db159c925818ca5d701d412a82b2a5d307fc95e52e7832607348d6889724614b963fd884ea5c744fc2b352e1a3661ef296fc719089e141296ec09301a6045a96dc3f725b349cc0c652d7a27a0df296ac0e9090d4b4e395851ea5a30b5c08b52cf8c5e1672966c0d3019e00a2965c4ab0a3d4b2620d92c78d924b160b584e4a587064c2998227112e46b406481cca5830c2c07092bca57f011c06c52bd87f24a1408452b98e4a4ae295dc0ed02354ae60d3833107894ace31d830d25654ade07792b5858a453a959d28b256349dc33152af8efe14d40ca8713089e1cf49478504a55b1cf43f1c7e311d94aae11c92a981e2046a953c19d0e320eca952c0ef23c54a8e0328276a543173413b529f82ce063294ec2370a9215ba94dc64901e219b489c9261092d4a660d2851ca52f18e424252958bae10fa949c21102294a463898504a51f20dc4755275a4ea198a946c1af0e5614723acc7d7111d199e1d982bb229d198633387590cc14a2e1129286a5034a04944c8412332159a943c78d07f14a163e08840a50703bc8a752818f1e0fe293fc0ef24cd49f62d78604a35f07348d79256a4f71c7c28e52798c72106c24352779086230293ad26d0acd49ce3ea8840a4e3113c20d90f4a4df106c225526da33222fa935c8630f7949a607782c524cf192c8a752658caa453a931c64305e149862e586048f87042c3e18664a4bf21cc425525d8e26140a92dc46f1f85496692b92438e7a49064638896a47744fc0855213918e1cf2906c84123324952900c8a5112947e63d58894a3db0184031821c8fdb002c3f651df840a22a28ecc1090cc61f0e3e188c0a3a3192424b51cf8b4e49028e3c71311c53e967d285a71f5d46f63c0853324ad46de41987810a66466492b51a581e60bf28d1c64b05fd20d641a88a0a2cf18cc8b35197808e471a17dc3e905f51f6e29387daa31b0f9c8db517f8b6646f28b8c54f22e10c061228300a2e70f9c8f6515f87d2477a2b2c2270ac9456e122923a8ac71e1c2b1513b8716456a47cc3e5248523de01991d891eb484c90648f387d247e2478cb53240123be12291ce91cb08f48e848198c262062471c55123452376106915e915b100445648d5807645ca466c5a922f5094611e8250917b1e3c8cb489f88164692449c03d231907d63c881f4911b16948bf431b84860c6a125c23d04950afe12082be8587090416142c184820b0222dc40308b52116117913a884f1004213442d880210b212fc23f04bd096e11f825a84bb08fc12e4259847e0962126c23d04990c7e121831e894f10142534429880210a2215c401085510be200842e8947101425144a5880a1292280c5510a0114162a88504890b155424247e9908a1fa2421c845108520d642288349057211441547d7908a1f5a3e1c8450f85081644f82048fc3227c3f0486b913e21aa41bc89f11191f0644f87c08fab227c3ea47fb906e1fea3dbc8370f6d208e41b88228017224c0054891912622423ddc8930f7521d644988748c2b22f430a48bb917a22ea434c8bd10d1217645e885c90fb235443e485b91aa216a463c8e511c5221e472888690c32394430483191ca20c2452c8f111491eae47887aa910b23c4442487991e221e2431c8f110c520be478882e904b23c441248b39166231a416c8b31059205e46688168f7323343dc48a391ba228a3cfc8dd0f3d21be46e886e8ec323e43b048b191e61d82454c8f70ec1229e47a8760914b23bc3b04615916218522bec8a50af9228e451857c8fdf22a42be47ed914e15f2102c7ed04091fae3f582048fd31fbc10247e58fd208123d5c7e50409002e3d5800a8f4f1e9c00547a38f46002a3cfc79f0015140e2a8850289c7154c27144e58aa61392241c555090512262aa8488890f155424344a9880a12a292bc54f0ac515862a78560a4ab08cc918521d87ca487204fc559013d47f612291fca40f091c90351f787ca47da8cac78f2329474e30991d2a36b)) (q (ReplayFast.packedGroup 6 0x51d41a5547b8ff21ed46ca944b1bf21b942f08dd928ca347c0188055011a0c546d8543d8d46382ea3d88ca901f36546958d8528960f9c1f4880f1c1637e470485bd088e16cc68f940f00ca519413e8db104f637642c4943d049a18d426984bf0ff21fcc32c8d631c061f2c3d285eb0076049c1c8814aa87b1d44708c3eb1bd5382ea2584431c2a1dbc10984bf0996146c708847308da350ca218e0a901f3614407803f2879203e6958d951c1216cc35f880f28fb09f414e940f1a3d203e6ca944b1a5637e42de823d07ce0fa412687f10ff21fcc40287b50f4a17bc2f686590f0a18d42c4861b0c3a09ec6fd8d9d009e019440c8d1f0c7600c4407808ca8f71fec126547987d63762a3bc12b0f3d51d61f283e728e704c41995471a2c20622407c30f2702203c8f4546f9afa0fac6ba546d8c36469aa35c6bf0c69517e01f945f049d51a602a808e9bdb0fac6f654678076060414c88dea8cb0a9ca075463849a518683c85eaa8bf1fcc3d29420a8bb4b94127516b87ca0f9c1f4827304ea00648b54d2381620b3a690d44b07ce0fa41398275281e013c00b85891a42348c233844308f622b2a2dd44b07ce0fa42dc85bd04f60194690545987ca0fa4a2bc627017a0b3aa29cdcb094d4c3601882509a5716d4695516b8b160cca695cd951a56451271ec5a5261a09426e4cba70a462eb26cfc55501d208126c6c387153d360e092916a9a57512c1f283e707d2003400780110056012c022804904e609ec13e85890b1616e42e6833328a634ac7098d651b0237242d28125049e1fe43e5814d038213247084d2b9ad20f941f383331b06344468b812504961fe43e5814d038213246954d8387ca0f9c19983e9059e51342348d8308e2029c6c68d9f088e132471e4d9f847a015420083e507ce0ccc6cf87a10f3e10b4093812509ba12e46e84d8d89923632a2ac7f10ff21e7c3e580c50299514e1f283e9059e35446a18d0b1a6a514c223805508ce094423d87f10f4222b26e5c8750ff1367e3f894009b07359c7058d9f1a46360c6e584010482029402a812528a25002a29cd511a66350c69d8d451a1634d469b84010486049402a80ab04a2514600587f8a89f13242b7544d8ede084c25e84c90a35512e1f383e92893175c038827aa88f00ec0c0916aa88b005c13d54438c364682a20c097287f005c06c543da5ca45ea213c5bd084d50ee28391a0a873139ca1bc067087d46468c8917aa86b16f4451469b8fee22cc34d543387ca0f9ca18c13d0d220ccaa17c61b0c6950b62d89414a8570b5c1a954298e5e18d2a13c14b247a1a7a3dcc7b90fe945ae0a5916b04a1509622385bd00aa10b2a11c03b029645ac1275421888616f48f0541f8b9610faa0ec6810256129aa0dd17b28331a7ca0bc8b30fed50560229144a82719dc34f5411908a44fc9ed540f87ce0fa4a06c06504e54e0631d9380a8171c544525409904a20e295ec78d045e0c5495e54078b1610f425b5405848e091417f44b7896e13b2345c68f0d15500e38a873ca6b700a491a935aa80300ec12553ff8192088c0e653fd8f364fee11c856ea7f31aac35d91dca7ef453c18182c904ca16729fac63b061e19929f9c61d0c694ca60749328a7e321cc2be53ef8d8a059c27248df811e237c12753ed835e1cac28d53718f024dc29f5c0eb01da00a29f4d28507f54f9e0c993e58e2a0ec29f1c3d923cd4f8636c837ea7bf148c2279108a7bb1e3c9edc2310acd4f66364816b06d54f5e0b386c509c54f5629a92aca0eb1fec3f7506da0ea111483653d386324f4634a8350a79f2ed49568b8ca79b0a647d653cba7964f347dd829520b94f36151829d1f414f2e7478eaf052e39a2956c3cd25594f2644c889b11a622ec9e2d3c50dd54f1e38a9258a78b1d7c32e482b8ace4eec41588a0a78744f4014832306f54f0619383c0a77f12fc27651938162091c8c953bd844e065429391aea7570e2c9d553bb87160594363836aa773178463253b782ea13b29dac525169d4ece3899258a76308b40c653af845a4a7a9d6c6c50dd14eae0b2939e826f04ec09b821ca753059c9cf53099866318c9848bc6a74f12ac27b4c018a5e14c42918c00a74b14bc2988b4ea747056c0f553a1801e005c04d539f8f0e4bb611692eca73b068c1e981eaa7371e0c389852925f94e661f281a304394e5e0d183c2a72b1d8c3928729227216729c9c085265d4e4632a80fb092d4bce0b592f2a49706741d94831906220ea90bc3db242d47962a4823723c91826452924a8c0f181c2bf8608a71f032411191bd227e042299ac1a326694e3616283c2a3b31e2c11891d8a71705ac364820510520da28fcc0f704d60c0a0c2c54f02ce47e42b340ff8326088c9c581c701fe040c3f287d103094e2e3ee87d90fa21eac0808184a6cf19549b3538985fa4e1e10b837ea70b02140c653838e261cf29c0c30f0cc54dfe0c687d510514df69af81caa6f714bc29a8c04a6f3010c04b537790d2226a9bac19f02a607b29b9c16704094dc692b92410e754dbe07180e119214db625c84daa4b31e0492c536ba46a0c0a9b4c40d081614629b3c0fb06054d960d181eea5e71b241b44867a5e6219a436c7e910d94d8e0d4821ca4d749ac08553618fc607329afc7e110654ab60c98715255a07329aec0530b7e1fb29adc2c7229d4d6641787ab0762) (q (ReplayFast.packedGroup 6 0x19d40938405006608fc3f887f90fee21bc3e588b3094e12a48ba814b0d3e1a8436281670e2614b40ca82210efa1bac8b288d900a620dc102879f01521412427c7f90fee1f2c459884f029535fe0298181011535de6bb8d2b1b3935de0198db104fe00eca198e03049e1fdc45987f90f961fc44378805024e08fc3bb821b05ba20646fd8d770cea23948ba869f0d42129c25481950d8a059c27c87130a5a1414444887d236a139420c84969aef36c4704833d067251e46f541e38eb20cdc19d81e31bb238446d841e3866e00cc01f81e311961fec1278d6984fe0a046d541e3867651d4337833f03c6354c69f86a10e6a13346a741e386760cdca3a85910cde04c419f8319049235a46bb8d2303c61a846bf8d9b0e6a13346d24d7f80660f9c1f48d7f1bae36b416e838707222d926bfc66f0d421b7c023803f0b2e160c2c58033047e233439a87f1100a35fc16e83eb1032379c6f28ddd0c0a0794059913301b135fe2668dbc83c7078c6fb83eb1b81348e1f283e91a4535dea19833f28ea1644337876f04261a7c266851b1c7e46842368e209ad351d4337833f1ad21a7c7184d698dbe0cdca3a85830b1635a46bb4d7d855e23c26bbc03304aa0f9c6f382b516a535a601982551a3b0abc30247598eb20cfc19b85db0ed21dcc387803304aa0ac468e4d658dca1a7a68ec3e711e2377a3accd691bfa00fc1ff80330b7e0a14a19823f04a21fc43fc87f70f9621344598d1d11ee388c43781270cea45d40a588a3094e12a434f86a10442059c22a87130a56238c37287590319347601f8033050a09443fc884d07fe176c12a83e507ce34746a9868711ee0ccc685801100320ce4158809a9a3b34746958da09a3b00fc019828504a250cc71187f9109a0ffc01985bf0bb60f941f3812711ee35941998e31067a0ce400c801100660954158809b1a3634741f58d149acb19bc34383ff006608fc3f8886f114612a430984f9288638826a2cd9d05ba36c2695c3e507d218746914d298b1609ea68fcd3728b235122e1c5bd0bd90e9609391750d4214b425441e39bd20cfc6e1414787ca0fa442a40339b2a0f9c1f48d2b074a217c15585c3028e078c68f8d29007e00cc6884d299a5235d46c8834707d635f2694c5ab07ce0fa42e6827b009e217c13e82ab2896093c3fc87b51a5236cc68a8dc1088a023c3808d55870a0e446594d298b560f9c1f4885f04fa093c3fc884d0f6a0f9c1f485cd04f6013c42f827d289634a46aa8df5011d35561f383e910be0aac6aa4d2987ce0fa442f82ab1a523556697834707ce0fa442f82ab07d63472694d44b1aaa34a470a4d55a896355422283471bd935561f383e90b9a09ec027885f04fa02341f383e9070a0c2c1c8870118e1347e0f181470b8636c470483471c21345e2c882ce83c7051c2e181e31bf9203e3d887f304951ece093880e83c70f9c1f4885f0556173413d8019002e013c006827d2896078c6b4803f0b56093c3fc87cb0f6a347c0a5814f024a049c0d9880f0f66345a68fc1811a49203e1f283e728660ccc3438e3a8f67203c04580fd01b1078e1f383e910be0aac13e944b1b0234446aa844500660604a3487b30f92052c09281271aee50cc6c541478b860f9c1f485cd04f6005c027800d10be09f4155944b03c6051c2d38d1f1b0234446aa844500660604a3491b90829347e2d3803f049e1fe44268d1f1a4a06046b28d29888a105268fc5a7007e093c3fc87b50f96347c07e808b1a1a052c09281271a2e50cc6944d1f8b4e00fc12787f90f6a1f2c692808f101e111406c8d650366053a0a3cd7f1a3e36c46b185a90062060412787f90f961ed404580fd0206350406c81b311ca051c70181252866371a0f1c5c303c637f2427c3910d3d078e1f383e90b9a09ec00b804f001a217c13e82ab2896169c69280331bea10546a1884f01fa1fec0f1824f1aea040c69a41e381b2078c127946e9beb11147064d43806610548dc808c90ab0b6430e82ce901f023c04584451b66040c6a145c387ce0fa442f82a91bbd17063d48854874b34ac1d283ed87da16942d18d7e87db381c2d58d8e874b34ac6ca944b1b0a08f44078e071c2600fca3d94651a5a0154222947d049e1fc43fc87b5011e02346df87a1100a3654a258e131a56381ca328d2d088a015408081031aa20b5416b8da71bea08a4684830b07da206470f861b234e11ec21584290aee17042e18167057e0e9c1d291dea903209c3f2547d9a5a0a546df547b9bce512c70987690ee651ec6968055088a519c6b8947d0e1e0d1c6fa83eb1b7d51f66f383e7057223c2a3dcde707ce0fa40328dbf04f615fc2c48df90c6a0f7c1f58df49bf31ddc3b4866c9a4313b427b4d138b1218d2407cd951b0a203c6fc83ff007e344c12787f9109a23dc690545b90d221fa690cd85007e344c12787f30f4a1a54a2583e707d2516c692806528ca09ec2bf85890b1651fc690865922d70f7c31a4d218bd617b437284431bb5344e01f83ff047a0f941f383e904fa0a741398275281e45aca2d80170b12345c16786771a2645ec3f887a11146184c6904df99a563654a3e824d1b2a512c6958df90b7a1fcc3d2947b0bd617b437284471bb2519468f547b8fe61e946ca944b1a5637e42de869507ce0fa432c947b0bde111c68f806528ca09ec2bf85890b1618d41ef947f86a6) (ReplayFast.packedGroup 6 0x3984093802b0f8a36740a64d9b808a11c46cd467d8cfa1a041d84d9d8382366e2648ee09b1717342e58e8500be3b226bec14d095221bc3e24d77887e396243acd69104321d44104d67837e45d26b1c71f0a2d35862d2917a9abb06fc8b6917a9ab3186c23341298c4e11a2051c4050252028c3cf4d4f853a4c326a6c29d0cea04aca29930c9a8b16f42238055085534fe1b682788f4745243d14d3d8ff62352699c8770f9a052a696c6db276d0f6e1ed91e49a5700dc0188e4a9a3f0b2c0d583bc903b00ec1d181250586202c402881f0fe20c7c2ba917a9003097418b8817100113162628d3a89af09fc12744c5898a0d1c69f44c5807e16ac8bd87f1023a1312263c3571a79131626384d71a9a353c340812b08da0c7c1d18d1e857f36140f182bf007e16ac40e83511a5634ec6998d3f024a45ec3f887f9023a1f2c0a681c30792353c18f84c50d023532695cd5d0b5600fc6958d611a5a04943f887f910de1f2c0a684bf099637c46a28df29a5700fc2d5917b0ff21f2c3f888051aba358c6958d590746474c6b3876f042612fc265851b2885358e08e8125029a070c26584bf1c6e1a041e4831e9abb16ac01f8d5d1b8a45ec3fc87cb1ac6070c6bb4d37863e224c1e686a0903b0afc6c281e3103a0d3c2d5803f05ae34da6bbc4cb1ba5358e0a68127097e37426a2c52b1ad134de0198d3b1a6634f409283570502093c3f8811d063a1a0425f8d4c903b361415f81e305ae34ec6998d9b0cee04941e385ab007e00cc169917b1a6e34e43f887f90fee35dc13f811d0f9622cc6c1831f11261a8434f82211af920263c483f71a3a1ba215fcd8503c6350416b8dc70066358c6a28125007637ac6c5917b0ae615d46958d9d0746500418f8257103a202415f4d8b9bd6371c6b1812500761fe43e5814d0386381426583509a8b00cc6c581250076213c7048d451bd6092c09287f10ff204743e5831d029a1a040e18e03098a38126a2c03b024a00cc6a287fe909f16a433b824f063a04743f847ff909e1fc412785750ae20c743ff825a909f1ff408e884e9a8b0b446a24d9b8686354a6c8d3151b031eac41c4d7f844a4cfa6bec5350efa4ab26bbc677024a1fc43fc87f7023a1f2c459831d063e224c0a586a10d3e0d5c1b083a9044214d43be81cd0dd6234c3ee4d69825635a26b9c5ab007e45ea6b4c681095134be6cf88a89a5b00cc127827f1b59347642188da9a1b0c7c41187ee9a17210c1fd4d078f120fea681c4fb095134062e59438909f096c2bc831c8f670e0416b834883c7078c6c247598f3e1f1212cc7fd04b9078e01981e30b5616a47048339067a0cfc6ec8deb1ac60a0401d87b328021fe43e5814d0386132c70241e3a86600cc1f283e70eb2078c6bb803f1a0e09646a68d33024e213c6a9868706720ccc69e801100320a0412787f90f96052c0c080971a15213e6bb81e30eb2341c12c8d33286635340938d01007e19d4681824f109e3602681c03304fe34e212cd433006609646818e391a1a347413f8dbe9a3b049c684803f049e36043fc87cb029605340c081b31abe34b2686d4331c72049c01f803307ca0f9c720868706720ccc6f3801100320a0412787f90f96052c0c080971a59340e0198d030dbe3474697827f1a1a0ce46e04d2f8f6600fc1f283e7049e1fe43e5814b029a06cc6918d5f06661a1c69781810e1a37a268ec03f28660f941f38d1d049e1fe43fb87cb11661a7c3378333023e45f46914d1d807e00cc11f827f0502364446a4d039a0635a434a8d1d1adf0f741a94d1d806609541f283e71a3935a6686803f006609541f283e70f66093c3fc87cb029a06cc68ecd230666162c2c18d1d1abf0104a204d238022007c06c4d0d9ad200ca681cdc307ce0e7c1c0803f286609f46ed4259807e0ffca198033047e0f941f38d711ade35f46af83391ae619d412c8333023e1c34681827d055a093c68687f100a621bc3cf84a909f2115ca218d669a070f9c1cf4259a86635bc6be8d5f067235cc33a83190e1a356c2c88d231ab2160c2c58d5f1a0600fc019823f04fe0b7412787f10fea20143fe886f102e20646b391a10bfe181427c8659055a12a425183171a1a001c094822f02024e2c12c4d7d85ae35fa683c1e31a0e35f46998d9b067a35fe6b083eb1ab535f66838d7703c61d646ca8db3006600fc07e8281049e1fe43da8d7f1af91ece08f87b29afb35f46ee86871c6137760208381006609541f283e70666006404d82b11bba1c041f283e70666009ca19824904321dcc2d78de50b9613b46f14de58b3a18ac2ff4de38ed2083427b84cb0add35f61c0803304aa0f9c6968d2f0e0235f26eec2d728fd36ce34a8d9b870250aa6cac21b041a0462683cd7703c61d646ca80fd007e50cc6cd8db31a0e370c6edce23049e1fc443781271b0219d46ebc553094d370e19c8e309a0f00fc01982551bce341c6f18d1b1b02014c6a18de9088a16bc6ed87010b9634726d9cd9b007e50cc6d98d071bc6049c6c08de9067a093c6eb87f90f9605340e184cb1bc936ce01f9433067236c46848e391c8236066c0824e9b3735c46af8d9b1a1a36c615683e71b4b1c341cf4d9b8436083403a811a9b2b00cc13f8d5b006609fc6ca8dc1067236aa6cac03304fe00fca19917b1b2336ec6828d809aef078c6a08d771ac5362e13f8db09b03)))) (q (q (ReplayFast.packedGroup 6 0x53163b387710d6e17ec38754c3a4de4bde97b85669bbb0fdc6ee883ca98308aca5954bf90860fda926d24d0acd52f620d84e4a97708cca5954b9900a2062a5bc217022552d692a919b224152ce3c792892241480692b8719240152c60b29246a95f1b1c37554ad866e07aaa55c06723d5485690a8566a953068c1e054a7878204d489954a58f0a1b1c32e86eb1173234c45c54a381de0bf2a50c89b11761972a4fc70d0c0d527617b86568f4f029c3d3549b802e025a3d7c0531c0a1ebc0465499846a07aaa4bc16725d95256033843ca92704947324d3f8b0615fc1b68d3f00320cca8cbc245232d1e9e12187a6a6b750149ad53f7a3ba4fda9c5c553271544961169124a72b1db49ca4185845a061298dc30f263546362cb918c9acb16846b250ffa1fe43ba262c1e309894ece29293b29b0700ec6c1545f8b46517a9c9c22927254ace3c692b2a58308bc96053b78b8e4eda6a0d0ff1a81479611391e49d93149c7645491806e093aa47c03b049d396e2d18e5a9acf00d46b3532b81d24caa835c3d720d54b7e0ce92dea62308bc98845638a9e158a89dc787227551d61559474a67305c499c520d8db64832695c03f1a5512de36984b6a7cf0f349f3533587b24cd298ac22526294d2611b9348a91b089c8de48f787fe23da40cc2411031235611e88d4a2431e3c890548b81e24742a44c0d528f9521e82382dd2041521610382110231520e2de85bf202151f6a3e8a2f0792268aa3ec3cb079e260aa3dc0e3045e47249428104a8f34f2c14982a11ce551d62d78701243551be2e385c90ef1514e2a09452a8d31b1c1b4546587ae51761628d30a8b314f49a940b1816202b48a75455a4ae4ddc24354538956512e0d2851a871302241c493b0a88f1dc43b68693243151062c685850bfd50ae037843aa80f083c10481eca79b00640b79406a77b187c23553b78c2e16b42ce53b5855a02729b1c5cf08794cfe035821ca673099c1be5325a7964c7614f82a527991226074864309114c5e98b931d21fe111c877531d9a823af298bd3171a823ae298bd0ff21c54c361cc839d04e94bf62218fc6a5d344042219118a52b16fc12e50ff8892111487f4d419db2110c76144c5898a3502949c033050609fc68a455d8aba03c410e52478456062291ec2450812175c38e520d897e4eda8f2c52724ad46ee4b089630b3946e6112822f04562a628dac23304562eb28bec66d0566191c13d516d8c9a16728a4c0e30c72121a833c0bb0a1a11a2789c55926c53b8611c81188ccf064410886669d9306547644ed3844e072a764c22703993a3611293169d0b0e1c1c28bac9ceb1e1c9d64d4588021e8445184511a89399633b831c9cc31e1c116933927ad396e22192469a07049c6814e5990de129a72ac03b22da093a467c879119d392e3c393bc9c7f08f446a91c5103138ee16293e29c73215c3fc4e37853a1694a23800728cd357601d8d5c9c47070c39a88729c43505c12747b18f621f1a3d7c7fd0f5d385601f945c9c27090416e88188f6f1edc42c48df80a6237a708c52319ed383616e88009c1319d434f488d806e2232703c12b063d38162df805305220972701c2330f1e37ee90683fa9bef1f3c0c64ded90da12122f7c5a308920a742f747a7880637b409587a69be7010c1538df180ca026a129c5a504a537b627d8d689bd7155c2ad86b909ed21ce33a8dd922e91e9e43987a69bd348543754de58cee1a826f1c167045a1e04926925689c3014c3cf44df8ab615746ce447f8b6a481223ec4e109be11fc23e91de9bbb234c3754ddba5f21ce26ecd23d0d41374e1bd837d064a2ea6134859c80b301646e98ba50a662ea26e9c5270a5a2eba6e8c4cd06a5371e07493249b8b10348dd4dc38ab215746d9c61b08c53676033843a9b371e043a04d8b8a6a0324111877f079e0c54974933e9aef1b140b3878907220fec41e87d110fa234c0c68d3d89ca111c3754d318e5606bc1e14b478f061c4c97e467fa0ce3c4a33ec67f0e2a0c7a212c52f0dd2485492b41bb848a0ac20b4c0712529039e1ea91f680b32d1c9da8b488097081c949400b81ce109400580450096395409386750056003c0b48e6d08d213e425488770f9a01620b4c0451a6101668ba81c102d1002e0158d3d01ce16a433e8d5d047a19d420288d511ca1fc43fc87f710de1f2c45984a9094e45d4350869f0aa2059c0dd81b503821df438986c50e7a239c475887d106e139428280a7001601641024d6180be097233ecd3d01ce16a42128675008a012c015800f22f61fc443784a909f211a472d84fb0cf934f60258045024e3972212c0450096186c21281271cb611c433ec4c91cbd1096073861b0cea0114025802b001a19f472a8e5b047a16a4053931d0b12182c202886f11461e7c25384dd084a35da33ec0e7008a362c6b08d3d1ac216a40228d8b0c1619d4015840510ee1fbc253867d084a515446a467d801a162426e843f0c36011476084710cf93586022861b1ac1362e11e82410c3a39926b0ce6d1a6311c40b4467d89923b1a0b4c4c91ce1039e0228d9b1da639d411e804b1cc2049c69885b50056004c0078407080a186c23484f91b3a201443784a9094a15ec2ba866f1aba167475b82d31d1a02948ed82c10f3e039c6c581691dc635843fc87cb029a06ec0da8205106619f26cec0450096) (q (ReplayFast.packedGroup 6 0x3212b18c54d09b533c66728cef19e2219c65c562f8eee1dd4b16c0af015a0872b15c06b087958a624d84e2a97f52fc4415627a3f609ea9a6c2072699589619080e72c47083c1bd562189364fb2a88d51109ed4efe9df84f6a573009c01292b92431587e6068be7180a0594aca561d8c8e192408b94950ee248649e6882b27d6082408c561b895a13dab0cc4cb0976511ab0bc2110789538e19494e2ac2b1df42979256ac270e44b08c5312969583e1c8954aac1b151c9fe560b8a8a4ff2aedc2092bb558261c88d3cac0f44d4a0156058d561a4ab01c527032a45c2b00c40d27da29faaffc531235d57f64408840a8e31b140b394710dd520d611381932a5a20d41d6482b895a13b23d7c22d2ae62264469878702ca20ac3d793aaabf70e041bc45658a621592a54c3d3295157e62ed94aea9530ca4a5455c58a825712afbc53f036137a6ab986c51bd14e26123824504924e22afac771267245e40ba93632b6a13b2af9c075030d57c673f82951f3137b622781951bd957be20d856726ee4b528acd159295d57b612282aeabd7210c1e49120896b12d43494d3d82ce1b141158789079e472496d883d10fa234c69e48b18aaa4b7c38c88b0abd308242b755e782ca064c6c055e582ca1b1cabc55e3872e56caaa4c6bf2a914d1e1949346abc3502c41c55df86f60de40b88276abbb085c08d55db842e0462aecc3192b7938e66a78e39284907260a081c8abaf164c32b55d583460f4cae9c32107815746122824906f1573ea058715079a238439d48b1910e22c29bed3e7079a064c9be55cd8b8e17faae5c031230a353a8b6c65122d913fe27f8484aaf708a4abd55c986520f02ae3d5ab10795716258944aa2c3458492355bf872e56faae1c8d32b56570634a93acab7f0984adb55bd8eda1dc425686af0d2556ee2588516ab7309841cd82b6ab6f0c941bc55af8ece1dc41ce95ae8f5f1ebca5755b584921034348859cab670c941bd55b18082026aad7c6a90e1d56ae364816b0eda1dc443e88272b5556b61238245294556ae27192f309360c6434954798d8a1baa87cd479053e4f2a870cec121f2112487055a98f0214bc2b055a7889e37b2432d2df10ca4caaad2c51f041e13b21c4c1650711568e074886782d6219a3f1c7e3039556863628d2eab3f113c86a559d82ce4b6aacdc715075d4d3e9a79402a2fb046c076917cab330e44a60486788361b244335587ab0e13daacbc1672b2b1e049765593872e5632ac8c1652b1f0f3ca78558da18642d422190a8ab17049c72a5589a92a0acaac2c4bd09d9560eac19584ab0f12ac69655859faa09fc810524fa546493a6cdc52f045a366aac1c29705163e62ac0c2a305120a547ce54cba62e532c159557f81920f3ca3d557d80ca025aa62c3c729754a661ce94c48a87150c94c557b810a5532abcd4710dd155de38a9358aaeb0e0415c55738f0e159aab8c32122f155be8238449207d55b60ba837eaad712ec28f5569a0920b748114d9ba69e366aab3c19304091ebe3d7924caacb4bac9d5556380ea0aca90fd21f24ad55860b28c2582ce3092aafc26105615576116822915ad556e3c38c608f6f0154a1287b701195566199834ea94b1784a5248b99c9a3cec2248f2e8ddb197445c86eca99f533c6b0555786420d42aaac7bf0209219e4338486aa270594a8955538a8a1d52aa8c1652a394bf697e8fd4aa9f0c648fb554d82ce54c48c1d1830319552e29983cf296955262a58754aa8f0e5c1a955458dca4e7aaa1c22d294121fe0b2841b0d92139443f888310d21f5c93c81fb03195506130953f872e0ac2820d041088640fa974d2e921e14bf697e8fc2aa63059ca98553d8642039aa9dc3212a72039aa9ad53505460a5c7375539841e0dfaa9bc16528d154d67ea82951db154ce3c3952eaa63106c36284e4aa5f08b4415552d8f16159aa95c165031154a63c58560aa4f39bc7e184491fa954962f094a0aa4716f471e5521825a05daa8fc6c707161baaa50c78b2942159aa8ec78f25d9546e08780930122161c2c285810afe1ddc3ba87710cae09eca8a9133227a0deca8cc139043954560789514aa2f1e2c9765515815e02cc2ae94dd0925544e3c792daaa231304276550f8b8a10baa82d505049d54360188d4f088e01548c2550b8f0e3c360c691610dd13c2e0ba837c9c93392478584471e19542601f824e84b309643f855078032025aa82d4b90fe1540e1188567227f44fc0824d618b8a3582a80d0a91d56111485a5361844a07e61e791c883a3221c41d41cf832a4d849c1418f839e07dc0e8418b831e07e40c554ff887a03dc17e54fda9c201c432a9362a9f7137427b54f989ee12ec27654f799620e145c954f5834e44caa79c2a1050e3e72a78c78925b553bea778eaf051639e2a77c2a305124002a76cb5f070a30a2a75c29f050e398a5d0cba108362e6a96dc22b25b553a60228096a9cf018c27654e5872e09eaa71c1af078953860388276a99b01b4a6651638d8e458c9c954098f1208aca0454df845637727e3ce6f1f8e3f0aa6ec06f09d610fa3d7c02f0f5d536e363816523bd5366032806306fd535e77b81031cdd53563c3822d0acd534e0b292eca9a3201c12e54cf9006215c8c554cd86e209e2a65c0710879532641393d8a937003ca4d4fc7888a3f1aa04d3bb28120fdaa63c4bd1a59) (ReplayFast.packedGroup 6 0x59ba8c6d5cd037608e404980910ee25a842258cfd019e546c8c6916c889708e430b87670ca203c4b508cfd0ade033cb42844aaa9f017c400550b87825a9c1e14203840645f4048946b2d4258fc30b916b0c2e0244a3596a10cae575c11c95db197551ae11c876728d6331e2a2856e9977024c048876d05b2488c8c496a70781080e10180d5046a1db41ee82d92d2e080c06a83dd05b208d48be95cd01221db4b1382b10e631404b1e444b8eee1dd43b8837f2d2a0872101ccbb089645f4ae686170126024403a87710e6206ecb2082b10ca2589cb4482030c660f7cb1282d92cee008cb21859c84070e443c487712a162a0c6018cfb278659a41e791c9295a53c441c8cc7040207f41019576aa171dc4aed837b064256cca8583c72b31542e16c9677004645b42d9835302824492398ccbb22fa112c03a863707020e5c39883df2a162a045418c03196e59a40b2818d29e21f3c1e48825198e54dca7a954eaa1718dc8be8075089632ec1c083970e62542c1169573275622845f295eb1955542e1ef8ccd999a33fe1ef82d919fa5214b5391f6999b1db406782d519fa4f8cb4a83be8e631e24b4381650e62300cac78cfa8e630594363854f045a4ec4a8587cf0fa2209445288992776495c3988c0b194e53c417181b90fc932ee225917d181233e4049809100ea32ec3c7822d151e2a34ae686170ee259041589627278652b466683c9269e33fc31983df2cf54d3e299934ea95b0f441908d1e997733e43c78381072e534c65d444ba2fa5734048876d089608d406a83dd05b252b415896272d2f5754b1ed699274552b622583dd01aa0b6411a876d0a02576c9114501834652b41e0444ba2fa573430b809100ea18dc3b88501089618cc1ef963d0376590415896272c4a5a24b4b82d8ad13024c3b880cf19fa59e2b1ec381072e5a94b1e444b8a020e44225563b85b20d2c05c83730ab9112e8be80912b9a58ec15896270c2e590407881bb28d6140404980750ee25a2410f8207041256cc67e916d278616d42d9844b2a8e0f1c16980bf09165664ac6963288971dc40a09511031610643e987d110ba2264ab996330bc2112ab44d17d012258ec30b964101e251ac08c563ba2fa140403a863707020e5cb529689061a58ecac88c6cac7b58cca52963cad4f0924165832722655a961199525275659c2b51c335064e59dc16c563d861a31b2b1ac5b30c6951ae30b87770eea044408782d70c6a33f42c385b3259a04b4a8c83508a0345f4ae68617012201d43b896352d2608cca3585010c660f7c16c963d2c820ac4b1396252d2f59dc011967ba2da590e3568325069558f61ef878b0eda1d9c1c083970d7e1d54290925711321f449d881652c7914068be80912c6a590ca35878b04665a4cae6861700ea1db4aed967b2c820ac4b4b865101e2589c192832106465a7c1038cfd226645b42da85b30a02050419d82d928ae124c21f92cb1c22331492b8899112e1f448d6818b07d63b4a280c78b06a60b4c05f844d08be15347088cc524ae225444284db093614041868c9cacf70e04b3d546bad26185c3bb87750222043c16b8cfd259a04b4a8c83510b6651aaa8cc7770eea04d4a8c52238eee1dd4b3b9699244553d60d594f4a94f0b2ca5356a184725a7e0788118ad3b1e341fb569b86f60a9c1bf5699817259dab31d35910715906b2086570ba20ac297bd2f7089538467089662ad2f1dc41bd962705615a56124813922655a4e546830d13d95a462c785950cad5a3e3c483f6ad0b53742498539234133f62049684999333f46648c052cc61e0c9565663a6f633f2708d37b1c21591e3b687670a7e581635f8754a2fb45f408b46ed8bc21e14376517d8eee1db43ba87670ee25774b0286490c5e45dc15c82b3048a5994b2a8239072e45f2b02c2d70eda0b549a683c32bba185c3bb96472b9a1574159823909ee5a3c12286510c2e18ccb318409086645b4b1396572c0a4b32b47c6350b0616cc15982b90ee2599c1cb801900e20ccca888350ad1b05941b34beb87962faab45c5cf08815a261868ca2ad0f32f45f2954b196d5a1620595d72d0703c42494ddd8f123772b40c0ed00e558163b68771096658128c3c0550062461aa6fc78929bd46160189185049559fe0369626acfb14c42918bfeacf70c34aa58ca8acf34ce49e156778c420b3a089c23501aa044ab3ac5cf087152de10494b6acdb59b45d8563f8afe58fab39d4bb2c6559c61868c68acdf0c345b2566d861a2dcab35c30d16d159a6112822b16960c3459f566785660ae41cb9626accb01c49b156638ee2598ab30d6611755598e276882b081a45b2b30c30d16dd32b60b381651959597e99c918cacbb2854530886714e1596e32286470b3a586419592ccacb3254c4b1895b10ce257ab2bc2490b3a0cbc9665655aca613daaeec2092bb9594e3b884ed1056103490c56478cae5904b2356518f161592b19d63319c5593e3c4878d19d159365fb964b861a2f4266cccd9061a3202b24c5c72c8f1744159564599120c3467455cd8b5a5732b21cbdb061a3022b1dd63b180559063bb876d0eea1d9ca3795cd2c7f160432b563d861a31c2b1dc30d17ad33160ca8193198958c628f9630ac731db43b885970d2612cc01455d78b1a575ab13c7770eda1dd43b39626ac6f187c233563599f20c346505633861a))) (q (ReplayFast.packedGroup 6 0x448c59b4cc5998a0c541868a9c99931baca5786c515f13316556830b16e132b61868aea974b004c01080d8949f32141858b1694970034a1f4a358616321a4b1c6771c0d112e5998b3b0a662b12101c44b040645f451a80d512c6024432493630c5e576cb294a35ac1a13da4b1c24712bb0f7416c47e587ba05440f5444ba2fa0244101864926c61914323877108964ff431787e512ba2e9429c846312c2258c1cb95d092c718bc11c93fd0122332451a8a4a92c3257c4ad896324e225924aec44b09de1f9410186490c6e293c4ae894d12b22544ad18960949f18dc8be82030c92112c3f28a4f27fa024c31782390122586490c8a3523ed293e4af894f01d2596251aca4f2c311f96101844b0c5e4ff48be86490c8a191c31b87710fca2e9429c84cb099a28d41c095d1198a3b840758cc92a8e0f441c88a6d02ce32b2662c7710fca45f4101844b146a0e04ae8864927fa18bc29c84cd099608e43bb87750c6e033c0878cc92a8e0d3c1e88323036208740af8391195b27bc4d08a5d14f633141f780e914c71554ad34a358c92191c32280910c5e2e94b0593fd00ea33546568a63146a58646649657149703ac7704a35946a059c5254a63946e059c5314cd58c92191c322862f174a582c03a8cad17f2336c67681671b0132b632493fd01224d8c2648cac9993586490c832f226532b63bb876d0eea1dc48bb95928fcb112c27787e493ff1db43b895a48fcb1f941c889ff0406112c8be87e5195a024c048807527fa582c3178a6319923b84525961924320cac9f54a4b930e563c5254cc9a7fa1334265862f05ae3324b2d4a63949a563c4c449ff8fca0e444ff4a4f821e546496649ff8406112c8be87e5012219249b193fd09921db43bb87750ee214e48bb958d2c16148431780750c6e1e241158cd51dc2521406d8a4f2a9a27fc670965d1322564450049ff8eda18dc123824913fe298c1e286c711622872527c07501224ff4317960b0a72132432493630eda1ddc3ba877122ee563466a8ee101b618dc5278ce12cba263469e8a50949f293c4c58d3d14bd338677080eb0c5e4ff4b0c96a3226533561158789099a132c290864901820b5c1a882492cb63354aa6899114e232ec5324cd5931a29845298cbb879e073a3f2c44b09de1f92523d4830b4a518a3f2c203089618bc9fe864922fa024c0488539099632ec6778a49148e32cc6448bf919aa32b466d8ce1243208842aa80e92b5606543f24cbba7fa1334265862f070232ec666834f2cb648648fbc32b27d63b82677c20308964ff48be84cb09761324324809126c633ba6c0c783079e4b6a677c65904fa1ddc3b687750ee245dc97492fd0b5209343fb87f311661e9434f85790cea17ac889444b8406112c32486450c8e33ba678c4430b8533be31784f7174b0e5cafa444b8406112c1c0917d0122589c6c082b096830e1c5a04b99870e254a225d17d0406112c67886490eda18dc677896716de2d244b48b7d17321e2411286c70aaa18c43178baf24320f3cb478841107221aca05932b17122e948c4c3d1268d33be8be820308960244b13864926c6024c318862f274a4624aed94c519dd462627b862f0c621914324876d05ae0b548d38cef041e4b2c8c4854d21ad33be3b896552a2233ba8c4c6450c92469c067876d07864b2ca44854d16fe411480f82dd129d36063bb876d0eea1dc48bb4cf18c921db45d68b4d16e62e74298822712e21e3c92b88951142218c421932b07ee2e9c1e3920f035e542a225c2030eda1ddc3ba877122ee45f4048962708960e04158444ba2fa080c3178631012219249b1809300ea112c8c495db19e213dcb2a80211b0133c603a9599078e33c28c4d17d00ea080c31880910126112c31782d72311463639988a4a3131924067936319e213dc6c0cd81132e26645bf4d819b02594c5bf815f2b1e2a2a6c0ca89079e3602678c7870ee24e7c89284f702be0504b298cefa77e33261248350889718bc318864926c601d4b0f844b1992576c324863723122a146508cef2c3a03a46785189a3120084b2a4cc9844218bc318864926c6033c16a9189018218bc3188a8519924ae4966518989ee2dfcaa58a949b0353c40b294c1140d33361c28a1099770e145074b7f82e6594a225ca872aa22842101c6172b9a112c5bf82030e6303c48f1444ba2fa080c06a82350122589cae6876d07ba0ac439882d8840745f4ae68617199a080c2258b7f8cae1744a9f444b88960a9c8c64203999a08e4101917d0c2e47dcb5095d72d22195cabb951b17622dc45bf8b9b0d8e15540748b4b0c6e59a43c48cbb078e0f7c1e8968f176657845c54cbb812602443b682d9197646240af94a717160f240c98d812d1d546e666917d23ee185cb5095772a3547de048946a999b080c8be95cd0c2e024c04886370ee23334b30966d04661e1c8fb896b169625b4af5838107d64f0cb4494ad05622e2c9a78bb30c6659041ef87770ee245b4ad986ad041258eaaf5cb4b2a962ecca5d83c9072e58945c551f7aa4a59aa666c2030c2e45f48fb95772a362d2c5d5954b29762ecc1e383c9199a2e2aabbc3812c81546e10186372a3547de8be80912c4e080cae6957716962eac158838112da25acaa58bb30c660f7c8b694bb07922e2ca7a832923ed55de10186372cc259acb3682332a49546eb35966d294a) (q (ReplayFast.packedGroup 6 0x47c45858391079652d49cbc5212667056c0f951f1845a18dcad2518d8b06540a418c63710ce0e44363918c8d834e5c101912923e2080c6628831272e080c66a83152c760e5cac7822922521dc41c8830b17b231ec1e791c9107220bc9f386c10632050499956239066587629a87e103260f349ff5333a2f20dec593815f0aa603fa418c20322524e5c41891f18ee20e5c1ef95d10c2e18ccb20963d276d20c61018cc5272e45f4101822b19aa1e241cb958f03d24ccc5618aed16160e448e4883123e14cce1018cd52b260e4410183972b1e33543b89332a3e3064c38a86370ee24f9c983831905be45e41bd8b2702be154c36291de8d831dc41cb95d127ce0c641bc834f04d21b0435791f0a66744ac38a81e904561e248e4883d107220ec3e8882f118e4f9c18c873906f61a540af9333069d5786412882f27760b74983550bac0e4c1a9cbc203272e0f1ca52ccc504563354abf8866a72f4e5cb2a820319aa3314433950b294a08a4b1d830b17b20f3cabf54a58c6e0e2ca528a34aa17542c1018ac3272e33141158cd510ce55fc1e7965522f955fe363838b1bba176c975550b840633544338cc5071618dca528cdaa5d705941c592eaa72f57341018cd5195a3314637d56510cd2b7e356835090cf31bc56f41e583ca542ca628866915f0c2c5ba48678406219ca8588b1115e034406b9489272d511ea238932a72f0e5caf048af84060794457862f272d511e18589e4a72f1924323961c9c0f1e245908b3515f62c2411585550d8e0f2ca0588392d1d22c649a830b13cd22be10188672a162ccc0f286450c92469c32394890eda18dc15996272cfe01a4b1182d705aa18c431793971c0e22c23e6c7cd115d381e90294cb1c0d22c63c48b21166a2bec59488b116114eb69eb93ad09361a54a234d3d81c603846474b339a7a2cca458c6c70a5222c255cc30b17ae328cabf8c8e83d30f2c1e78ab883cb542c3b3820310ce32b411b856f03d207940eb929d291208dc89480d101ae1db4af082d52a0616cc1cb93970afe160c1a8924506660acc00c9510a5d7502497594f0acab1db43b396538a8a5812b20c3972a7e09a42ce963d864a4ea2b1dc30b194d542e10194891496357cb3355038c2e18d299cc3d107854b9e118957290cf522499c864925ce540c11888670f0e03042b3889b0f7e542c03a82b8aa1708c4082950b01c603841c88b6aac471ddc3b68775034a14740ef821caa1708c4082950b01c603845b553a98d5e0d2a9cfc2330acd4b9e101948910ce540c97380d701a2578415c95d7081a102448780751a5a0e449d452e7a912540c99c88670406292c2af823b04660304b3395d700ea0104ac780d92c5e18c40af939f07220fac54c93a525ce2a829cfd39f1562552c54c53a9a75224b2a81c3972a05587e48f9565121d540e99c86490c8e157ca4482030c5e540cb0ed511292a006c0319654aa0718bca8182b2aaab0aec179550b8f0e159c9cf889b0402555299cd4892a16080c894933901ae0344af055eb8c2e57a6319859cabc306ec3b896792bad4ce6a858203198a219c2af948904761dc4aeb9339037644a4b338d2300ea0104014962f02be0e449cf55d785720ac40329626ab4b549466d5201918e1cda595c52124022caa8c6c22d0f0e153c8be96150a5e109444a918d2969542e1c0886704063314060950b2b4931be18a8c6eab4b0e5c101948910ce331456f95658f0e5594a975589aa3200a264bcc97127949163bb87752cfe491413d557d85620104abe537b86162f6a433c20310ce33bc55748678406335432486470abe52240608771045a5694a608c9726de18c4ad3878110ce0ae415880750082019413d967901a24dec89f4867ab4a52241cb95d701ae03444334b7f879631f2433cc972982080c66a86490c8e18dc433862f16fe5994ac455d78406335431895a70f0219249b7822d0abe52240608a4b26f6599c03a913fa27e495aad3c30b19515696116820319aa191ca4480c10ee224f4577893b0c622cecad282b905620104032827b2b1e59e458680d1079614bc9738ac4ab4b18c459d8649164603a43c7822d0c8a153c3b6839715fe0594ad280d108ce14bc92b889510c61eac9958191165a150428e55a587022b14aa58b3a9bd31e1c6f45593861a2ad2ac8c7712ba21d9c1bd96192bd144068789101088a3b6aaacc3d12ab1563e3b6877107a255de19096230781554636383871bb9546e0af81652b662bfa670c19503263382a87c05f2a1d54460208096aa17462451a55038c920914b32967f2ca92b7e56f8afc96cb0c2c5b24d8daa060e446c65503955e0e1457f4b878e261c545c354558f025152a62c54726a53476185822f2d1e2cfc1e78b74992f0c2c4f7486786164dbc6388c891922219c64b4cc98f125a3c68e8cc8a9830c2c4f654af926624d490c54a7889652d459954898cd25732a31c30b129d50fe18589d8a5730cd434951f7861a24da637c30b18dd2b7e1868adea3131e1c04292ef0402540a8becaf1061a2ce2891c2dd1c7d33865869189165928d618a8a3499b7336c58c4b27a2462c9c5734cad99c232b2891c30b2245338618a8ce0a2470c5464a4cad995a2cc2593c30d164d381e1858c849b030c2c5b74d3d86163282677c30b16e533861858c9e99b70c345714cd599aa448c1858ca499ab) (ReplayFast.packedGroup 6 0x2b9632489dd003a0f3c570c6692cce01d4064947a92871df43178c8f07a22bfc32386450b3a234c43e84ef18ee4eb4ae1832518cd205e31782210c92191c322877107220c2c4f889f3192616742aa80e3102e5a3c4208c8f07a231fc0c98205127f057c0b295e315f5205e4f989f1078e0f242808c7e902b091c16c45018c8e19143b687670b3a0ca41e082072c3215ba18bca4707b607941018501079e24fc1c883db0c5e080c1ed827d03ca08843fa83d1102e15543be86470c8a196431b8771239220f4420883910fa234c435882f090a250c572859d062e20541cb83252b6645e49d6815f2ace2c1a40ac82f0efa088431b88152bc2502c9f386c5063256f457c4815aafe2bca18bc31715c22054a5c930695cb091448c89210cd25784a9f891c9287088448d892303261c54af08c99123d205e2aa877d044218dc074891b12322b841c891c924321c5441c88a5105e1b149f395d915cd1fd632486590c6e0b64334862f048e43647948fbd22a2169411e888d21aa1fc43fa8403102e0c5c228846f01d20e448e490cd1082101c4359219090e19bca1a493f8efa0884324877115ca0e448e48839107620bc463893f07a22c140c987152bc24c1c57b82df072e37849ac493f8c9224a4493876d05b218bc15d9219260e14d45829383268e2c7a280c2210c9218dc3b88941128a2bc4592839101d21554280968f108220e44358487090a24fc1e88b0f032618bc3d5921902be0594af18b00927f19245928945128624fc4a086690c5e43647948fbd2432169444685bd08a219bc83a45018c922c942aa8945128208843b68637078e0f24587862f0a024864580934702ca37b45974a478896291c64883db0406530464b862f24320e04185838518e20c94ac84c91948e080c55c83db0c924dbc1018b2b0aaa07941e78c8f07a233843c18c9099c30e5c0648f2099230c2c1108c7d18e2579c1fb4c8f81923ca2523c20307b619245958555157208843b88aef0f060f3c0748a4707023634ac78b0d03261c545ebd35911c22bfe29a9402948f080c1ed864916562bbc0748ab9079e1e0c49d8555192e08841fb88410c5e4864110876d0ee2338410281652a360e5c57f42f38cb218dc16c8669057643647de82f304aa291a595cb230616324255cd5a7167506160ca81848d83017c12f444b8d822cac6c086c11656328c1ed86490896080c0f28ab90ee208a469e839106162f5c63c8c8f079e064c38a85552392210441c820502ca31b464cc39726b12cae10181e507b6112c3608ab90f0e08cc59588af06162cfc5b385332586495a595c44b040607941ed86c115722caa5e6c0c9227d2cae1c8830b1656552c5e783cb2b312cae5ee8b2b18fd2ae632486470c8a1db41e8850105b219a431782472bae0e045e68789116216749a38d81194608a41858ab917ae32640819131879e347629a81ce99470c2c6514bcd8f0e08cc5e693a524ae22844218d1c979b55945e68afa9c0f4d1c2ce4bcd8616552c5e64afb861631ca360c44b07b6192410186370ee22bec3608aab15d62cd45608b09164246e41c881e91c0e064c38a855501d247241cb96628d832bec22583db0c92080c3b88787046644c454c8a9d15422ac455281e901d21c540c985330a9e1b04aa55131a26207a4acc5131961e2b1c595c3c92b312bee22583db0c8e19140f282030eda0f4416c86690c5e091c2808d8d16562bec5558b3515820f3c9754b2b96562a644878ab1274a0f3c2ce90d7268e1532595c8312a96559455b4831aaca2c02280c3972b1d112e1ed82031666112c9bd95a70a02523418592c318f914061018b3326f6569c29994c1192e191c32281e50eda0f44317859d01924d1c2a68f388897080c5998233192e0f6c32486470c8a1db43b88ac515de2cec59183cf01d214045868b3b0e2a2b140c9878f079e112c119854f294e1b0692b83811b1a4d6444a450192760f44317859d27664d1c59643db83ca080c3608cd5198a20c428083e3165632b411b83db0a9207c4b4c82d8965708a4ab9889911a61e1c1f1912905b2091c8f88867071657e4ab245018d822cac11b8203225207941ee95a505b2185c1238501059e005ca8185ad18df526cb334b2b8406335466283910d82079430b83dd05b2080c6568cd5198a20c45958c6f059e005c123963b0f0e08a489487712456219c1cb939703e644c40a095b3276e599c03a9124a72f080c36081e519aa33144188229195a2cacb1d83dd2456219ca8186c107ba16cc2669546a4571e1c31b922b272e495a915c6c70f0e153c44c88951142234c45288430dd21ccc8904c6f8d820f740f282d9048e080c6628cd522521db4a5495d5276e31ba595c2290c6e549451a483184061b04662912919aa07941ee82d9048e20c48f88867165632b411b83db0a925a640f851f18eee1db43ba8767072e590caf593b723f654fa595c22d0a9e1e24894876d0ece18dc36391f129421ab4a54922b0eaa2cac58554a1a76e55928f8c22d2942176cab248318d820f740f282d9048e080c662912919aa45f44188cad046e5694433850123e22c2c11583cb2afd569611b81e507ba0b643b69696a3e3080c3608cd5198a07944188cad07ba08dc8be82d9048e44a443385012256540c2d683cb25d514063b6850129524edcaeb4831a2fa0f743b688312baa))))) (q (q (q (ReplayFast.packedGroup 6 0x3384ae55011a946195a64cc3c919313a1e5e283c918613a167018ce29c0f0e7c19a956c9bf719348d096829bdb42a47558449218528ee51d8ce3195e335c8ee95c71921374ea5d8c3c9b034d0c6c08291053a3e626c0cfd50506408269ed56f1d0d33fe75890d908924332677c2492b11338602a80531fd9334602a80532021333622290709997415c82c84451d1d32e61e48a24994741a4838844320fd32660c98d7e992f561427b4b4187165792582cb411609319e3628ddc96830e445a04b99846608ac5c84abf97ea3a3465f4a479d0a2afc1c88b7c92c32e6452348dd832a149c769420392c2080c07783df05b20bdc633839711ba0462648c78d07f5319e101896107be0b6416382c52b5a194c32581170122024c57280270b2e0ccc63382ad2b9a1acc1a54c67840625841ef82d92b5a194c163865501de045c049809115ca1034a4a877118ce3b84aed8d2097330e445cc4081810206324b0c2030ece1db44b083df05aa528c15386bf16c9258630b82030caa469cad6865305b609f407e876d0ee247049a695dd0c6648141ef92dd019e0b549f194a304c2098cb328ae5081a009c2cb851f09da0ccc4b086bf06960e041ce82a92996292451e87af13f5080e3188202991f0f843b687672a9131f6936866098f308ac0c34c77996e0e145d54c71a5124652101c61704060f848f180d501d6045c16c8cff059d080e3b6876704060e7435983df16cb0d4c415c4cd0ea9080e96e863307be080c67e86172b9a4514415807518e22d94aeb81bb23e12d96599863707020e5c5b28c7718df1e3495883fa96cb1e3c8ca883f1176198c31b8381232a2d9435f8c6e98ef33e465b8bab0f12059496c4c7181220f7c11c946b05b2576c67f922290571dc4b3382b3269a5774b24801b04ce01c4922859d047220ac27b4c6f87022ccc3b6876718de14843aa8341166631bc29084db09ee12acb3e4c6f8f1237ea633c7670ee20e745d44c0d8f5a48c24a8c391070e25425f8c23317db1e3c9404bd78ece1dc45d4c6b30e1d197e3c6865f24ee4a1a5bfc3972ba2374a5b5c3972ba205d478595b317512d9641f88bb16d62d943c786630a6230225b5c841107e466445d925516cb33e45a4c78d0cc52cce119822b044a2d22595cb2b07960f3c5f64b2b99960f246034b25895e13da590c2c5163f068c1eb83c285e714a417947e38e2a064c3f14b0f87be0b14194921c960f030416c47e38fc61cf2582cbe7070a2d3257fd51906652bee115822516992be6199835095e71ab4af54ae587be1db43b880292bd61ab4195835102661a4a55fce8519712af62e2954e9573033c06991dd259a0cacb1c4a47999a25c24a1c94307960f3c5f84943981a0f24668493faab20d4a457d63f2a0520c623790bc8feb1e1c90a8e74816b1ddc3ba8621059e5a6405a821c8a030c54b1d444b8b060cca1edc23108950c5e11391b7260d079618b81e5298a0f6a179c78307964b7c947940283cb0c5c1ed86490c8e1914318862f05e607944578abf01c633bc3be94630eda18dc185822f129a2dbc2ce852f24ae22544318485089e57145b641e585e608a41ed862f0c620c5c32486470c8a0794101876d0616140459988b1288e328c3c483910b3a0f74a5482d918f245441e590d51e525a3c238883b118e500a280c2f307b60c2c114862f0c6219a418b86470c8a0794101876d0ee20f7416c88150a020e44acc95732aca22643e887f52cee005c01196670b3a01d49d8815f127e0f2caf18c668feb1db4a5495d513a24862280cc971572167429794a918fa2dfc9e342f387b618bc31883170c92191c32282030eda0bcc5588aab121e2a745578aa5121a14bc3be82330b3a495c44a88632656571455442f383ca0c5c1ee881505b208ac1ed862f0c62080c13e82f30fea0e4428047f587ba08ac324876d166a2c84a5787f5079652a45844501845618bc31886690c8e19143b895732b32559444c87d10a0259dc00b80232cce167403a93b102be578c41883cb15e514063b694a92baa587c90c42f387ba205432486470c8a1db431b8c9716662ae45958aef0b3a1e04074852f2952515492b8b0d083222541e591b305e5112e06495fe862f0c5c31883da862f250c18b844b06162cfa225c20303ca0f6c22583170c5e140452383c7128622bc55e87150c922afc071855519de1df43b8822303262b941cb8bd695cb22bc55e87150c922afc2aa877d0c6e2b94a0586c716c92b96457877d15c92bde29a873c957f0c2c5b54abd86162d9a523c2d90cd259dc00b8c6e8a03192432383d1102a19a42808015080e00744ad80972995250e101831715322ac41e791b9155e0f6c4a18649154a15543be8a9d121a243c32386450c6e1dc431783972b1e1674ad995f51542057c55381930e2a56824a1c20307b619245528555155e1df4486890f0c6e2a7c6c686c72d1e20e4452940b0e262a8455486470c8a1db431783d11c0d0c5e18b844b07b6250c9bd8391061619245e98bd12af613bc5ea4943840607941ed844b0c5e0c5c13e8ac51576244448983910c922af4563822b12860f1cb47883d10fa54c42778abe928708ac3fa850103d1205e79081031d550c5e18b8a4708960f6c0f28943102d2b9629a8ae191c21cf24a1c2210c920e4418583cf239220f441d88c715ca250c00d8ae113b5) (q (ReplayFast.packedGroup 6 0x181a66dc5cd055d28d651a8cdaaae70c541868ac8aadf05a418186552ce9559ea028029246a0194181556595b60c54630500184fe0a4c8005559848a0c12aa7c01300360262aa4c22f20e901ae035843aa23b08bc1fc510fa21e447c27d911caa774fa408454a1a9423e1aa9bc77106f954a615785cd0bfd4a161178105250a0fdaa92c58b2c55546e1a983490d0e0ccaa8cc09900c2019c24b5063a0ba418c7d05517887e01ac8a554fd8416084406a94990fca055c9f554e78c46118a638c23318e1538e2fb85f10e3953862f985f90e394ac63c692b107e9532e2fe94c18f2e19b2407c5ab024e508a0a7c103101e022a0a4c14f00060522a5cc5cb0c0552be11e828300a65146a28824a917f113c31c877f0a521c4c32e88bf106e21ac28281ff090952a65db830d178d2eee1e58bba9eaf07040e28f56a94f16d431a54a19eea110c7bd549d985e0f245de53c1817a515c9e0802896fb0e341c18b7ca90f0f2c605526d85ee39ea679ccf319f614b46014bd7a4da2f5aa3dcce7079e2fd2a35c30d183548163109204998f1e5466354558daa56caa23c6d52b7d50f61c59536a86b1c94a7152d58c864b529e6c6d32799150e38f85429e171b6c78544b78bae53820b7c16f096d11f62aa847c9a8b16f46a24d0d84863432212c77d08494eb603394e6a72f1afc1a9477587be1dd435f8b649fe745cc4784cb39fe60a047d64c2198420e3c65945d18ba253f2659c383196545ce8b9837d0082576a9bdc3490ea20d3a972c6690b8d46fe3a9874f06a5418e1428fe6a05311cc7904b658eda1d9c5b250218022006404d47758c621dd2685d58325c933f658791dc991f004c00d809a990f019c9b14b999f523e9483447758d7e1dd2572d02106260c1c643477587be5954101859b0eda1d9c1ef875509922b9473d93a10b8e1dd430b838100ea1dc464784cd16660d4418c8b9905b20b3ca9d839f09e246fa5ccc2030b360e043b6876707be1d5429086172742591c2348b99099a0d4431984c915ca39ec2e3872f0c6e33f481486570b9e4ba451d86df1a164bf483185a926f635ca814c2490b36080c328968322da50dc19284f1073d2e6631b8b9895cb03bc3ba8ee10b36194c32a94950eda1d9c1ef87550a42080c2e3877507021cbc31b8771254a0b64aed902905ee0b14a7c86df15ca4ba497e95830b5250f29bdd4170d452b96ac18ae4a6df16d4a0a5359831a49cc1f953478b9e122ca4a4e7b80ca39ea9a1c46d1e65215e42b88c8a5e7472c73d50639f86402c14290ee905720ac83152eb88e641a23bac59b0ece04446638774a5cb3ea483f82851fe120ae7d182851fd11dd62cd82030082026c031806700ca04442e3810f070201d43b687670c6e1afc3ba839907be035416a87551056132459992490a420c642789029237f560c915922302ca06343e7882525e6312ca8b8c4ca053328c5cc47758ee20e7ca9d86bf0eee1db43ba8767043a58bc1bf8139066a1d540eb95f690571db43b3882b06a13f061c78bac9d0b08e48df47ad8f161eb4a944e719ce23f0414e828320512e667428b9918dd4b662e88274a5130b1499c528187922e2a936c3070626327a606c78b1819307e60f83c917713086620838718414916620839116ad48ae5af830d16a1488e607830d1851342e7018c5b16ba2d243c6822b1a162302902c5d129394686747905d05223f9a8b3c33906fd04560778114a0eb3a049435023984e0e1c62e4edf8bce17945d84d77845635da740d277169139c67408e71050a3b7a2cdc59b022d404677e82831e09391e72382851ca1401e77e82911de13f067ee82911f353e966b985ab007e4b927cec26b073d39ae735839e9f27169c7f04eb5852a461274ecfcf05223e5a73bc2991ced3a0e1a98e6b86da0d42731ce9d1cd639cc731828f1cd139ae735829b05023a0a735ce6b1d5d3a7674e82a5051a0a647ce4e9d9d3a3e441488fba9d3b0a7414190009cf7174413b4e6b850a39e271fcfa50b5216ac8374e139d3a0a6c7334dfb8cea1a826e9cdd31d6a39ac1428e7a9ba7374c7e082911f25374e141829d200d33368348ccd1d2d166e31882030b8e0f7c2cd45c78b8e33862d68602947712ec51d4cd798660f245e34bd798b60c3460b4ab995720c4c18389ea9573271418689a894770e7c3eecd2d09ed166eb2a8617040603f43bb876d0eea1d9c35f87550c660b5490287dd20224c5c2cd865723f641d4670459b8c664814101861705aa404498b934d27c6323c35f95dd2b5a03bca51811b043e166c51d8ab904d647d4a9a8ae5977a30bc1e48dd2947754d44d9459b8c66481498b85210d7e46845eb8399070213c42cd8e0314751f76319920505aa4d349f180cf01a61db43b386bf0eaa1484b239443191e5774b2a86170406030432a86511bf633f4a7e8ae50dbe2f5c1cc8381099a13c41a882490b3a1f7483a8d812a4e335c2d2824d0fe21fdc40288b322ce41248118e132219335ea93910b1f0e411c88c94871c7d1f7690a8e0319ae32bc55f95ab0fb9485674b907f089241a2572c65129fa1dc490a824915ca10cc27b5215869647c61bf839ea3431dc4a7c50118b9e53f4808513fabba4d3408d855d2c5541b68368e9d1d2a110c749506da0da111c2249064a0eb4084ac09342a043304c1868c3e99c33a5c7d4907f1b02) (ReplayFast.packedGroup 6 0x1974b4e835b0bb60e04aaf8b808a93192c5d88655173a1e342a48bb50c9e2d3457d83cf0a6a4abc5d3945d171a4f3ca0180c111c220bc99882d88e330c5483a464f8caa2e743258bb10e322eb42a48bb50eda18dc5908b8d0796193c18a8aaf01aa4d241798ba68c9f22dc83a8ba7045e14f40d296ab155d152638c8bad0eda1d9c4b8896f0c9e15249e347ad8c6633f2327c655173a1c645d687ad0a762e9c227864f08c62d34329897112de57ac86a8b0f241d1eb6329876d0ece25c44b78af30ea91c6638c8bb50a5e3a343258bb10c6e1eb238cce8d0c962ec431b937b0f5907ee2278719033a4b7c9a0888b03f621a4242537ba6f61db43b3897112de14849e3d3f90ea94dee746855f078e4dea746ce8d2dca2ed2746c64b17625b8c3258bb11d1a0c4c5b04e8d8c962ec49e38b4d2dc2528ca4688a11086225c46391ad0a66089c3c582612dd22e341e791c91d1a5bae1e882d8add314ccb73c3cd28055b8615d82c5062e2e329e3c55f0eda2c845c691b52dc20f2c9e356e58c962ec43ba96e3862a2abab70c64b17620c54557831316c22eb4297820317694dee3258bb10c6e46d483a4b7396e62eb418a94c517612dce297878124ae225c46387810a5e0c541858bb116e60f74317897112de4dec5c694278796500a9bdc64b16424c3c16293950e4a19b42e6915e9d9319d4093942697472ed429a8b4c87c30aaca448302875b08cc1f09647112e231c8d68895105e226443e8b8112c223c41c083eb061a2dcc5ca8e8d254a2c141d68b9d290a4b245d1937b1d92045a9bdc76d0eea4a245da96cf17193b26049809101de25bc95b914f26b62e3415d93cd062e4fdc3198bb4875b195493292b705762e340c99227062e0eb40a08bb506324dea746c0c101aa2c146e4ce8d1d922e345d38d7d87a251721f0c55f0a4214bc2988dc9176a2c140d2815b07c208d40f74133824e35742ba8d7c821b010c0994107820e07ec08655b38f0a20f441f88d3117656cc37556df82ca1fa2b6ec3df2a0534460198d11051235d2b6dc20f078135fe3c181950a5a35fab6cc0e325795b5e291844f268149ae117831501c649ac8a456d58daa5b4e192837ea683495c9a08504ada30a3414886eaab931c94ae456cf8efe500a6a1c5a30892350ab66d2d910be19b29a5c28105063a3a73bce771fcd062e0c5822b26954d160959344ad971694126525ba4b63f2ab64c61b08d13c461838f109a6b17d42fd859c898b131469a5521aa42087270bc46f1c2d20c6790883121515b1e2c785870bfd42be2d585a5215d3e4e2d18f928f7300dc8bd87b9019918062d686010c695b161c68bb08c0316242c08600ad8716542c38634ad83164c2c28634ad7f16242c085feaab3091caac56bd87d21e6c3258778ad771b441bd52618b6249828b0c78902ce4584a3c56b9834207aa3d1c7a304b95ade2df85ecad6b1ddc10d914aad6716b4a5c55a38b521a6c127527d8e0249f2a68c22b045e2aaa7abc6432b453c461c182571fcd3b9e7ab8ee703863c42120c241014a1e7a710c5a91c4237ea2b9c5b5285d15c605296b30ae615c4a6882c0ad67093c12c87f10aee2014160425984b2093ab58c533044e4dc2b57d5c32336572a443c1a5046e14f40f746b5910e21ea353c6b50d4e1672b56c3e90ca61de2b55c23501aa07c2b54d2190cd946be11391aea9fb53f48f156a7867a45e20d6c5cb087106a60d681a8acb70104b2d56a589ce4fb25bdc39116f54be639d92f92d1d5a8e0648d7eacf759ec24b5697835e1cac1e056918b9650dab44cc5d16ba309c1c58f0c96f70e1c5bd5661881616ccb3056878e4e1de48a586d308ba16720d4c1a90051458e1c59162a5f74bec1fb5685a82a045ab3ec49109261dc4b3dc21709d94b4e0d792d28fc70f343f147278e461c9c2ce566f8c92452ab36c5a90e6a37eab35c0f1092d59a605d846889171dc424584ecaccf1724369859caccb019ca8856638c32186c28b56618c36167222dc5550aa202ac309845a9ccb04941ab8e64acbb15442a986750945596e0598028884f15542a98426acb30a6ca47525fa4be59262a88553024e1292099c13300514d16340831c89af16ac26b44e5aa5a4d1427256478f16495ab20d457229558fe1f386d10ef14b3e31592ceac7b192ca654129817a04a2739c0711ce547162fb85f10b39449e0788767092d3b463cd86490ade082c24b4e8ba24e09ea739c5d7087939467398ed11ca23a2c2d48037103247148bd563b83264c1c9afd35f27fd506e2d4941aac5f03dc13c55f7a2a257dc23346898d1a1a243bc561f8da61de434684ecabff16d48a255f99ab24544afbc0f3229d1a162e682788d071a143418778abeb0aa490d55e982a2055c91a526381d2498a46ec3cf11b955ce93f82d52ae5579e2d685feabcb1b34365859cabc70fec100883d0fa24e12af0c3c706a55766117838526964e4aaebc62d2bd14fa611793e88f8708bc071878d0c721f0aae6c22f01060c449f4d3e90215572e18a8c90ab8f1924ae2c79b0cd91f363e6814ca70b08a49c25273a4e63242ae1c78b27b556fe2fe82b8ab671d7c33255a787224652ad2c1ed2b43030415f4dd98b4e224c33b8dd8aae703bc7705063aae630641858ad89967418c659829b051e3e3aac8c4392cea56262e98778ab0b51bc2ff5581aa52))) (q (ReplayFast.packedGroup 6 0x4eca8a6c0fb22995a2e19096baad13067c0a881ee888311040338409013a026c64780ef0086566473985d7226e49941698e830d5e4d22accd36726c60c0aa35c74b0e8a1de29a4c5b32ac9488e1e6950aa3070e64b5d44418882027289cc30b18253e567ca866c9fe753cc1be4f97987e0c3c609444180ce026c02293a12b62110425b8f971b3a460c78588f11f7735644184f97896e11047dd966f1f2e19b43b28ff30ec61dec9d0862b1e3211a427c80672b625a7c10f946b0abe159c450884307ee12dc7f980672b62521404d804300564e841e3885507820c841cf8f691f6e3c840df84f709ce04cc85f4ff387023fca7ddd46b08824d247dd922b045a2b9403395b1096e01d420c87312bb644e49d595992446335ca79968786420dfaaf0c4e709b553ce2e986db286d51ae033809b0086323c9d095b11f2e110425b8075083210249a495e11b3a10f48c1857f0b163c2c478946b2d0e48ac7dd94f324455a1e3cd96a8a9e70594363822b0f1253caa35c8f118ba2d74613878904561b1c0b2946b2d115786b508bd718ba2d741c8822b0e6218c49078bc518be312c1e7918329e23c2c0b28c26a9e73c34a35d2db0d2a57829a4c067274256c47cb8441096e3bf48c18d9d2d4213da8c1c39f0db62ed470391738642215289cc78b0bc24bda800c2270a4e487a7ddd46b18c13e5e2208f958b964882782c533044e49625d4c79117511b3e2e986cf286d3bf680094f31f753bc69d084668a1314243964e1d9f2a3e5c23784e589ca09fc77e44e59e0a0a5c77844df88e611bc70e444189be019c20484410f2e59bc33691390b9652aca1b80f11e32186cad893a1191e0464106968708d11106b59844101e2019c8f784df013656c49d080450232083427287050e161be4278843f0b12173c8a5877908d22eb4288c51109b51396220873100ce56c4b508b3317ae12dcac184f1245612dc0338075083210fc9a485d302ce45cc91191830d921394a76444180ce12dca5584411b3a13cc03a8bd71a1648acb459173244605941c2951cad1748ac1c0951d02ca0e64911566f8c92321ab10c6170c321de29d8c16507164ec24d3c9150616269a689c57f1a254f0618993c0abd730d41e58c6496730c4459c556d858a5baaab2d1dd0b3a18748a7550d87ba07ca9e3d3c716bd521e1a082d8a903435c86684731e51333e30b861d25052fbea408bef079e333aa40c3c9290d4f3e9b39637279d2b0e561830b17b150961ee8350a3071b240b3918325894f3e8a882fea78f0c4455653c195360c545af537ba8ae0f449e0446181ea118259bd56506260c4459b5377a6ce45429a4cc4d061a30529a0c76d05fd11062e986cf088148fe91f86a09f8b1e5cb544f95a6823e541458fc4a6830a5c13f900c9f2f3e5c14b827f20313e5e7e7828b1f2d2ec62c88bb09dfb0a2c77e533786260c1c1888aeca66303c40758466a65f19dc18f4fbba0023e441458fbaa0030a5c800532d8c9607920dbc1b702460532989c7650ee219b2230c461229538562d58e14a4231d3cb1a520f82ce460c9f751b58c925a2a89ac0ef06053c66078966e9d1b038c93c8dc9a6ee570a67ed3132a592ed636d956c97630b248af44a180aa10143d0879f094250925d6c6230a1611a25d3c5f72bc92e8e094926508c92e762c585830bfd2e3613c885f00d2453a5c0c2dd0f452dce33a941a89c758842714b4d82ca5204a1e4afb87924a2a579c193079a0732474c6490866125a445c385265d21a614e950c89ab0c4c18a8adc875b13540f7435b85ba38120e7c8e906b62bcc95b81cf241e2bea0e7c1cf10d22ec4579896f12e218cc1ad80ef229e1874181831316c209942ce82d504c2222c5d683ad296a14c457dd2a51699222e077830307d2155c3ca888b054e045a579c8692dc62ec2474c3df039d22de2ad932c90d318c40e745598b16160c30241cf976a073c5d6855910d22d3429983cf291a225c8d692111b9121a62ac8aaf039e46d45b98bb48ccf14bc92c455990d22d345da81cf175a14bc45b91b50f02495c44a882f046a0d6c077914f05760fa44b8896f256e0b1c06a8113171a1c541d98667033a2e9c2ac83dd0fca4d44a4c48b786b60f2c95b8b8c90d32ed41e781cf175a14cc1ad80ef229e0aec3c092b72a162e322a4c68b0665073e2a48aaf176a1e0c1178869116e2d345d183cf2422073c9e7945d174d22de557831517620c445b0835b12e225bc4748b8d079622da474cb21058a1c9417f8265259d22de11b835b155e0c545d8831116c208bc3c1879b0aae25c44b78b8d11d20fdc1c088b691d31c541ad897112de20e441d882f118e199ca01852103e207bcaf48f18916f0fa444592cf04ca17cc158488b8d061a2c1a5486987ba2abc1178bb50f062d349088ba307a24f3a2a4c557176a0d6c1f4897112de03bc11c914f057655cc5d8886906262d8495b82c7171a0f2c2a480d5266e044a434c3c706b603bc8a782bb256e2e341ee8549976a2d345d19307226a5b3a1adc549078e192c5d8863706b62abc32ec22f0e310d6e1ad877517690d6e2a483c70c962ec431b835b16c20c4c83a83dd15f50d6e32e8b4d15f60d6a32ec3dd0a910d6e2a4853506b60f445c6464f8b0618d21adc655173a192c5d8878d0a920f1c2aa86372806238447488ed105e502c45d884327ce) (q (ReplayFast.packedGroup 6 0x59c0b085411402281427687132522497436188a508aa097437486eb0b76129c34c93f0833305040ad818902ca260203dc22d0f02153c1fe8407081a209c03d825d03320594363943d2a3e4eec0c486e9048604942d082910b7e014c0a0802f22ea136c3e285210ffa04744519257252a0bac44a863f281506663c0807b04ba21f41168407081a260447f815b09b614842a09257140a225c4308199024e00bc0a687c50f9221bc42584a727de39d4a3c8e5b0d32351423a425d8cf21a5c3744199845a1e0492b8895110a1024205840d0312378c0af81fd14024a44276844f13f61dc44fe8085093203c448f407b904e08b42038409081a01ec0c481651302056c7bb8f7d088a27ea03dc22d0f02153c1fe8407081a050401784db0a42495c44a88a104ba048c0a687c5023a06642ef819d03360bac47f879f00f627ea175c6c7287a4cbc374419987fa102c20692d30a82261447e8981033213849dd425d910a1484017840b081a49742ef92d30a82261439b898128161baca1e96df27760bac2dd812500a20a4412e814d0f96200a2efc40708121034502951f1472111c22490e48287101c204840d12ea2a5c116878708fa1f74290925711321f4441388d3028626dc6968a15149a0e2ca1e93b12a3e177c3fa81891bb2111c87245df88fa1e1c116838b2762547c3fa8189005e16844394143881610340a18195032629fc9698a30828725d41168a970f0e1f7429092571132234c41387d1084a101c204840d10ea050c4db84dd1a5a2854526838b287a4ec4a8f85df0fea19dc22384490d42439472c88c2936f157c27b4875845a1e1c2909257112e46b444c87d108fa06247698381078e37423eec97508fa2a5c11684250abe101c204840d09b605040ad89a510ea22643e8818907161f7450a447d881210340b381652e2d109634a842512ea2a5c116878708fa132c8698a7f136e148c92b49b79132234c1c887f488fb109454b89750d2a2694265847c90eb1e1c116853124ad1fd63c38409081a1fd223ec787045a1024206839108fa1fd63748e750d8e5c5a23ec8d911b6466442191e507ee58041e48a30884b1a5423e84cb04661fd443a89490e6e0e442124875881610341e7954b0a663dac1c887110e26145c4b247f5881610344d083cf0a663dac38887130a2e29ea39dc409081a26dc69689ac8e6f102420686c50d8e5bea33ec6431a5d11f623e8695099614bc86981410f020f74901867d12ca243c38982311ef119f63c0822d24ae2284421889b0f7e225c463889911a605041ee81f30182480c869873703de19f41058a7b127a1cec98883cb13de41ac51647378f0208b492b8897118e434c0d197448cfb08b41ee81f30182480cb758781081210340f7820b07225a3c3fa86e907961b0c2768a1f125a41ac98889de88fb132c23e815b0a5e3e1223ec6950abe1034269847d078e0cf41a187372df23e2c7b2812b1ed61c4c43a867c9ed75ac49b8822d12911cde3c08409081610349b48517041e1dac38884ed06f65ac44c88981129226840b386c5071608b4abc447d8f02157c204840b081a1cdc7b68f6b1ee23dcc29996f512924da428b822d0322083c108876b0e221db42768499132211f44c647378f021a542af97512df21cdc4a48995045a1c4c7bcd2572402225a39bc4091efe101c7bc87810d2a089c92b8899112e234c46387370eb61c4c53d86e90dce110cba9839312c95d4e2038f791c2a3d22ba8c40b081a4b4c1e583cf13091c6631c871894c70654531574f8f1e1e0c5454cbb844a1e3465d574d93ce0c345414cb999722662ba5c68122855d260788498ae8f1e0c9f457458e6e5d0e38a871314415d0620d92d4ae7f1e341868664ae7b18e431d973b94ae5bb44f357398a8e2632b9bc54713415cd62a3898896e700dc5b957338c760c346065731a38e257ab97c63b14b5471e22791c6ae5b28b49698a7aae57287c9698a64ae5308940ca81ca8e771c4c3c1873a842b08543bc572787024c7c47a55098b565422411c5a70cee4d1441188cb0d3d5066a0c9508a63f1b441bc514382560e8c18f914323a523560d183bc8fdf08f401b80a7263d116633a85a9047a00ec46a81270fe21fec43784a70952108421187ef08b21e7ab92ca8b0a5229d2b91c7812c0515c601b8570ae431dd4941571f936e106c4da56db86420de41bb876b2db51b062e286c0ae3b34b4536571b84c20abab8cc4451e615c5e50a8d2d14e15c0629085330a4a5c02659cefd196521962918864ae2b0f749d157138812102cb7156f9adea5be44d257118eea4adab87c96525a6255a808c40b081a285c9698a38a00f401c14e9010ae1b1024206816502ce5c2e5048d2d14d15c2636188a4ae0f247c696892cae0b249400e8407002a1024b81c097262d5c0648990d312615bfeb7f8a870f162a3ab7fc7850f0e2a0ab7cd6f915155bf6541852714f15bee4c08d2d13215be62938a7e9ac7102c2068d62adef1c5478256f5adea14b42998a74adeb2664292899495e7032457956f382b6136ab78c2c505b107ee29181faaddf14f486956ed8caa102420580fb09315bae107820903dd5ba6b748311060e246ab74c917061626a2b72c4090816192424c56e38c921242869c1a526d1433e2038409219e434c2228eb2adc30ccc1a556b38eda1262b55c2330796) (ReplayFast.packedGroup 6 0x483c1e387cf0fa220940a187950a8a59543aa87110e42229c2be87ab01b6120424c8a1b079226322bec1950f45050e4cc8935032a050c3d5449d800a066403b839102ce1b142a9872f07fa1e24115818d1e1a483c8b287cf0fa21f542d085bd10f220f49eb83fb093a37ec46188c511661ff43d285c10c7a179c221860d0afa241cb0589088c1b0074203801508161c5c453860d0c7e3aec8538d6101360a9c804463d8b7a0ff42e1827d0102240c4518717114e18f451945c18f121b142a983fd0bc2196c4548717120615f2002c7370d8a154c03b872f07fa19e43e787d10faa21e441e88d927ae4fbc24e80550fba03f41c8878904560fec37486eb054616842de84470b821a8446188c9118a1ed43d2808d0b86001431c88a30e2e22a23eec87927ae12749f786c50e5e177c3c4839107f61ba437582a30b42111c35088c50f4a170c18a89248cf301dc35f816709ba101c2068391248e050433c84da8f4706440ce898501ce54f418c943d130117062d085c111591d6629f8d628e6f01dc34cc54b080e103435f96f28d2f08d406a81148cf3151427b45df844208a448945bb8b2e16142c9858d0812103436286c7237634b44a944e1845a585224fc5332415120e1e8832106910e2653096ed13e507f632195ee81031024b76948b157101ee1c7954a80ef01ec0408389133201dc53a81978a82434a03bc08100f60e244cc815b15162a1c4b484f92e4a120c1ee89990d2a25a400e801500ee03540cb94990136012a0cbc2350b2e009c06a939d06a2551c199407784561a5427c972507221544545877d2e1a241c1fe8935028657344df83512a8e0c64504943d169a20a40cb819b0faa20dc0c68189005e01dc3ac81fc89070e4438984110efa1ba490088d08823102420686c50d8e5c2a1c4c08107121044b60447d87a64d9223ac5530aa22992212c5e122c5108ea818498884310242068ec709f63b1220fc4070812102c87044118812102cb8984110842244c49289292dde151c2778931083e24b2210d7130812102cb0693fd131a262429c84ef132a49c44c84411ae26165c2c285930b1a102420584111292256c4af84ef2dde151c8dd8965083f106c227852921ed104607e9713003a0ff420380150812102c206809709de107cb9c898d14a2241451996ef02b6021452985291d9e3b747638e5f1d7e115c22a849f093a1084211803d08221fb220fc4070816107c4c497352dde28e4227852921d23b3c0418e151f99107e203840908160214212841b083e3ae4760973708da3b1a212c4ef08162644b77854714ca113c2948ece883f021411483912a990e26040801d080e0054204840b081a25d454b89a52dde056c2a38a7f09b61a542778a4d14e20e2454997132c1a29844a28097083602142278ec087131b14204840b0f0a178437388d911ae220445d953114c25bb44f993f52d062512040c07b080e10240408a8b12ea2a5c110847d07221e241c48945083e2a4c2778a4d288229c42f090ff22c9107eb8993fd2ae6298429c89f301d229fc3218a6287135b04b898a6112ea2934abd84ef14e1050e07180e12e75020603d808109de050c1c483cf0f06089429a841f039206549c18d1d27fe23ac060890f106e5a84b98441f881610342129011083e4b4c5169609143d10961e787830a6a4e0c47588ed106e210cb6091c726c25c4c1c88a5c883f4044532960914f50e261e787830a6a102c20691ad0fc220ec4759361270607241c8972c8393102c206970e82871e0c29a81430fc223acb73414380f602043c182250a6a0e2457981412d825b9c47088ed105e210c9f3936106320e041a784cb27fa243c1c8893c81030f3c3c182250a6a25a4543839107ee20ec46380812dce2892040c40b081a4b4c9c18a7480f7101c205840d0abe10940a1807b0366020420f92d30a9a136c0a081c92c1e29ea20fc081028601ec2998781044e495c44b88c7079e584ca018a2c883b0c841a64389879a48921b5c409081a27f46968a5085d71024206970684bb089c92b88a10a9e102420691712dbe059cb8e8a10839314cc3c0822724ae225c8d688dc8103050c03d84250a661e041139257112e46b40d9855f080e102c2068081121e2bcc064895725a625942a681950392136a040c40908160204b41895e810314cc3c0822724ae225c4638895110a102c20691c712ca4b4cb73895680f7050c3c08425080e103403d894902b6136c290854112ca1c4c040895f089e158444a8863110a4cac96f894f12ae0f4c3c08561112e2184162930305b10206b7689710abe153c204840b081a13dc696856112a6225444d86c70f7e229431b849901b6084410580f1121e08c4040946302110206060971480f7050c3c08425080e1024205840d045a01ec4d0815b09b614842a0925714f6226444a87130fa2209c431819914da34b45088a49071227240408a5d2dda0974b728499151e18dc0f28c0c84bb10242068d2d142203c449e8961272502061c48165121608b41fe96d72656113c0ff81970336120c242841d083e1d7c1c2836b01021e8a0ccc55f29f501ee03d87d11132535203dc143084a1024206819900f507f60a69175032e49720cccd2d136d01ee4b0822d0f02153c1fe8407081210340cc84db0a42495c44c889511a601ec44293b1031a260447f815f03fa)))) (q (q (ReplayFast.packedGroup 6 0x1e1c4df441fadda16142c680152ae637c44d98603083d0bb600286d10e2e0e341c082ed2d160c84b12815f041e4c7c13089cd0f6e13d44df47b78f06103420592d313761e1eb01897907a623e2176c2ed0e2e0e040028321263e0954b45815f0da25894115840d08164b4c3d1974f0f0e4f6c44a91b30f9e278cb0187b712f91f3e18592628f0f001436896252d16057c07e840d08164b4c2048d2d08ea29d44588a8b0f0e26643dbc15b09051ebe04b82b885db1c5c1c683810e6e0014204840b2d16085c3d7800506424c7c12a968b041e057c3689625081a102c96984091a5a11d411589dd14a629841858787131a0f4c1de82bb05da204424187d10282061c0428a328f0f06546c84737800a5bb43c34717871a08ac1c28381000a1c5cb76873701c627f43c3c9b504c20c8498f47378e6e0e143c38a090f4713d400247878e6e0e14115838d0e2e247c9348a0d2dda27f43c6840d08164b4c50281ff0ace2254442844f0a464a4483b8a1507d60f5486a4737870a08ac1c687172dda07fc206840b25a60e0400286d10642589498f826123e627344dd89170f061c4c39b95732dae26fa39bc409081a34b40028321263e098420592d313761b44b1289cd2dda005439b8df11366107eb8f844f083d1cde4e285db117d1c5e1c080050cf21b4439b96250e2d1cde06d84090816038407187af13b91c5e33c83810e6e1c5c00287a30f0e26a23d1c0db2dca001407489b50f0f563ca6547178cf2036c1c0840908161c5c3d1891b0f0e1ebeac784988f4700142e0878709ea279a3c3c00501d213d452b473793e62514074878714c11c5e33c83810e6e1c5c4f580e914b61e1eac780e68e6f001436880db0812102c894891b2e02482c07483c712525accabb471783fe103420592d30e2e278c2929255112a2214948852524aa226c45d93b3089e0fac4ee8b490c6e039a38bc30d0dd718ec2978c0c8cf3102420589d101c203a448f968313f918f64a297230c79196e368837c8c7b102c206893125a6248a306c40b081a5caa2efd23313620c84b9341c9889e07222e0c40b08125a0a2ddca1b2dda27522b1c409081a287c69689f68ac31dac3aa44ffa84e490492a44fd84522d020c2c1852e5e2772212d06d136510861ef835288231e14212425d872208acae541858c72190c4f54077861a0e1c8ca4005800a104449e897100ee1d6453d81850ac213f4543878f0842297407193db09fe27bc99a825d1341108600284fd150e104449e96ed13de13fcae1842089ff0014208893d09fa2a1c03b91cd0c622a3a27ec077030a158439083c7093b1e54b294185800a25c4208893d0452061452e96ed13de0c2cb898a8f14924a1c04288410f822112210d713151d06160028411127a038c2108185150d10860028411127a25c403b875914f6007400a8409081615142778a6d1492025c042841b08423b020c2c00512e201dc3ac8a7b081210343c794bb12c234b434c8a6d030a2682208c00509fa2a1c20894bb09fe23d2208c00508222a3c27e8a87093a27bc93485608823001427e8a87093a27bc4b8822d00ee104418989c909fe52ccb888561800a01dc34c920889ff001427e8a87093a27bc03b896104c21dd489a44fd890201da24ec00500ee1d6453d84090f1e4e7c44a886308220c34547948b26562972208c0770f1e4e7c4508843000a25c411683f9232a0f1c1c089610d7e1a641a58321241109760ca852704b9050e4fd8085123d001603b86310812103424e8d2d0822050c00280770eb2102ca20967d09fe03f43c3875909fa53542b0852312c913f63c3854f0eb2101c204840b081a226444a87d10b824c5c03a856312ca16ec4b6895f0bc218e4889910b09fa22922b1c75908164ec45028a0d0ac627f22e0c89510c62264469878712b627ec519816507161b1ca97951f275615f4b68802f0f5e1edc96a44ff8f0e153c00e8407002a102404b85c12e0a4c5c44a823112b6291451c89fb1466218c0b286c70c72038c3d584ff11491706a6a92e7121d15f6116924c8ac7535444a886327be113c94b84cb22160804aa2910c893b13dc208c0770c62001403b84ef146e5104663801d080e005420482392e05050e0028077081210342088a691a5a28244b4838b0c625bfc54186991332050c3ea88d90dd6178451e414392d20884204840d1a5a28240b28407031a01d451e9441262d039e204840b2e91001603b87590812102c39b800512ca25240a18863110a12744b4852701ce1dd42b1974912bd158e96f932b12ae4adc4a740e79292243c064890f0eb225944a480e711361efc01180151c960f1c06c93110792253cb788956893b001439b894900ee1d644b28023002a15142958481121e03640648f38890315140ccc79527f5050e03b875912ca065435f8407081a22543ec80e712d2151426d81410a5608943ca81cb078e1d54390922712ad039e3c391e4800b1cdc03b8759080e10340b386bf000a265411080e70f9e22540a184db02820e440c441438eb214842a2856314e9039e03b87590e6e00144ca822102ce154c412887902861eac0c88193144254f40738a0506320e2ca34414380ee001426e80db09ee1d642c28409081628e4a988a532e261264b6e9654800b01dc35f81670e6e1b142a9840908160664002849d0bbe1e241c894f1031a) (q (ReplayFast.packedGroup 6 0x4a1c06d8113197112160028659080e1024adc974d20d90dae1c0800506d61b4435c8485071a2a0c21289be890b08b4204840d06d634b41aa818502860bb41c0838d0f1e12144e2873b136626c4a4581672e3e47cc0fe939f1352226444a80ef0c9621f44178863297a044c3ad875f12f2121c1e492f0890b001435c86d1084a5b0400286d10d721094514878f0eb21a6453c899d23ca0f7c3ed44258f2e17f4387436b830a0e04002838506d656fc5064187870a28220c2c14307020e141768597004e007400a809b030e0ac40c287a3084a55041998a0d071249fc169834a884b08ac002801d0b1a1024206827b1a5a1b445d4974f07121c3c3b3879701ce29145358a5b13d607f454141858f4619640c38015003a026c1c0800504560e141768185144a2824b9e86d12a822ea4ba68a8b079641d20c2c2ed02860e0400283890f1a196411584250da255045d4870f0ece039c0c28567113622ec24283eb0cc512165f6830d13aa27cc38a878d17da0c3492c96ab269e14844f190d312f91096176838507121e3411583810b2e009c19989f706960f1c1ef83dd142a4d3c4c043898d7200120cbc03f2835061e00a801d0136050c1c0800504560e1403a82ed0b2e009c204840d0bb617f41558701084a1e343d1819707120d2c1a98333028234b432d815f030e1f4c3e8885d1176226424c85672e7a19921c4c19704560f1c1ef83dd0712158c5128cfd17da106c18685ba87130f1c3c6822b0b2e009c1c48333141228544c0834f0a66064c0a0921e87130f1c002822b080e10242068d2d263e0c6419d84db0a4212145458a7119fa482c20d830d071112163c6960709091266115856714d25d34b76926f14ad1216acd93e705762664a51920b061a25f20cbc78d0456001450b89fb147a4c7c32d8567032e0c640af8899112a1f444178c7902820d4c1e383df07621c545264425800a10242068a45141a34b4535842508eb13d4541442580ea008c2c9878f084a0b3cb7694c314b510962c28593294627ac0fe8a5b01ce107e3ba863486d70e141c689ac85d7038c91d93da83073ea4a2f906882fb4d2c73b4143828605f41c68917010a26ca0bec17d0286007400a80970b0a101c2c684090306180c55c838d0849060e0a1817d2466007400a809707020014204840d070a0e34b7489ad13663a54696865b2e3e085cb72417d8286007400a809708125bb41c2838d23e61cec48b89b3083602147614143803a005404b82ed070205f41c281832e36050a0c1d6ed003a005404b8409081a060c175841f06d634b40718474883f5bb40028a0114a21b4497a8a6b062a1f0c2ed95b88307060cb768005083e248c4fb8a1b0da24bd420d926b1451107e0c1822b2dda007400a8097080e1024205848513fa247c071841b083e3ae4760846f0209121600e8015012e5c6a0c1c22b2dda0014204840d142e27ec4928a331a5a1b4497a855501c628dc0cb8a4502ce1eac18a849882fb0bb4204840d090a34b40be8183142e24944ec8a37032e08a4070855302ce1eac3de943f0215060e0be801d002a025c31e8381000a1c0413e8183000a1b7c203840d1d323a4c74f8e671c7e19e633a94188c7b007400a80970702101c204818320d9183642292e123d1060e00282b90bfa44a20bec17d123602144ec417d803a005404b817d030644a420384091999177e3b68754830700142fe957482fb177c12a817d0306102420684851a5a0bb450b8925146e03842a9860d148a065c1028813287e498cb898a32832f06740c98a39032e2622306c0e1061e18ec178881323320814ae1819d032628f451c96ef1311177e1c0801d002a025c15744998f7a042a242c2ed070a27dc0a1891f13a219e4422841f845600143de87bf11364f7450484f31402154c0b387ab033a064c50296ef13010bb61c2838d0e2e0bb44d6841f123e11d44e887a314121e3c0a1941088eb0014b7689fd08ea58f45064475923e08ac3c6831508ea28249ed889b0f7e050c0854475923e00142798a01028649ac20d89fa883f103420592d3070a0bb45028551071a1c5c11583e507420e040028027003a17044fe841f01de49a450684751412155c279823902ee28044fd821d02ce49e40c8886c88eb0e14176840d08164b4c50285c113fa0e041c683a10e2e107c9348a0d0c7208aca96889510c6113c242441f935a001400e858d04f6274420f8a0d0bfa0ac220fc5c113fa08ac002841f09ea282220fc30d2a5a22548d9886324c6371c96a93290d82201c8e942ed85da00143688717081a102c969838108125a2cb12815f041e082410b841f0f465d3cac7849912521cdc5298a572c06263220fc00507020e3438b82ed083e13d40028321263e0984368962508121034696822b08164b4c1d0974f08ea278c53a860d03fa404223ac00506424c7c13082552d16083c0af86d12c4a0e8423a8945123624d429286430c7a4954489889507a646ccaaa83bc88eb001436896252e9e5a2c104820f02be103420592d3081234b423a822b0bbe2a2c389873713325be40ca83cf0f562b8239bc3d301aa4e8a2efc0050da25894ba7939f000a0c84b45815f045622643e883d109060d2c38081412be60ae220fc00507020c8498f968b041e057c368962508121034696840b25a60e842ef89bb122e273439b8783083e) (ReplayFast.packedGroup 6 0x1fc18681c9030e009c0b589d8830f01e43c58023000a007400a8075013644941ce81410d720d4a013c02329760f1c03c86590b0a101c2c68409004e180c98b89b2804f01e432c80050b2e009c2c2839d05720abc0c3870104c25b820e4c079061a253c95282a30046001400e80150816026c4a4839d0792072485e42a382d6256a0fec22b24e6491a0c2c5a7082905ae0b582a28103001427884f514d201e4011801d002a1024205816b0546026c04b968314ae106c43f8081216905ae0118005080e102403a93170e1a0e2422290a8828708c498d40818736282203cc07903fa00141ce808102862914158963d225d050e0118409080e001403c839d2b1a02060028079073a008c20385fd0e02291404090b102863d9c2038005073a008c20690ab0816429c20490a507fa11647da4143800a01e42fe84f5150602041ce8023080e13340ad90ad133a5bf429987591525020600280790bfa07f45068701073a008c36f84090816103427884f514d62a0c4b686c902d608b404090b3217642dc96286750b4e220c43c869f0fae22544618189246221bc681408183fa001403c85fd141a13c4535816b12da13d45418a4500461114a8e4079803a005404d81fd00f2050c0c2808105da00742c682790b0a180c6c042ed86d6249400a801d05d90dae00e858d04f248a4183842d13b102060408185028601e400e81fd0b1a09e41b5842d803a005404d82a286d7008c002840913f62494a45922914662764074864304ae0bc440891b3104e20e49ec88bd146e13cc51e40818b0a16343018a45003a101c00a8409010106160a1807906d60c4407e8005030a109627a8a3c86d701e400a801d01fa0bb604c82a3804600142038409262e1c34755414380f21024002801d080e00544d9809b262e1c341b5407f80460baa03cc1fd05da01e40a1807f071200742c6827924520a8c243840929161212151c023080e10247fe84451ff501fe00e858d04f248a44d989fb1e22276203cc2ed003a07f42c68279000a1024382870d093229144d9895b13f648a403f807913b2095c212901305463fb2212ca4524522764204948b146607f44fd82571206101c2288425201a1684216442583fa27ec12b80050dbe10342d3842d084a4092216c2570046001436f85bd0bd20a8c45592630f422044a64842c88a3001436f83fd080e102c206901b204e40ac807845108a616f42d185e911561284451449980ea0014386840708124c5a243c089129e095c4a94485800a13c4b8f41fd800a0e640fe42ed85da252c243895a85db0bb4492808313650bb60448085122d0bae3c78c7083fb07f41758143938a25b4011801d0b0a101c2c680150812291404d86030112050c75342eb83fa0014204840d1a5a1214176865b24665bb41754487810e243a176c2172dca10242068d2d05d747fc0118409090e0bb44a5891713665c7c17542ed80461024188892d121e24a41768924890f47fc01184070812332c74789251366020c4ad448583fa007400a809b090a045c002865b08ea48ca242c015003a026caee447585aa49fa176c08905d9109633a91ce8713008c20490b486d7008c75542eb810a3aa20fec2eb06d6170452d82eb12da2914204840d1a5a29ac1c487a315061e3c11581fd2e3627aa1c4ca6b02ce001403a8475004654721b5c2eb12720bac4b68409081a34b4535816700461e8c541878f25de2912176c41b1d510bae1b5800482873aa42218eae8047050c01180050dbe101c204840d19461c048408fa920f641a433a81968103026c836402381020bb401183111295020604082ea85db0204002802305da17f41c0801d002a1eba176c90f062a25b2175c023121d020601182eb0102252c183894e81030bac01180812ae6252c189896c81030bac04083f107de050c01185970b0a164c2c68409081a252c4af896905420a7c1c192f712a6106c17642eb800a13d40a1802305d60e24b76895f07e210944b680ef00ea0fbc1f585970b0a164c2c68409081610344b4952d1132225442d882f090a176c155926f226a0bf48dd877513fe0aec162897512ca5d0c9258956890b0fbc01183f1071210944b681432dda257c4b4952d113221f400285970b0a164c2c6954112a64b2427891ba884b49a4ab989570c6225a44ba852f09fd0e260118381000a253c186896d0bfa0ac4897836b8da21ae421242eb80460e0400282eb2b7e25b2176cd2d23750bae1f883ef070200141f580230b2e009c2c28659061a253c077811312920ae4157870104c2061c4ab833303260d2c1a783df09ea05044ba89690a66487a0c3d2b70b36540a0c2c925045e1e3c2b382eb113628cc3df96ed108a27620a1c95b0047001427a82ed0702165c013836b00460ccc0c3822d2a5a225c8d68385071227dc1a5834f078e0f7c1ee8141142a26040c985331da5008e1b5865902860bb41c080050b0a16341aa86d10d7208ac1c68023137e180c39d89b313622ea4387952d139a1d9c44a83cb0e2a039c417886317da47cc55c92f124f1008e1c081850572050c1b5838105da061411584850bb60abc130848707d60c344ec89d500460f7c1ee89f32dee25f2011c0050d72008c42a835301aa13344be8531219d121e63e952c890b28f424285db2e7a1964157825504c2279cba6973f116a23048d9884305e2))) (q (ReplayFast.packedGroup 6 0xd8c282c22f0456243406a894686c7092434a8351031e0d8c0ad897e86c7472441e87d104921a541a8814102b652c44a3418f902a03049b0884110761f8446385350492063c282858c83f7071c1248245048e40dc82682dd1fed02660fd81c706c60c1c04c881501aa51f482f409986c607ec0e383070132199451781c7060e1eb204cc01b048a004c7f48fa305060264748436383f6071c16d8249048a091c4e589af0a861e0c36489a7122a3fa46d7902d209a038411786fd05d20ea44208839040a502c0af83630d860dfc4d546c9902a03043c180d512ee08949ea4665838e1e0c1e5892101c21ba44aa454393960f2c4d7450582824f421fac55326e50ec63c1942683f7071c124824701ce0efc1de81fb0e2206440d183b11396284c53e89a3060e0e0c112825707ea150c29585048a872224447882710864f648ca83fb14de2a243c484f315290fd61d889cb03f6284c1d081c704ae0c1c1248245048e3c443328fe88763092412383bd034607ec1d081c7048a0ec41fa854304ae0c1c40a86c91e2219967c78fe31fca474c30980ab103a202c4028f4d103e1fc41a286651fe91b260e3830701ce095c12294431fdd199642988cc8a870f3c4bf43f5879e25da1d8c1c70a860ec412b83f48a87092412383bd03460efc38881fb01ce071c50189ab12fe0c1c11285258a5a4bfa1d8c3b107eb092412383bd0346039c4dc89770f06089436443b181ce092412383bf0e220ef40d181c70762264c183878307060fd441e883b104e231c9ec898f0e7a149427789968763091c12483bf0e22071c29a8307044a4bfa0fdc249048a091c1df83bd0ed654e20fcc7810acd071e0fc81c70e7619941248245048e56b4a0291a305fa1dc431b876d126e036c1089389078a1e2c1198921123a153c0fd854307be25041ac83dd12210d6638a82330a9e064ca468533112a52d441787ab06b20ec22a1c249048a091c844903d0f46400a0fdc921124e0f1c3a083cb102a2504a36854303f624ba39dc1f90462071c39d8759062a2fb40e381f90e761d6418a87ad8492091c82883a320611d663c786650f5a1d643d783c707960f24548899b102a5014a3686370a8607ec53b47afa80a1dc49c48a0b29760e144b5473b838e07e439d8249048a091ca0291a305fa1db4b0b8a268f5b199412282472346296239dc231062a2fb433283c70e76286440a80c123b107e60fc81c70cca29543ac8a810c7215541248245048e56b4a0282fd12661dc43b680db04224e241e28a07144609241228247062a1e34117905120623fc43d1c3a90f0f0eac1af836123bd1d66122824723451d5e4cb83c914451d0649083c912211cfe7288ee28e77092412383bd077e08443b695588e6f401c7238e448e2f1c5c4c58719845e1c6238bc0c92db2362c52f46fd87964472374c38d2b99199607d86552ab107e61238245038e0bf4a02820b0ece468c2b785452d85071e12381f912f6089433281c713e21e0c1e782d90d9203044f080e727aa274a364c2470d330b640608d1c8ccb0f1c0fc897b044a092412286650d321b244f283df13e21e0c1e889d303260b5cb738ee12d42576c47088ed01b6276c41788430aaa4f9c1fb87ab07020d641bb89ce8d931b241ef89f08d930f1c1e889d30e2a07e4782897a8d3319940fc897b044a246406481c713e21e0c1e892ad13a5071e31881c68ccb07e44bd81c70a6a19920fcc1c70d3227940fc852126a51a660fc81c70a5e199631889f083f30f742e089d3038e166c48c822f03f227943c79257112e231c318942713e117a638a92fe83f3151c4eb80fd0492006c1238013129a025c0428e891d660e8c75141c7849217a40fc81c712f60f8c33241c783f20f544e985e913d21e34124822503260f241ef8351069605041c083f710821f840e3463d8e3e1d520fcc9f10d3225ec1e782250bd2092431e81f910821f84364835102821ba44e980e713c214b4b9446e9879e08940c981c7838e030440a46c993e21a644bd863d13d20f444e9822503f21c5441d88c7079e1e3457b463d849209141c0894d07220e1431e89ec8d3317a412483dd0ccb056c1a8463da63e273a2f4c6bf2d851706124824707ae23522ddc5312415166e06a88148b2f09147f440e7835e039a1eac249048e0f5490e45938f124fa20bac00501e20f9c0ba86db2d361574b4a80af023116363a087570e7d161611091b727cd158e00287ac89434ddca514499800a53f20c4c6c702ca1f4441388d3031250f4374814127a5121e32a9636890b173415591fc88b3139c0b44453a8f2233c9f744518de21bf43bc442d81664afa212c0550b8a0a24706440d99ce2fd42968cdc881716ac2d18fac881341ec8408f5d11ca3ea2203c6cd0bb10ff632483898f2e1c34336436ba0ee41f4236906885db00143928729238907264888977010f021c4c341879dce48ba0b5c649298104ce79490d703823dba073c249048e1cac1e24081844e14c45e6407f974a205203cd33720c5009e0df8132804705d436d94f8803b4f049e340158b5a18d2002c00509ea00544b48015010200542128004802b008c03c801d002a01fc18a8925012e05aa011c07900460c4c03f4023804601fca5d83c70392039cb768027030e257a073c079061a19642c289dd01ce0a8e3ba9502839301e401194bb078e) (q (ReplayFast.packedGroup 6 0x5692495c06f267d24a60d7872b07a2574a492c52f2c8d248e07c8028883b035c068817287a70f4c20e491f896e1254739491b8b520a6c7058d6480030004003814a8953049c25449198efe4e0a48bc7710ece1c3a489c23d28a1243e1f181f2921b173cac444b389661a1c09f4005800a3f12485c00526f524260029564920f00149a44905800a4daa481c005174d23fe0028bb0821b001408648fd800a34d2353c0050d4d23d6002965a91df0014aeb4727800a1c9a474c0052ccd06a600281a891c70014b5c48dd800a5aa246cc0052acd068600281a091af0014a7048d5800a538a468c0052bc9233e00295e89193001496b48c5800a4712461c005259d23060028cee917f00145bf48bd800a2daa45ac00529e922c60029678915b0014b4a48ab800a595a454c00522d9229e0029618911f00149db4889800a4fe243fc00526b521e600293ea90eb00149fb4873800a4f0a436c0052325217600291dc90b700149ca4853800a4d4241bc00525992096002915a903f001490c4815800a457a409c005232d204600288ee901700148e14807800a45fa38ec0050e39200e002913c82e700140b947f5800a44ca014c00500511676002859c8fdb521405f47e5807646423eec34300fd0fd633b941a87e701fc1e381c7049209141ef83dd142628bc4d1894104562ed40c980e107e629bc1fa88408faf01fc1ef89728fa709241228399263d1f3e09286771a191f0e11593588f7b1db43364215842608522c7c5870b1e181227fc78309fd062e117818a8f6f14a48e347af87b24c623d6c3cf1afd1e8e13f934a8f0f08ccb5744d7807e135a3acc07526490eae2cc83aa8eaf4a4c688474181f223a239dc03711991bf62d58f928dd31694b2c467d84665342332c22f2b9519362ab96bc88c319342304609800a0b6c0e392348b37089c90f45978b3258e22c9c7811b3514161c894de87571b54b2f43a98c72550a1d3c39129e1067e0cf87e486c70e14a0442e782fa3e3c7d0828d1ccd0ad61ee807e812b071c18591f7038d01fe04a859b00fd0266078914a812b0264318809483170c2c1fd41438f16050a04ac2e7038e0b6c00d82450026062c04a836312de5a4c49d8a8d045218ec74082b5192102560c582e7049202640e382db00f2025448a89c1138e08bc31d86b306960e04637418b85ce062c04a8915074e270204ac01b048a004c04a8d80874f08bc3c481c7102a030498d418b8f12071c124824503160c341d3890d04560e44648883d11a6062448e8bb5072e24acae0834a874f062c1d3838103750ad61c0809705690e9e0e380e1061a0914ab18592831701fc04c81c7126e0c2c94e818a86c7026412486b306bb0e741a542e9a9aa0e2c0c4889883172a043c78099049209144b582e9056a0d2c1a480750d660504546839103150ba64b582330f1e0e041ce8397232a2a341b18a0a85cf092404c96c70d661c341a541cd92a21414507407f80fe073411c8cc70131080e2c3858f0c0507ee18381c6839b09241238099243a07343ab81fb079219920fdc249048e026490e81cd0eae1e3c119854f0dd207ec33e81c7048a260c4cd83a3074e18ec1868fe50c120d7463741fb839a19f41248247013248740e382450eae153c119878f0dd207ec4c1897f13360e9c31d830d2a5a225445088a510861b0cafd919483f709241238099243a07343ab86e90f1e08cc0e383c9144e18ec1869274839b026437e873b039a25fc31881c703f6282a0e6c73b0492091c04c921d039a260c1248247013248740e386e9144e07ee18685ba839b19f40e3824503f607341708fe8839b092412281fb1fee19f41d583a90e76165c3c782451b2600cc119854f0132071c186830700fe205437480c11382266c1018531039a40143ec970928d507ee33e873b046607ec0e382e705d2153c1d4878f0f0d1cee0e389970dd24acc54046fd8cfa09241238099243a071c37e8a23132e1ba4540863b061a1e3457d8843160e09241228bb514ce154c1238099243a288c64c85210a5629cc38f81f5150a1b143b083ab03f51bf637e867d0e760ea40fd473b8492091c04c921d0cca260a37ec0990c621cec37e878f102a03048d746fd84661bf40e3473b813218c40e382330a621bf64cd863b061a41d2374c63101311b2629388e28cfb19f404c81c7048e1b244cb83c9205a18c41868a808d9319f404c88150c6203040e386c90792266c18687ac8d931e3c0e38247205a0c344cd81930a6246ba33ec249048e026490e8983144619961138249048e026490e81c70c62289c29897328b8320e48d9884101c208bc8f483650409150e3c1911d262a2442282c385070e25ba0c7c031295d026604c818f04920d24269834a831f0e041238815038e09241cb839d031e19943c183cf0a0a1704a3e8947133e25fc07383bf077a0594363944313261c440c885510cfa150c4c545c1902a19941e7850507961e0c0e385c101aa25544fa8a2b0d922482332c1c7142625cc54a822b02ca1e24363866501aa2504364c30b06c60fea332c1c70492091ca3e80e7077e0ef4a218a7d0e2206442a8867d14be150e5d28f192d85063e0c78a1312e62a5411587892d1e0d8e0c4883c831f20543c1818f0a0a472441e883b0a86231c1b187388a87092412387110e2a0efc4aa89f5031228aa1b1c815031e) (ReplayFast.packedGroup 6 0x2ec6ac49d98da21c3a4ebc1031d61275603f89d38422082c46781ea86eb0954019868b06ea252c2ce49d18a9a1c9cab549b5936a43324e7c3851979273613c81a1100608724e4c01911b127162788168937f084410581ee83bf1dac3b1870e83af077c0eb821c93771a0c34583509373010c1a949b78d5e0d4a4dad0d708da43524d9d0d11d621114866480b91a2202a4d8c7490d0526b615392a293570e5ca2449a986da51224d3c669124d26965b483911911268e3458683069526863538916933f247413d492780fe17cc2d6866b124e16724cec131005125f6393897c93372bd41c38b1a93333e9c7d584711de5265e109820d03d926563ba880a9327264c03180968cbf0c3432f49938cb60df42e485fe93230c1c575498f8e0618141cf85c922cd26362d4948e93170c2c5894989870e32ba4c3c249115a1fd409a821c930b3edc82d827f1ffd260e14382931f3126065718307159d25f6311846a92f71c9c28e49798e3e06c2176c3e505da1de24bac119290a04fc43c41ab8356069c01449738b5a50ba4b8cca3190e48524b7c47f0b6a5a124b6c16d027d25ae1cd935692d353548cd95a692cb59aca8c4961a7064a3c92e42cd859a06ac985495192a20a5414b8ee292bf01b4034821c92b719d406549578b424502424c18510921e948f08579239d25560e9821c92a71abc48349519f5e421414e8e9e91630e5c458494f88ce1194311851a9023204400a494d85ee59da495c0990879155e2ab892a921b155c48644518aae11424a5c5572c4125262ab946a928f155ca9049458aae45522a4c5570a9125062ab96ac927b155cb0f493b8aae561249cc5572c591a262ab86888d07155c34149378aae564249ac5571d1524ce2ab963e9263155ca37468b8aae1a2a497c557273121b62ab886c826f155c09b48538aae214a493c557264d24862ab91ec85f7155c17d491d8aae47ea409c55710251bde2ab86f69017155c40549158aae45a2475c55722ed21962ab918e8fbb155c8ab412d8aae04b23bcc5570ef108762ab821c8bd30e0498e90f91c25156e61c8c13187a30bc4328c3a836b155c495843c8247048c0da814c8aaf23ac2ad87dd0bd238b42ab8d6d1bd600f471a84bb1c4e19d427b86df28363622488c7a1108e396a480c06505564a823eec7dd1c0123ee2c585830c05021e33a808691db112414e8e1491d717a42668e2c91bf065480048a580620a0c46f4845880608fc0558b808fbb17a42648e2c8faf00c414c8e208f9f0d5c9a247c38b9a180a38bc0372835190e2d48de48c8317842f28bc88c7f2fac5fd457d82ce15f22f4cdc31c3611b42388e0108fe352a2e0c7fd06b5161e1f285570f2a1c8448645438a5e380a288c50b0a211496115957e893318bc46e85f311850fce1e783cb16850d961a196a6861f0f2ca5a43098a5e52d215ad4cb0bfa56bc40f425787ba1262090c30b0622305a085c1811d91032e09384a6810f16ac01f923e80bb0ccc19a8d308037006c0e3805d0612072403f8249048a021c1e883dd145e24044c18783262a20e48d980cb13ea3c4412b87dd06823f947c791e91fea3d342d486410c7e1f3a065c07f078e09241228bb5143a25540b38083071a4b6a043c01b038e017418480e1039201fc1e383dd045e032c4d1854310821f04043810a8197017403f822f0036071c18483c701961c5429a92fe8197006c06583a1038e0174184824501923bcc77f825705020fcc3eb40cb80fe0f745d2405d8392006c13e807f078e032c1b28940803701fc00d805d07be250202ec01b061e071c070812100ba01fc1e383dd07a20f7c51789a3045e064c15a8a910c9236e4a658a950f12447442082050a4a05944b9452580fe0f443eb839107e50c3e18581c68037048418781c7061601fc1ee807f0036004c488853507a21e0c49096e711da210c9b08381012e57b2187c30f00fe0f1c1b2c3dd07a224444908535044a17a2187c0130b0e451403f83c70042004c1ee83d101b23c5c06492eb130608bc2f44121922a01fc1ee83df07a225dc4e58121135e4c54b0e88408243071c16d812085e314bc90542b58f1a01fc1e381c701924b020fdc1650f85039e38282b0812b088c29a8af280bb071c04a805d061e18ec03f83c72a91025604a82b5122102560e3805d0cb218ec07381fb124e24840e489410efe02540c981c701d2155403f83c70492091411283f9108220e46cf91b32816057c17886c306ca0dfc48e41fb80fe0f7c02e81b300fe0f1c38b40e787a201fa02ec2b500ba29640e480951522266c0fd8a7701ce289c38a8193126e266c11181c70c86155403f83c7049209143c18543108220e46cf88a502be1b0c2e0837f141507ee49b899b044601fc1e387130a4907261ef807e80bb18c402e4121860e269a02ec24503920174aa789152352032e0fd891480bb07244a08927056a244403f8225108a0f44490891103261e0c13e88fb00fe0f1c0e382450a6a0ec495687e32a1623ac06580c505ba21ac6cf8f9925aa017409089128393071c18582b50392211615a801b004216540098467174a025c13e807f0492091412382af06823c5c7f8903120a23ea474b90771dca3d7402980a50806049448941c980fe0f1c0e3830b125e1e0c2a192c110821f0442280c9039124be122954f2352272a496c213041a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d943358d9f09d9211652b83508967274462285f30f7910ce27b862f1e32522c2198b6b288613a441b88c30e4e055419584b31b25016e6bf8dc305aa18ac06980cf01aa030450c807f051609f42af838100ea0ab415380910222043c9b787f509ee4c4c3de811f021a05540b989ed057e087478984ed115a2e9c2a68c011e3210f42dc8d1106d6407c88490451f0a2fa401d805b1089143e287854c97db157c2908bed1801370e6bf8dc30516286403f855f022e521496e896f055a0a9c04884f70f7a0b64914890b188a4b2c6008dc7a21243b42378f389b8728646d7c07f04ad0cc603f82cb07820cc43fa4a7b94f6515a6cfd44905652fa611994bb246222643e8818d07e62fa2661c63f079e0f246614a1985ae0a2c50c82ad022d286650c81169b37024c3fa8173026e13b26c9d61b0d252866169828b1afe0f1c1c0834107ba0d0c19a855f09ee4c4c3de94852bb628246cd80211b2635649658a189b2700843de862b1e32522c23484e71b25366e315855f09ee024c4f98d9108c64e9c6c9c51b0a4252d26c8d48b16d6139c34988c29b130b4c93f4b798a5e2de26bfc39d051718c41454d7b81720b3a646c6d71185285e6ca9485142d0a2e145839e988b55ac2a64be9971e52ec53fc3c914fd2de63c092432b51156e3c08f7888f337cc1a8428b87fa0a2c386811712de03549a687970abe49443de866d2d9a18bc16a82d728da191c6c0933900fe274428e8c010ab6113e76b90ed08924452145c3fd07021c3464787970dbe494433696cd0c56191c35384f1274258dc3178c8f103e59bc32387bd04ae01d45f48b7904661e3c92b889710c252d4701866f12de323c12b807505160304227847925fa4ba4209941a851718bc2af865901fa52144e8828a889f030416a84772b06113ca4e943518752fa629095bb1801218e9d08c8f0e4e11a2145c78f05d64c0444a886305164e94297853129a62fa2145d11521fa3ce480f90ed2906017c237828b265220025bcc78f0466495c701889916f231141838c8c96f31f44ad593af16f135b6928866d1a6a589a6b1c2612451355618c93e69a9747aca5592ba957b0b7455e4d45864a207a48ec255006609143cb96cd0f7a4c4c5a4891d0e1e1a1caef4a1f943e1de269ac255006601949a6895e9a5f0cac5044d21879a5bda688cfb11fa23f2c7cf974b1f7934362f690792a11340e0be8fa11cd20a247c847a38c964b620bec17d0f460a541498e78952b56846ca49859b5609fc6bd4983930a260c54a4cfd92be09da4b6c4bb099a25b2547d69f29162a3c9544cf382a2055c0144cef89a2133c7414cdd896e3fca4d0c6450c8e2682665c033123932e6a1584b727c210e2657c29d0506406263ec38d071e2e5263ccc43187a14cc5de4c718a1e2272623ca0f2d0d30367df8eb3053a436a5f8c5230a622f0a5f6d3a70a312c4e2978b1297d715241a846f38de6296a1ddc3bb02720cca5e6d09f1d4a3ecc43490a2898b131415f4bb187ce200c014821d02720dfa5d3c1a92cd12e961cf833306912e06285872c96ff0d449ce833296ef13c49b64b6b8862522a5a7d46104a12d263cb9313000a16cc3874b07960e420a5a1cb5d070a309a5a0cc27182e312c7ab8c469663314c2958bc48bd317a49e54b138a6a2f12583ce9b088e41ca57ec4731c511b5e36b85d895f7496c77b4af7a0524302579c167074d2b863258e7a95733c5c834847320f92a5e46882ec952b3ea47f8828120b52a4e5e483871771008e01184f695233a74736410b805e042a547c0672b612a3679797191c992a2e1f3859d141e1a2caef4a8985d630f22dbc5b722892a1e5f88c5e950730b41c38c6494ff0fcc5a74a7d9bfa34542248dbe94f757249034a799aaa2e541c38b768d1f1a3c1a54a77864e1fd2206cc01081929d60888a6894e71a2c4624a7196360d8c57a4a6f8e1a5aea50bc68b142d29b610b9153060529ae44e93a709d9299e56d80851881286e9c3915c93971a0c50d49bd94ce0aba258c4b10a9926be4d789cb137a5bdc4bb4a69821e04b43fa43c594460f12533c5cd1269299617b82ae821b043415f813694c71b6c4584a2187ca1de4432c865144129860aa802890432084a0e4a5f8e4a0f1252ed0a90dca43c252dc94b0d4d296691c870f0da209ea52bd43109b529568bc81688f7b1d8c3de4a53980233ca528c95f04e52936507877894930e64353870e948b01a413c49c9802e272251ec4f30aae10ea51cc37d066a0dfa51bc54d09764b4a519c6d107322ea2518ca9b070a2b2a517cef71c2a3cba516c385185928ae48e82789453089c1118ad6944f08ec1cf8371043928961798b1494471864510c7250b39272600689c8943f22dc36b859c810307fc0404a1d933652ec58b4a1b8d12136a50ccc01296912d639384b4942f1a2409f4a15921a10f2508ceab2186111c85a4a0f8db21b542ce4a0d8c461de2505c4f1128d2826592813e940b18742ce4a0395fa2ab4a998b3094031d1c3a6877893ff1be4385877893fb083410d811a93f71afc592815509b527de08d821b227d27d678584f693e71fd443c80be93e3578427b49efa19a436422190d093db01fc45a83c293d7410482349e9886e13da4f3c327027d27965928d2093c71e5c35389e191a21c3a4efd14b1ce64c5a4eec5d90e39275e4eb8f2893b7) (q (ReplayFast.packedGroup 6 0xad423a93132bb6522c0fd81bb09ee13b425793a7098221e40148db306a60b4c3f644859ada0ac215ac47503f617f40dd862f056911d6318848509ca48a42e086850032173493f82d124d211d40fd85590c0a0ccc2d7834a89cb11d447884e4827304e410e44e589ca170424282d505ae217c23a80d503f62a14a36882b1a6228dc55e90c0950b19ac94d44e58b82217c0fd898288eb121423a84e4851b00cc14682871a292a0e59e8385177126be0198dab0512346a4d1cc79296a30f2272c5c10bee17c43cb848503f618ac33482d700fe167427289fd1345249e345834a89cb170424292530c560b5c03f8927022217dc3cb8669120617c406a8a8f28da13944da83eb06d5249e24285c10c5617dc3cb866905ae01fc54b84850b820b5c42f80d503f620ae85089830865121608b882b090a23c2431c2d9174a2152242c5c1135e01fc31586690cd65214a16862f090a48a42f88863152e095c4e8892708665202493d481124e19fa140c03305020a1c6ba4985930a00ca4d7c3c70b8212140fd866b1b2a20ac4d792211262260c52b87111506408c7828a92935f07ec2e0848510c6260c1e894851b2a0f741e389af0be250b4317862b120623ac39389d1116b2af46e348638be23654317862b116a522c43186cf11d520ae2e0942d0cd607ec415929b106222d69d08d589057170431581fb1b2a18bca1685f1191e240c47588631061170645a8a850b8220ac1df80d503f60b542f48d3111e211fc2a68abd215a3ab47dc88ed21912af66008b30877f035493481fb0cb203f4a0682d705aa1ef403f83bf19660f0c09c883700ce11fc5e688f1157a56345c44bcd80fe4c4c3cb870f23aa2d225ddc07f10f120ae415811697132ef41e78c42905717045c488f103f620aa5d7c7970e1d2e961dc83489713170454282d905964dbc5c44a8587a2170245ac1fb0b8220ae3cb83d1150917065d2882b01aa22d40fd80fd05ae0b542f4927f086623c47d990a3207241545e68ea51a9e51243f885c11ff12e9641580d5116a07ec32c80fd0c5e0b5c16a927f281a32cc2198abd184250544f7844120bd2af681c8ff920aa2af4220909e971f4e84810809b09ee24849d693a7036129ae27b8a1f0ed629aa4bed4ef2341249e4be892690572e3c08b4433905610ca5c7d36f116a23c49d08b898c5607ec41884672916110482d4b6b95ee42b25a0d1fd0b1640846f8804317492a1603f8a7f934219b2516ca7f171d24de5168b62916b1e5c0fd92512d9a19b44d0807f19660f1c1ee89ae83f718c402dc05b27fa1e6c11c81fb116a27b449b934d13fa577408d8a0781a60b5c334807f093221e43458689099a04fa4f6c79b04724ff406980cf2b8a35b416b807f0566024408788c112b125f618383cf079231fa493c307179e0f2c5ee48b5916a016a415c3cf079230da31fc33113de342c219cbbb17950cc65de8bd10c7e0c1c415405b83f60b5c02d80d50c5627b419882ad269a19a44938b2b2bba27f433592530e1a17cc03f862f019e13dc50f88e9086625f427289b493f3069c41b49ed866207ec16a82d70f7a27e44f6934d078527e60fd82d700b60354595896f066201fc31580d3019e030459989a713de33fc0338111021e59bc3fa94cb0cda13dc3b48173043a3c4c5d3854d13690cc66d2833093cf0c9c1de49a799ce32fc5fa878327a920763c1822525590cc63de81fb05aa49fc16b807f0c5e035402d839f0f2e0014336864907fa2cac278896f2cea0cc21fec329077d0cc64f78c85187a0c1c82f41fb87fa55cc7708117290a03ac49b95c50f7a191c0fd807f1186207416c833110a9207608b89370c5e3b840759573073e207442a4937855a36920fdc3fd27fa045c03a96a12ae6132449b82ad2b8a0e740f28971078e0e0419a81fb12b318bc45341fb93f207ec4ac493787fa22d627a839e8967311451b93228913089450c43fd891201fc1fe839d05b212cc165811709ee024c45a87f502e62c940aa89e6896712241fe805b126e045c595862f0c560b6403f82a726de48a44d3945700fe12cca404937891236ba435c3cb1431122608b83dd0c5e0ff41e3805b073a0d041e88335068613dc23c84892b7a207a244c05b07fa11e427b936f054e0ab424484db09ce12b4646448987fa0ab427b805b08f224dc599862f0702148425d8a07012602442a681a9054e48a4156807500b60e04aed93130cda12cc276877b089a10641fb92db108205944358c6d091232d2503cbaf17121c5450c4937a91613a43de8d9088f3259c503852515090ff608b83fd073e1c143cb9021126e0fa432592692452152423c4937a7420e7c1fe870d10aa18bc40ec07f290a572400243fd9b120ff408b450f968230f21fec3350c5e4dbc1fe44e593a2143c10a43fd873e13c4a068c8f27421c1438687970dbe016c3de8d950cda0ff400289372c6e229c337881d25fa25c4974871709ca2d0252bc3dd1b5d28663c192fa934f22d46bd48ad8f06376c8e4481d990a30f4183867e8c271c9c349428b857e26ea02dc6311432016c6e182d50c560a2c9a68613134e1ef499c461380b657749a68a191b8603546bf82d524fe18bc03f828b0abe11fc27b843328da2fb4259910921ae41144568fd31f0a184c0558845103a0ce484a48ad89820cdc45684990cde44448a19094915b) (ReplayFast.packedGroup 6 0xf542b14873a80a2412431c685111120762c088fe902b0e448b045598a6a15623f7c6db11791c9634288748d931a1440a428d851a26ba1fec72507f90a061408984859b03cc1664685ab5a006a322c255199518fe20187ee8c1b1e149e4414f8062053a2fcc52d1975163e185860c804f00ec0134559879a58ea242d5d110e50efe31780050036230c40f85d8877741a483b846f1e2d0eae1928348865f3e947d542b582b64afa0fdcd311b8907361888980800b18c4002405bab6240840d88920800b00149fe82390f360734ae2862f00b6045c08d92d101da01fc41b88dd0656229a02dc005039a18bcae286450c8e4ff402d82d700fe07ec4f68091115625620fdc005039a016c16b80d5018257143248c8712de191c9fe85212ae608e492782b503f60efc659863f086627bc621881d185d0ad6002957304720734ae28647249e18bc3cd805b05ae01fc46e810f019e034c98983250569016e00281cd04721e6c02d832f03f61212197c0051dc203ac317879b0d0a092446e832f0fe9016e00281cd2b8a1914317864726261e6c02d8c8f149207ec4f1405b800a08e40e695c51dc2018497995db0c5e4c4c3cd8c8f11ba0eacb69805a8757001411c95c525e6191477093312bb625bc989837d0775073600284f5000a4ff411c879b039a046c4fe8117269a57745038005039a045c16a92d1269a27f431793fd0f36181449883ab077a14e444e43ab800a045c0698239023601fc43c93fd0a720c9c44e41cd800a25bc334957327fa24041d585f3055a073406085c1075619a40029573120217cc15681cd019e0b5c03f896f0ab208e45348348839b001496e896f0c563b842fc93310b1e0734418458f800a3b84aed93fd0f36230c43c84cd142d1566002879b0492230c34581e3018236521d5c0052ae6240431782390b1e18142e483ab0ab2034c06782d7021e0ad40fd800527fa13341a445598c5e181400295731202576c9f0800503f618ac3cd929b1de225bc1ddc8f110610eae31786050b9215640029573120225bc9fe82390756030406980cf021e078c47586c907762484ad846c98c0a17242c78bb110065a1c6388920875718bc30285c9000a55cc4808ee11b2a576c03080eb11d647bc1d581fb0ab2408419983d110c50eae364837c856b53645d84005856a247436880050756034c067839912fd0eae48e82b507560014a5b9182875729bc15a891d0da200141d594d92b620ad448e86d10f2e00141d5866d2bb62b841bf4a6f856a0eac53781712bba56c4aed4a6f923a0ad40028a6e923b247406780d3000a0eac15a862b0c5e0b5416b927f00fe200c507837f096e522c27b8bb51ce634b490684c11d0529ce83e8ed7052a3f4a4bfc37b2ba2200a4bdc97f12f5247648e811694d7417c7de829721b127a601488790fd924761d593a1191e27a448e8005056a576c98986310c564dbc1bf84b72916119c12b80232b0e284e6e3840d1c222af42f3910b08da43ba4f4d229075637c4021927f24520ad413680ef2b5a0014169895306a1247608b83ab2bb6001415a891d12024f84910491d875618bc90d922888cb3aac14a8fb684e3118c2328589002e09da002c27113d20ad41f3862b112a001416a927f019e092406988030c5e283c1d5891d06f927a615a839904e122563cb82490cd229ca138c005056a033c12480d3100618bc3158a0f0c620f9c1918325064220dc461881f04e2225433585cb14d522564f485d886df19a433585cd1515001600281172bb603c4a45862f056a09243158a0f07560c9419088c30bae284c9d08a3910a9001631782b5049218ac507836f150a22545d7868700092a1631782490c56283c1f386690cd61a2caed88c30b9a0df2509c26d22b9225612482b5064a230c190889506de18bc3158a0f0756576c08b837d04da4e8442a4895912a045a4bfc38d1f8125ee62e839116b923a67db8e152151232614b90c2912b0dbc1ee83ab274235649b782d324fe18c415a95db19ba20ae0119587106219fc57d829311691b2619a968710a90dbe15a836d24520dbc31782490c56283c19a968710aa0eac9d0811687570ad41cb83aa8d0b576c989969a89871df497c43ab856a18ac31784c301a6033c16b83ab00fe230c50782691191130e15a8d63022e130c0dd85f904d2230caed94548bf3358c08b953f098718bc31589012bb60ddc1be8249141d12beae888c888f3147c261897a88eb494c15c42b58c6211e423a84af056a13dc92980d3019e03042fc85f303f618ac16a82d724fe01fc461817311d212b42769449055e0244088810f0fea52ac78c9443174e467c78985c1899a0afa23cc11708ea12bc15a81fb2bb6365423c936f0cd619a42f9949509ee24f424c8021039a3eea23cc4af1b2a11d49b7866b0cd2024403a85f90be60ad40fd8f1929165a7c398844d087e087c27487790b82008403f81cd175a0f1c23c8b6b274a448442091992a26284c8de897e8b831c4446187270d5e1a2c1a583c70b82291c6009259160a495444a88850d922dec67b45c18a9a139657b90a8895f12bc93f847501de07ec0dd82c70c5e21d416982b90126192c46c832b275112be23a81fb03760ad425780cf05620ae412a94490222043c01993131b3613da257c47503f60ae423a80930122576c9898475056a07ec1589449277e))) (q (ReplayFast.packedGroup 6 0xb1492441a98352147a5bdd22b06260c1c5b84139805204d609a813896ef32cc5a0ce151f4128ae3a18645100d284e3b987690e1d0ede42a83b705b1283614b8e1493db1834a6a461f88d2187c50649e1ac6e35b24d6c61f0c4627fa4c2d10d08de3cf2499cf2f08e2439a48ec2a105263f52482c2352739238e79888c988de43d2429d0ef1afe442a415cd9d286e194404c42fb9282533417d46cf85ba15c2301c933145516ee4648fb6816b124c24893910416085c05a44a187ce1b444a54023a6de008a04dc5472665008e4828023013a128404d85bb27421b3c41588530b0216b48b586030e0e1c040a3885505b20d2c1dc893090a72b942208efd10a522d631989e090a7303cac6482babb6196a320c30d182116ee04e80ef0942008c482864106064a0c1698bdc894316ec36789050046026c572860708824e8425088552db6200e478958c8943181c77e8ae500ea0f7c1ee88531e1623c427784a08d9f008c647809d120a37c4951940d008616244ac8cf706a516ee01190212742323c04e8905199e16ec89a94a30eea0a8c16982c52c6a160c1a583530666010c40145bb813a03bc3678ee10b751b3e6f88043013a333c0118c8f120a0b4c162835319ee2d022ddc09d0046026c22093a105b24a0c932891d07be0f74b1b882a8a3b00fc638444b8a622fea011c02307324e8404e890516f6112c3ba87910a3a50342dd451da0424e8404e83e911b244d4941804305a62fa41a8444b804613d4225444d8b020052225c90500462dec1c0809b08824e8404e844b15ca2f5c3c784a105b2215430e8635002a1474094844d179e06bca4c89af166614c492b889710c211dca5081bf13dd14762c18399281a0e0481093a1013a01d470e8c2102820d4465d83b9293231149468b7689432f5c1e383dd2c2226ba225c90500460e6404d9021013a333c0778635002a15fc8fe84a10606528c70e876d05a60b14225948523c6133428e88b4804702749d080231ab25a84b64809b08821b3a429c9af130a214c5af88e318c126164d789ed10a70c3460d8b51182a582460e402395f60274aed9485013611046ca89050c0e40849d08c8f073e095c4c28ae5135e26b470e802304723b8442988790056332c12583430fe24ba43fe811d1425332e4c0885494270e7c1aa83352942346ca4986c1211d008e0118bd70a62371a4d6cc8f013a24146f989ad0b1225646658e82930b095c1cf8607199e03bc6658ee12b0e008c27b8a131a5a0f7c31984c11d0626126cfc9210a2a25126cdc75d25fd33763c889e08c83185c3204ccb868633dc1cf4bcf86820cdc6f98d8905b11b3eac3839e8b770f7c5e7409ba742027448283bb1ab2186c66585bb013659ac320d2e50eea58d448b409b8b76332c04e95db1b2a4e841dd96c92042241403386cf268e026c021864107be1c7c4a481f497071e443aa4641a68e186ca1796350b060d4c49f82d3250633722ddcccb20b60274aed8d9527420eec6ac94850aba08d4b508c8f120a29243038b8311e229a44bd907f194619042f08cdd268e16ec95b86331285332e04e93a107763564665966b25ca364e6518b9899974e841dd8ccb013a3654b64890500ce4d1c04d804316f614444ff4ccb813a4e841dd8d592d425b241cf9587013a576c9d083bb1ab20e7c30d8c8f120a019ca7993470136010c6c98cf71995364e1698a39250612da526c3e71499364686b8f39037e3e125c1c3bb0c363654a1788f1141e345c55c4383871a0e0c5c1490ba2a259ac9c8876d1215303e60794ec9b134f3c6124d7f88de3cea225c9090c6a112c1a846278c4e0b3cb4b81289af735cc638824a9adb227c3bc4d638c5a283c68b49af935e0c4ca544d1ba0163c0c23790149a2f1dd44a44cf787ce16cc48487490e86283c3ba877899973a0c1a8936722e532fe5d6877899770edc68b83328a27144c26d491985922462242c6d10909323610e82f50cb531fe03180650cb632cca764a6998fe29a45af4c7f871e5b122c0c5890b02180a63ed3a11be212ba63cd3a1204223645724c71806e00ec7744c3785d6338a612c1292d2e515a611c76d0d2622a2607c30d181e0e145a84c2197ae1e3c892922a97bb40849d0809d1be2010c1a483530d522f725accb59070a308a604c3cb18612fb65aa83cb16c52fa6936940d256e15225eec2d924da2f74a0692b706652f7616c8321115621525e7c1470eea44d453789fe979b1874b1a4bb1a5da534c6124ba5848e04f4a1882cb00512dee35986ff86862422379c6ff0de52dae3208c090bce2f1a57bd63506a52b865e38c6318b634846194abd989a318c62d959716bd2a5e4548496951f21741814a8580be0962537c72110a9107e667841f2505200e81088031be254dc46c4a6987223182524cc7d2489285e26093ac940f47e443f49ed935e0f3c653830718c526bea54830717b1261603f94852bb65b544c0885510ba44d24c0c32107821dacb4349598afe16248b548e38f12238c62648ab84da22aa48ed40f00ca50340778300923309b42ce4909ac6a187416c464f8b22193a483c5910b0645aa455c2f511552416002809c92031a2c1bc48ff841207aa176c79705d9238e1c8959c8fdb03ac3f648bd8d0a2422455c685120d229e03f88e2829f0a540a748118c322042091c035024521d629489188ac7) (q (ReplayFast.packedGroup 6 0x30846bf80851d55282e63e8abc8bdb323c55e40bb8bda02ec312c797000a006c53f44a195ba0f2c566428d8772189205dc5ed01761e5c98f800500360c9425088c4817717b405d828d07d217f40028ddf23ea28c46db8c7f1a4902ee2f685f70be2001400d8d0d0c6218ac48188950d4e23ac393834f02b608ec2a6832f1b665b2400b80f50176282a686c5f1000a006c31582d7112a1a9c1a5429f999a0a7c1438e7e9597139cb3a468f8d1e31c22f6c2af0bda27d44784ac99d2e3ea483f88ed20d117b65648ded0bd925f611682e88bdb2b2415b897d0bda102e002865905aa102c8d181cc959300142ed8d0d102e416c27b8f0b1b86468c81d8be9055e2b2c56d8a9b15ae2b2416e913a9b8700141698d03055e2b6c54d8ad72aba2b2c3c482e89a1b19ac33480051a060b5415791a31f2a5404530440ba0ae3f9c82e8fa1081616fc6864daf95ae2b741878acc9b3f2b5c5598add1a422b326c4c0bd1b1135fe55983cf15b935b69d3967a99fb2d145fa896917f117b6731865921863edc2d285ed1a56093a2f6c7f30f4a17b42df8ffe869b1a2c341834c99f308c41138a9899ef1334265835280e708440394ccb949609da35dc6ab0d761672659c23b12720362610cc15153507360e68c20991f30541c88c1098ff021460a4a619842298263ec38d071e2aba63cc64b140d31c61a5947306a5308689c8ace982b0c2c5a8481382a2204a608c30b18352fee149829f1cdd054e02380b101b2054c43f4be99d560a247ff4a2d81c24e2a4d3d51703590fce1f98a2c926f00644d34383870624da5eecacf18721c6461f46258c4a1cb25e9cc43255e30ea5d8c64519f9045611c8114972b056c1a94b8f82d25b6a5c6ce152139188612386210d4d2dde961948c85cf3ea474b829920b505f61738d0302fa53aa40bc81720b52d06498859c9613283c1be4adf8caa03ec1824abd95360e4456d4a838b9a2e32530cb4120ad26b63bc890d0db9269e00b81b112bd0de650783789307577c42f45e39726178c5ca46218c42189448a46a384220c1234ec6a30aea1a723d8c7b1029125961158c9082bb057453049338a924634199492199220fec3c48cf89223423c8458443212d23fe62183cb185d0176b64805d285d23661e7848890af0f44aab4803966a0f2c584432f9b8e0cbc499451592960052287c63b0c722f4a23dc32515bd104e3a4874314990cc6b1a879d12950cbe239934283a7083c47f405b83c2076410e4023813a016c1f383e9000a074c0118281181e377a011c05b03a6008c1f380c1073e1b7c23f80331bfa078c15f8d850b56135c1a287f711663734a098e3083a736dc02dc91109a20cc419789110046027408895b11242074c0318041028206440028df10182016c36f86b90cb611ec28784f51306104c5a194ed0f16159454144139f6e42a486284130982506c33a90be8a1f008c020809d000a4b9463c447b804601046f895b100c60cc402d865b013a2444088892103a61ae403384f1000a0cbc0a0819120424e840608cb3122e2fec27a896511b256344d7850f2ca231fa02dc09d000a0cbc01195b106620444490891103a6019c3038b8f17f6016c4014331957a1c3404e8023065e56c4020891102222af4033892103a61b7c1a283371be22fec97e8d0b25d213d426685a9049a1fdc45994130d462c4c84a432f9222008c04e81112b62018c0208067000a37c49d0832f08f6196c1988581099a0dac23492e51b3d0cc665191f5066111ee1978023013a56c40208067000a37c43038ca314920cc65bb9056865f2af427a8abd0e1a008cad88041013a24440888abd1242074c59980670dbe0d1471f8341066e013c6f893a10182328c266836b135a4f3c234851508ce06bc0fa847b0662269c42b8531065d2af604e8911004656c419b8111073e53643b28bdd099a15ba488c02308fe2af427a891080bb160c02e4abd9222008c04e95b100c601046f89021157a1c34380865b000a23ec49f4abd97d2008c48886df2b62018c03380411be240845fd92fd157a196ca50803b0d724ba449f866f28352af601195b100ce02744888be917f64bf438292e90b520e040208df11a161b7c002807518225284a4787f7073222cc351872f157a1dfc16a924916f62ec45eb4c1189e224425fdc09d004600140208df117f52fa6488809d004656c40318067000a01046f890211b2623ec38687010cb624fa488c02308fe244404e802301aa001430395b100ce01046f88be9171e016c478958d17f72b945e7c2d52945016e01195b1013a044403180411be24e8463e83770eca15bc29c805a971f027401180d5000a181cad88067022201046f884f71e1623c4ac68ae518f22f3c3b88b8e97d3008cad8809d000a0444303891117ba018c0208df1073e035403382d505ae49245f48ae50ade27bc68587650f2a5a1c2194bdd813a008c06a8bdc9223008c23f809d0046001430395b100ce328c524905b073e244404e80232b62019c06a811105ae2fa41b5856f224e51b25f4c023013a04449d084cb0a72016c1a84911804656c4033809d000a181c6518a4901aa01046f884f717ba137482b905d1fce41647aa891123152f7627b80232b62019c04e8111008237c49d0839f2b0e2ed402dc32100b5215e8328feb20de413c2e2842b10ae504a5e7c0230082) (ReplayFast.packedGroup 6 0x1c7c24b827106d504ee25b825500664a743ca856b0e8a09cc5d88a0f0422419c249868c815f0954019807f1bca0ff40238795015e15bc6e885df0416175c136826f0602125c16a842c815f0954019807f1bca4a743ca853b0ad61d1432288ef161e02bc49b8278815f191403f862d0c66283c1b68a4d05f6394417b813b036202bc16c431394d60c441898b18928f2b945ab8c3f18fa304a20fd265025245321fec3df008e0ff4159841f00fe1e546f285450eaa4fec38f8a3528860daa20fc63300fe0acc132871d008e1e546f2955287fb0ff40238117146a151455c43fd808e1e541f4807f05660b641318265058e0bdc32088ee808f011c16a81171c6a0ff420f442da2a20cba1fec39d085a0ff402382c7058a187416a82d3048e18d4b1a84231a7e1bf61a88f9d02b919060ae89ba885b011c15982f505ee098413183fd0f3a0b1c162861d05aa0b4c12386352c6a167c13e83e902ba13dc026835109ba21fc6f89431023e08ec0d98b7e87fb0ff420f44239b024f3c53583ba883f2e64a9a8a6a87fb011c16382c507d20b4c12382b304c6099417b88ef1362057438d874b13750e6e7258e1286e30acc1cd9448834306840f9436798be31944b48b62834305440ab887e82730c9c42a40ad84aa00cc12382f504c60b1c09c40478c82011c06a82d7015a011c9a695dd0c8203f416b86330d7e479c20f836706a22e640d08ae5009e0acc1ce8397135613dc13d94310baa13b21b3c0fd05ae01fc0aa8837009e06867098b991d6a54d47ea8d431f85050e3278d130b665984211404787021904060814305ae01fc0238371015a035c06881b3173228d4a9a8a6b073a098c27b81a10052137420e811f164a282419c8b7f02a71bf46868fc2815b10b4681404787021904060814305ae01fc6f280471d0602b490b854b108902b61c086410182050c023864105ae01fc1c080c1028637941a883191d0618b431982551a062e6451a95350d9229ac1ce826509ee23bcada83fd0da6136c276852102be02b455d83c9160502b6056882923321f849808abe815b0d9c18a8cb0808f095401980471026054c06c823b14960e6427880af015a251a216ccc328f634c461b854d14e638021b8cd13070203040a1825500660b5c02383371026292c95f8d1f19862874659837104f5050e1598d81187e30f4567822f02860c546378c130c6e0bfa0a9c813257e02b4057842d1a46292c12a8033066e011c3198a2719660e5c0bb8153146a09ecb3f85d512920daa0a9d2bf015a292c0a995bd0e49383606880d700512dfe7098b7f005e39540a68fd71fa21f1433a8e58935b104c4d64de58e861d243568de4902709540198812935726ac25b4a6b959e0c5461f4a1d85b64994a368a6b1f7a40f475890d921aa00c42d295048c83045c50e42eb870259cc1754307935e0f243208cd7060e31ea320c3130c8130de291853117e50bae61b82eb1c191b269328e730d92549417e4e5191de1c743494a1d85b20f1c50e92651c6b28d45cc4a1d9c6a2e6413e839d072e384c50e8e4b820628ba723c40d1c01391651a8ab8921f152c48741eb8422082c0f54b9f862a2aaa38ccb9f15621c645d94e3597ba38b6a9a8fa920fe0a7474b4e278c12453a70ece151f51386e67583cf17ed324e31c863b0a1e0f3c6494e139cde3e9475e4e0d990a4acc5fa4b7f9eea38547a2419f833e2dfa346c68d0ef1248e07a89229c17446487884491db538068768e151fa537ce24b80f52d91177e3b385de9be304d42a44b3197e22cc238dc71b0ac237c423d88449be3130419b86928ac31d942b04deb88621b5a6f2c64511dd358e31d92b098ff059497741dd95be31fa0eac1dd03aa087232bc7451292243432b468d8c8a195a284c7450d1a1422688c5c9129126b650f89ac94c3340c6888e1514c105ce1f386331ac502fe05f817285073b3414190169bc724cc1a84ddba21611247654dd987fe101487542598b7e09626e8c07f0c661c743aa49dd80fe18cc3aa876d13b937160df8f3e9b8756cc4b24d0d8dfa16a42d290f29a073ef47d290cc992357f49f74c8fa772318a63fcdd317b919863308c909813302462f4c7d845618ec6374be9896a06c255ed49d17b9041e0648106951b0f2c9cd4661a4ee198253fc1bf16d51aae3558743121a23ba530d03f2116439cba590ea83f70d4426d81fb1089294601c8ef693471dac3b88773143d25e66ac832e84e709d4322872104aa00cc13a827314a2191400b801912f126264d094c092030c2c5db489f8e4e147a2f6c98919c9155e5c489a2853f415475281031e3d06d62ab821d036a03d401440bb81922a3205bc005003602dc14f80bb0f3629fa14fc62f016e0adc14f80bb0f36001400d931311ba56dc478440b8dca1684085429f816e0adc0028ded1cc60a7c05b8e631bda0adc205429f902e2b3a05bc2af017613d405b80bb0b5a19a43cd800511e2227c2e485cb06fa292410b8ccd053e45742f6489f91e20f9c002801b0c56230c5078900816f02ec2d686690f36001400d8abd0be229846ef862b12061de4279872701f220c4b64889f016e125a07cc1ad087e005c07c96c922952af605d879b000a298482d92211bbe24c43188711102e53142728be90a422b746bf84891565298668180bb000a531416b863105aa468c530905b2142)))) (q (q (ReplayFast.packedGroup 6 0x13dc27484e713a60e7c25b86bf1a2e0dfc19b84da93a70b544e94a278b5209343fb88b31bf6190c846909b08da4242183d1e7060d022e018808a93db10eca2443f392862fbc1f98b2b0bc227b238dc5cb0e1a579a038c71b0e1a1c6c2d696bf22d601c24efc2a90f851c6e023807105a64c5c21d871a93a710ec45c47098efa536a346cbb5197101c6038870d0e121a34038494dad7e18d2384c071008e527c4a6870d0f2a527c15485ad003617fca44858b0b96172466689d719aa274c3848949127615bc38f820b152e36cc94e85db072e33141978d23246e0d440a084ef102a2c9a4a6c0710e1a253403880470b5a17fc2e58ccd13bb33543c483970cfd274e6fe8df51a49253603882a90e1a4d9c1f4862d0b5a17fca4485c905fe2524afb82d5065d01c602380710e3522e64d582b28a0314048be46c98c5a18cc1f38a0f082609e221dd2650d9101c60388047262e13bc1ecd56f01ee03ec21d4071808e48541ec89dd008e25341ec82d500e24c5c00d89d309e255ba1ecc3d9008e1c6e98b871b24290f661ec8047129a0b54038894d058a33fc90a95351172289c15982f513bd289e59b84a102063b642f08c8f143b0f2c61949df85664ccc17b85410252277a1ecc047129a4854a9a807105aa549c69582c505b64c5c00d83d913a6092c2fc95990fe2013c3fe8d1b252a214a4eec39d00f101c60239317242a01c438d894da4ca4c5c364c6c91ce615fca7f4071808e485498b8071129a0dc403c494d808e549c16a88b919fe01c43828e0b0e761fc43fe92152a6a4c5c16382c505b60e041ce8399003a335c74391370f1a4f3c60f8d1b10a63814a694071808e485498b80710e3726ac15980788c133b2c2378ebc80e30b1416383e9008e33fc98b861d05aa006c3048e7302d201c44a683d9092a13a4b1a879d02521de40ae85108c134854a9a82b3279e2cdc66b85e110a50f6631982c5058e0fa430e81691bca0bd44a685d7247a287c45e874b0e35063e092818e808f011c386868d008e527c023870d07b218243ca8047291216b42ff85c927f627f44a449d78f2a0fa4547894912d3082c2b74953a5022d2a304c0470c12005438696be926f37f470a8d848f6314ac67a46fd93ae417a37bc28904fe39ba05ad45701691a36b5f8014838b070c0e28eea8c131824a4f80468c13011c15486090d1a1bdc16b807f0dfa579c2e585c92bba5a044f288368e1316b4381c7430e9224ea37ec7030e1217d46e846f7822e1822346c0470c1216b43a2874b13fa1c3449d467f995a3354662897d10cd189e1cb83bb195a335466288670f1225f2304c0470c120f9439083d90c0e4b9437b43d9873a011c304872107b20f942d6893b261e38d2304c047293e011c30482d505520e74a4482ff1c69182602382a904fa0e741ef95e705b2172c2fc8a2f1c262e6466881031d6a496a2fcd37728ad15a6306952c829f3b5c79c907d203e3f4c029814e811f1ec4047456395562a6455083c92969124e5598ad115ba2b649578ad4885b182417e41a183423d7a211cc6518ba14cc5e443fd8d9212da1b6ceeb08de3e021b1d15105b10c060648bb685f741f479c81031dad09e64a489dc84e70b5c3a9867e83bb2f240648ada815b2e5c0568cec808f011c16b811703b907ee675830d1915077602383c7070207741598d81128e4d9c5ee41dd83f638d45cc804705ae098413e8255078e0e741cd80ae8343397c0818eec815f29c455140ad86c632f418a8b00808f011c1c080ad05aa0acc6c080af2946251a057c047056609e402380ad1b020acc16a80af05fa0bfc108876d078623fc0ee40ad822e02b40d0804704f10686056804705b20b1c21140ad8566011e13980ad060206842d980af008e50bc17d80d50a8e01e41b542fb9a2609dc17d82391a690c060d085b3015a02bc023827306020354a178547146a0daa180c273015a02bc02383010472344c1cb8d3504f50c066898a4b29c909ce0d080af1211068605680af008e09cc0d082391a26493a0d0c0ad04e602bc02381a105aa0c0417d41a1815a09cc03c80af1a2609d413b801705b206847414273815a02bc02382730472095401983971a264d3449a4273815a0e5c057804704e602b4057804705b228d41cb82550066344c13d8017003206841a88cbb12be15ac72241a1899a0682180c2d910263a0c13942fb9a26332a139cd130c9e09ec00c806900da292c11b8813125e2be20d0c3370c4e19fa056c1a1015a02bcb618705073e09b44a980ef03f70c4c5cc41a1808e13d40d080ad015e5b0c1cf836d03f6499416c946d0dfa033c189836a83f702b41cf836d015e5b0c16386fc8343011c05684f5073e133474140ad84fa02bc0568339179a499416c946d097e2982056c263015e5b0c02380ad046e151cb4481a11c1a0b620d0c2d505ee0682056c26104c602bcb618047015a13bc139926505b207eca36833702ba347c66189b484e70b14163815d108902b605780470ad64704266853906a202b416c80c11a06386c1398315173109ce58a8b1d0bf22aea056c2d5009a02b209dc569197d02be1ef83fd008e0e04057813b04e509e61c082739b02251a09dd29d26ce4704137813a84e345448d2426f8ac61eba09dcd81157902be023807f07fa1e5431686331bca02bc25b8ae5027615bc3aa85df0416) (q (ReplayFast.packedGroup 6 0x5b0c153827d12ea04fc11c87f513d213dc050942f09ba167c17592fd25d214741268dd9294224443f88677024a21bc253891321f6017c80e413986a204e427b871b06a2576ca4282d9174a242c26d84ed0ed6311209cc2390dfe3b84075813910f11bfe06086fe8daf1aec1cb8047060e0a9c0a386d7078e0b4c17f8731294a328a398c2a705fe021a36bc0471abe00843278307028e01d41c0835105b20c6436b80871946219c6628cd502ca50f4115937e8e37030408886ff821e20dc15f81348daf2724162809700220cca35dc34100fe0cdc02382a70d7602442668155106e05bc19746bb808e010c0a3949b012e018424b8d5902b6357c266832e833f4d9c0cf469b95f609343f887fd1a36358479888c921c5195e1f28a2313fd174e01b8a848b9f0bfc18182d503d5123e491849682df362416c41478042051c30b9635028e05bc010804700465b0c1ce8c870e62008c049848f0b9e50e49a387770eda0a9c03385d30cae1a6c16b80cf022223041a8469bad425214b18465780460eec208c0cf14e905be02380672a22051c6438655268e008c1dd839d03c9051e010841102de011c2d98067028d17061e7964b1c3505be0238021082205bc277804700ce344c21e96c300460e740b784e709d21e742e084db04ae02642a6850b152a1de22e0c04700465b0c1538337068205740678d1f05b217e404c4411808e008c1ce804700ce0084689843f09d2008c153843d26ce50e404b80432a22526c03a86ff09de1042243c22b1e19104626d83970f3a0e846db8779175a0eea1d0ccad19aa33149d588668663300c2088be284e30b1c216419f84e2121a0b7cd13286d051e689942f125501c61ee819e804300843ba8047060e00842408021008e008c04882a709ee01c436b81c912c501c60238021004602440388d9501820b5c06782bf00fe0572038c04709ee13a40118a010b8100860238023073a05bc0a380470046008419880711946218c0f24071808e00840a3816f06621d9c01182a719460794038876d0ece554a198c023054e526c03385d3074105be0a3804700460a9c010839d02dd09e634d824c82df1dc413e949b003618cc39784f704f2328c97e81e510ba222433784ad02de4ba468693ad005200ac12787a90fed09e603393470ba61c6a0a3c04700460e74198804700460a9ca4d83df0cae4a746af81470d7e1e5413c876b2aa5195e3ca949b003618b431980672a221aec0a388f50d921d0c32b48f592d25662198c04700460e7419846c994de1d5235dc62d0c6624da198c023054e526c00d862d09ee0cc436b88ef0da612b40b784ed275a00a410c804312921aec26d4331a936019c198951107be051a32bc9b1135900860108047060f0e74011407185a61d4c4b482fc80430084038877505aa011c1838087946a195a038c0210eea011c010807129361b2447a8a35010d23d603880210d92011ca4d848711ea15ac19748f580e2008466386c9808e526c01182a704fa13dc32b84dd03ca0b6c2438a2f24b63e9468d94cf21c50c1e02080232a220a9c00c842c84e716946ae4021804212040238021293609cc94e8d5f010d09ce00d804700460a9c010879500e20c1c51a87af05fe0c0c4e482d30416025c364856f0022010c3a78bea804301c402384f700460a9c36b88f5012259ac4b1802100fe1aac6ac827292c723bc369816f095a20dcaed84ec91eb011c27b862d003623bc35d86570da612b41838949275a4de426d46ab838e0c3452046578046195c83443f38036348c47a4071808e008c1ce807087470cbc09482d880e3011c1f980710046274c02383a30eea1aaa1d1c9d3008e09f411c8067043637f46ba950907be1fc403f8d951b5a047406082d5019e20dc15f81e31b3204341a28da91b7637041d18962926f1d4c0a3893693a7011c033949b07435444043c3bb157214ecb644071808e008c1d087750742011c1f980670c5a18cc39789d301820b5c0678111021e01fc3fa810d13f61d3c0388dc11bfa35d40438dba93a718b43198d95157224de3a9807f00e10e861f9804700ce0e849a3871baa220eea1d0cdb70741195e13e8e1c87e7011c3168633088209f415383f30ba6195c49b86ab8f2a019c35582d70e8e5a8450a46ab8c5a18cc03f80710331195e3ca801b060e28d4038896906050fce0238441054e174c1f983df0b830a9c033862d0c6601fc32b80c1106e27ec2e080708caf01fc31686331b2a0b64038832f09ee17e405e96a52d910fce0238441054e0fcc2e9c441190e4d9c0f243f3860e0e8602383318036019c27b809709d2139c021894909b61d24355430787d228d2038c7450e96287c4869436808f01c40238ccd0e3601c490a804680e30c1c3868071022e0c1c2d689df05ae01fc4fe95dd2d7e17fca4480150b9617244a49681106e06644f2430780e2045c06a82d705aa011c67f93172a4e34f421d833106e21c1425b8d0d1b0209343f88805060e344c21989f7074234c411c91d3288615345988ddb21d10c1e21d934d060d0cc60238071022e0b5498b843b05ae33fc06a89fd2bba0e042e98d1313ee08e427b84e909ce0cc41f984db117226ac19b91f087e7153469883f28ba7011c038811705aa4c5c21d862d13a627f4aee934d04721e544fb855d27f6174c32b49d3822e0b5421d89fd2bba) (ReplayFast.packedGroup 6 0x4cc6c843a1845a33e2198c7950a7618f2183c6e512ad0be62c586d52bbd0bae8fc826b0ee212ba174c76513450a0e7e991171e722dcc88841cf971a3eca0e2ca5d21dd067e50788be831f36340648b04808b01145488283195e002a0c3c5350f61050e726800b1da903662da80b1882e243a056c44721f902ae058914f137e036202fc4c9008d004602c83070732017c00d80470b6a02b438586f9228a00440a185732a0618d4689864f0cae18744a583330066366468a8db51ab635d46d484030156063a0a1c399008e0f7c1a8923709922e0a056c05907320e7402f801b008e16d403c83e9015a1e441ef826f228a00441a885490992177a057c31519ad02b631a8d130c9e2074b1788bc8113420439a907c80b30164303804700b250b402f801b0b6a09f4154847f228a5afc2ff8ee5001e00542c585cb0b921cbc26484bd01120f7c05690811f52388483d40ad93ba1e543644089a91216d453689d7192d016602f80470b6a0e0402c8023073e02b42b995030c6a344c30586190c3a11fc8a28ee505b200341e383dd066a050c21e8089099212f40384089803601e459b801d06260b6c8a7821108f2132405785e701121cfa057c493015e02140c3873e828745140068ee506aa499403c82771b022ed44a3843f0992050c4cc824b0fe204745838187210a524c829418796d614d464741439cae3d842238f58815b01641cf83e70046017c00d80470b6a18b41ef8a0f015a11fc8a288571d0611ec487800f1b0223bc42a865326ce252455e818716d641fa056c0470b6a01641cf801b0c5a283c1ef83e70046017c03c826f08fe0c4c741847b05b2243c6c0885d151e17e44eb8949042249ec59890d71e723e1453f911480b30164056804680b301641538397008e16d48a2800f001a11fc02f801b2892050cb13827b0b122564689819f0d921dec3ca867f1d2e41c483f8187088e33f20cfc25500661d143a589490c8a26ec50f86dc80b3011c02c8261015901660238059015b4dbc1594035815a00d401d8ef6815b3d1401b8eea80b3011c23f8059054e011c2da82db04fa017c77280ad05b249948b596dd2bf2182c26481c5033e20143f8824b133107168178f0908e240ca0cfc2c11032029478a40ad8036017c02385b504c6050c132825507d20e04169861d058e0bdc1a8819f0c6a1674ada864116661dec3a58187038a102202cc26304ca0a9c023827d00b211fc12a82db00be006c02385b502863b940cf83c705a60f7c19a890722d649942b988bd0c16186410884790876132405680af039e0ba440688050f961eec3f8824b1e8a0bac77b80a5038203340a68085024a3a82175c7190a6a0522174c2c11032029479941cf9c9211c482140afa08a073c40287f104963f4a056c0ad015e0bec2948535062a2ffa0e7c2c11032029479a419f87d20b6430e82c705ee18d42ce87950c8101661318265054e011c2da83e904fa017c00d838108fe050c0e783c707be0f4419a890722d615cc3ce88bd0c32252c10886c30dba11e426e854d097a01640cf8e11081a294c2f08504833f445c8889095222a3b5c6a68fd280b3153402c819e839f08ec12a83e906a20b6415d861d058a0bd417b86352b6a37c4397877b0e960d4418c8b331dca073c0e28133222e44447108fd2838b0ba45628c0517ce31fc5fc4133838a04ca174c2e905d60cc456042ebaa662f943c38ab685d32f7c1748bf4839f2ccc0e7819f05d60be44a986fd14050be62f08569173d0bae5a28b93170a2e440e28834833f0bec2b1414789aa2ce46314143808e54341ee82d90c3a529c3a2874b07be0954019899f0c8a23bc17b89ba825f098c43f40879d2e3ea48388e3920fd01c674b8fa920e241f482890771e2e41ec01880550f4d017e2688047808e008402ec2ad004500860238023008e021c048809300ba0d141a1802101aa08d4453402180ba0d0c03f8339008e0c1c04380910b661a54153827d028e00841c0807101820b540678111021e20dc08694a32c6a50bc0a1812f14c227bc5f78c9300bd021e02e8695008e0a9c0a3802100ea0e041838397068604e40438ca31212010416a842d10ce335466285010d8e05943be8486810f021c023813900ba0d142d982a7004201c4060804105aa544415f842d00c60184a178a3503ae0daa043c0471abe01c602e83430042242202fc9430dda2fba02ec07100be01741cb8047060e051c010808700fe095c09c87770eda1d9c590815b1bc504e6008950680e30b5c02e8047060e0a9c13e81470042540c2cf8071010f07946c94071833e0b6c34d405f80ba1ddc023805f1abe01fc048811108221bfc1a8405f808e0b6403f805d072e0c1c0a3802100be0d4403888af010e024c048948512165a0a043c30703ca328c04340718c9e1ddc3b38771058a0be457f89330412004400c80971dc2279202fc05d008e0a9c19b816f0eda130426685170745017635d8397008e0c1c1538147004201d432796c300be0f741a885cf04ae526c03880c105aa544415f801900c6018402e833303ae24bc11b83a106d501c61ee839700e207ac16c8237092e4544313405f80425b0c35d8397008e0c1c15381470dae024c89a80912cd604e41e382d705a60cd402f84bb05d63b84075897885d75214aed8a09274e36cc4f4405f860e024ca4295db0122))) (q (ReplayFast.packedGroup 6 0xad41e883df04ae0e6c959835916e90e6e287865f167d0d669598f050e2a2d9a074c2d907ba00141e883df01d2273c5d940e9800a03a46558d2117c903a6002838516e22e2c5cd8b4b01d20d62195c023047604b46ca85fb0bea001412384790d96265432741779b2a17d437786fb14b617ec1cd412d84761c04011823b05560ab409680cf065504b6260802301820efc36f827d07ea13c40878111004602440968177049220da1face3f21023ea4834867920f505de088810f025a008c048886d0dbe09f498f8177127229d40e38719021a55a21dfc6df1bfa36140f18e311b9a00fc1fa432b8222043c06082bf130e0d3a086c5a9049a1fdc459869f282619d4849402584761c0411d80250eee1232012c023012608ec19580250bea0444a8a809100520b5c03f4025804603c4048832b0222007c060810d0476024c2fd8025077e1236b3584f12d210efe3b888c118450cae011823b0bf6024404983bf003e0094380848d11520cac2cb448d804608ec6ca83bf004a007c04c848d0b2225143918468891b365404c88fd0c4625121dfc023047617d42fd839b0fea11844688d95000a265431a439b80fe1654002916a856b01fc1e381c70c76197a11dd42d000a5b1c5ce96bf02a6008c15685ad2bce522431a85c90b9608ec002921112921d4ca3f423b804659ac0028635012245ac4fd8363106e0cba10ec61d05a6374431a41538902001400a84f52d7d021e357866b00fe1262037c4eb00dd01a61ce8397008e23d43de9313010e0b5416b8153056627b403484f7043a51b4a2186491ad908761ce84f7072e0acc4f6931726261ef413e801b1a06087411d8b1f083a53e427684bf108908ee6618d31146e391a10ec33709822982034c79b0c9a1de44cf967f149601a40eb935282a7021c16b82d5008e4c4c3de8397293654446af82a700c601840338b1f03ae0efc15a86af1089021e02393130c560e741cb827d0036054c159848d09ee13740438649043a08ec3a0804d174e0e6c2478b252cf50e6e1ce84f7056622e42eb84eb10fe34bc461408784aa39cc043931707362c6c57a8b172a662a8a246c2b326261ef4317839d072e1e6c3268779133e19140f28649002e27841dd423b8c5e0d141a0833705b2309409482652722098c46184b5087d0876b7184951171054e02393130f7a18ac1ce801b29360a9c0a984b309ee24141dd8d592d92192429d93a728a6230cb3d823b0d5e13ac246821d20ce1e9a259d3130f7a1e6c3bc86491ab20eea0a9c2a72936011c989862f11ea0e7413e801b265a19b43cd84f7120a054c19a834305a60f742598d592d9214ec25a88c289670cbc57d8d1b097615346bd84f90fe221bc1db898506da45bc48543b79eea439c8789123207d054e0239313073a4cb4336879b09ee241415387bd11ea054c19c84bf099605bca868517030e371a0a9c04705b24c4c1ce932d0cda1e6c27b8905054e526c3de862b0c5e23d413e835102a6160425d93ad012e00ac28684b3076e0b62286d151279e143429d8a7a8967173c2dd915c876f0edc25981b315f635ec3fc87cb12120db48ba890b9e6e11bc88349099eea562c8754905942e4de247ac631008d2326033937883e307c445fcc8b06162c7245ec98b190115666178bbd159e156462148b596d20c2c551408f805e023a457cedd0016393a453cb111606289458e48899c06316a431cd7718991a3625b868c83e314d42948bf283ab08d40f8815102ae075241ac5cb192d20765ba8c730a4a32a240cc117101b0014405c47f008d1f1e00287b192de011a3d4c5b5008d01be03781768f4f0e744f845d9888e3cc226dc45909b516061ce84f709b656d427385d8851b0b3401442038d160a343bc41e78c0e160410185ad25ca1134468894883ab079c5dd81d48def1bdcaf8474b84225a64b204745921a10fa2c4c74f0b111cfe4de82b88e63445476b90fd10d23f4a38ecd3322dd1c6e03f871d1705144e17484ec883f0f6420f450d8252143428947199f3e3e6416e8fa88bab0ddc1bd85d5249d0c160b4830515be59d228fc5e12b6502e610e8135017106a661c8c3f17a62ef2039c51f00e606a2261c75b09851bfe40d87c6830741fc0c190708dfb1e5c36446ed84c24d9a36ecf01020639f236bcafd1a8d119eafc861b288a119a36ac94f0a311b268da866c8d8f3cfc727829d1df51aee78b907708e241f22ddc21118890dce1b9819e88cb535c7d442e785ce2fec232429b853624742dd429ba0fe3ea414d905a810302041ed430186160c0234dcac10a5e2b1a33fcedb1e7a040c84046578c8a09ea320c2290209184e58986131795061e0c38c01180e14a45fe4363a34e0d8a31ecd2918e1189e3138b290a522cd2179cb2d16762c341798b228c2714c462f44b18a9a12c430946278a5e148c597460b8a824cca2cfc62d10151626316874b11690c1e147830687e7292c1f941878a62061a2b4c2451bc902e605c8cba854700141514485873212122b1c7952aa514ee3288dea8a131864284449781aa2412249c6851039121e1cb802288f709244ce4479848e2812208c01b000a2a02206c01b000a2702086c02502190e2e12289cc83130e2c0c444098b5e263a201c09313e50f56393847886eb09241ba43a387aa23ba1acc3c906b10e861d08566817f083c10b80be8267) (q (ReplayFast.packedGroup 6 0xd2c26893b52bea45740f840f987ea158a038c3c7006a13bc335856f041a082c103821f26a617f42f985ad0cd2176c002801b0c6218ac24c82d705a6283c33786890d06467c3458a5f24ce188c07c914b00e2363410a407180e20d3c268832e80e30f1c2ed93b506823b940bf8070806b19ac2b7820d0be616b4002801b12961674002801b0cd615bc10686690ef2235c2d685f3041617f413e814f276a57d48ae8035068213440f8c6690cd615bc106868b040e467c341868909de4d4c002862301f20dac0f88fc7220226cc39a8a26806b17f4335814f0ade0824334820d0d1616b4afa837f0416457400293b50702006c3bc88d70be62884103919f0d0619bc277821f26a6176c4e589bb08fe0f1c01a86230d76452c0bf821599920bca0bfc30b0cfe535c40e941b0a5214d4aa88be0829f19ac2b7820d0cd21a2c341834f09a219a4335856f041a1a2c2f98207233e1a0c277834b05ae188c19740a38e4e08548cf404f800a41f4027870d0b5a57d480f8287276a3b5c71486690cd61964315824d0b9e18147ca87110b7243f405190ed088a2b3c17d82d5208a0bfc25740a38802407c11f8ed700a641f471584d108fe133c25e8f85006a3ce417d814f1fa6445c8889401100210940bf81790b5219d409387f105c60b9431f88a3014618543f5424d8cd2001483e804f0e1a16b4afa901f050e4ed476b8e290cd6176c00d84990d121a0c3458fd32222445c84a85a9049a00c409587f90fee213c3e588b306c20a0c268847f1f0a3ce40a78e091ace1412141c00520fa013c38685ad2bea407c14386690cd638a400d84990d06445c7e985a9049a1fc4437868b212a1a2488885f30c564ed476b805321da380414484451ad20ba487e84f901f1013e71486690cd6001400d90c1050609f42f984990cde1a24341868b1fa60d3c8889117212a0d2c2d4824d09a2101409582d705a61fc48768f391b8e411408e886f007e09049a287cf1ad2129c0278355203e13e426e827b083e119a141c005218216b414180230a3e282c23f82fa85070014714862b0b9e1dac334866b00361b7c38082ed118a1a241bc868f05ae0a0a1bcc6691c5219ac3158005003623143449111112a425438091170be21b7c2e7876b0b5a0d54545837910460c14876926709a20b4c741428990de43b401f83ff1c5216b4334866b000a006c4a588eb0b3a1c9c3449111048635a405084570c3e4422143c287051243049da8ed6860b085c1bd8a4480d705a456f806b0609090e12194768d270b5c26984d10d2603040f185968d271ddc3b4866d0d261bee019825507ce14ec2688da5016d1a4e2f980050036134c3b78773018211fc46181e309821a4a37bd5110ddf019425943f58b660fd438146cb81de063233cc79b24a1148e291852918bd19961ec93908cbf445476b8fd311da43b2326c819057119163ba8926835706ac8f346398a6a5b3a209c4130c6918a699d88f28c4703e42e9cdf31b65173e33585ad000a006c475893112061812229c675024e1f244598dfb02961a7c3be818108a51716303921b016d0a662d480310532093a2ddd3b5069d165e023834a8b2b0b5421d45818556008a2bec70d2441152e0b4917913d914ee012809c895f0b74609441d854e008a1f1c1930199036603f841d03a5025e4dc809680431afc1f1863101b202c40108b9488271e445158cdc8823035408b41098cfa0422199c02904ce0cca058c0b10c620f8c03f86330c5a10443a787490e8612bc06c88f50a76579ca44893b0b9225042098215041a00cc6ef81ef067e36dc6e6835710cd14ee35288fc895f0354012912d0225104606c84af01ae104405884af07c6010c1568352895f0f8c8a388f5172902c631883e300fe02c429d80d701a218cc31688f505aa485c47d86070f862344257870118e114ee1f1854b266502c692985b10161036623f80d88a3f001490d850f813a02da286c5b1243512ce1588022891b008c2f444798ed21dbc3aa441182ae01321fac7930b5e1d0c314866913622d021dfc6f723510ea618a823a87370a6c0c14393862a147c332408382ce020c3c0822d0ace226443e93ef11a61f447308359292e37a42be8e7500fa16842e181270f99020e04183932b290d660b393848657516cba042b58c7231ba13cc3911b8508ee11480850f120e44af193e883ab008c08b418d8046046a0bbc1770f16556a0bbcc5b0f0a31720a9c3e711e100960118093047617ec8a28024825b01fc511868e81d316a413c4025804608ec15582ad04fa0094a55812d02ee03a40a990c520b642d47ff8fb71e4216a418685c50ba5054e0748023055a08ec01294ab000a054c0c68b93216a13c45d0418d800a008c156823b025a576c074878f00ea0aac0bb865b1b2a52140c682b51ade0f740ea42b5a9a62f920c6c00500460ab411d812d2bb603a43c78075055605dc32d8d950bea552c37a8707031a534c65e418d87be345c6e8415381d208ec01182ad055604b4aed865b1b2a17ec2fa815300ea00142088cb71756059411586f5031a095c4ca87d1180633ec41e936081d3008c15682ab02a608ec012812d2bb6196c2ed80050656528c0748c7701d20b641e382b512ce2dbc12b92b316660e6a15ac385045632d463686390cbd03a607482d9056a0e14aa183a90c7631aa15ac3c70466) (ReplayFast.packedGroup 6 0x73403a8af309de33620d5c083000a05cc0fd81cd031259141c8963314ae552cb264173810600141ef83b70312020c0028ae502e618cc23f88f5039d05ce041800501a62b9410f86bf0d56009404883df000a04b40b987c7035618f4158421f8d7e020c0028ae50d5606241ef8479025a18cc16c80cf08fe23d41a98a75039f00141b0418983121e4404180050d562b940e7839d07be0d741a9843102621a4c06980cf14ea191415c82af05160cca0e7c6b30313020c00281fb031258cc0e78695078a164c0e641cf810600140fd81892c6614bc1e281cd04561aac572839d039e0f741e8843519822fdc38a8193043e112ca7b85850632576cb5d444b8a5e122210fc0050182034c067842529ee4cf410f4435861a2f446908c74839f020c0028ae5073a0f140e6827d0d560d741a981310862034c06787f5084a11d40e74431800a0eda1e2c083000a0f1c18780d5076f04b416c430f810600142e081fa83130c3c04180050312009457285f504720abc1db80d3019e4d341e241cf839e53dc1c29670884b1b4445843c584aa00cc49a895f09090ede12a8033004a1e6411c8005009624d43688514861f1c340c4c083000a2b941ce8188839b2da41868b9283131e64041800515ca0ae404882b10d722962041ca35039a020c2fe801b073a2684a654083946a19640e691d70f120dec52783b70f2618bc31588bf078a06241858bd107ba22d44d2808312fa22f43f78c6883130dec5278a35076e1e4c45f852f078a1d8c11991d70f122aec1ee88b507221384187889916060624aea8af4878b28d41db8793117e0dec52783c523ad10063f784f6878b583c45a43b7946a07341bfd32d06d90dee51a81cd265a0de63cd836c86e70e5c241436d806a19b2179c5fd073a2682174d205056d0b2e8ac943c825b04b416582d5233904b601282cb26de04b417b82e8825b0b2c0778303083a04b401142ed89d20f62096c2cb058e0b4c1f482ed048e0d4c1a581310fea0ae41578a650b5a0994130812d0fb90b2e30e82f305a60b2ca53804719ed0b2e16a81d505a60db416a82ed022e0d2c1a982cb09a2515c197436d85e618743d486348597091c1658a7686c354a415c42f385aa045c169863305da1874123802500464dbc048804705d20d4c1a5815d05960dcc31e42ed8d7e2f32174c04709650a4602f8588851715a42e6834b065223ba144c56905610a1e26780468507172c01a857c849b22a404c421fad3a44846714215806200ec72e420f8f121e3c672410984624b8c08441f183e23f542d18fc283e316942d590ee83c319442488431086a026424a81e10b9601e437e86c90f3613da0f0c6510922172c2eb80992d6a0ac42e585d70afe0acca0a806883b313d430341b584fa008a0d8c5cd0af9067e01f85a5052e094483c8cf0811b0a442df8053006209443f887fd04be1fcc3d287f90f6a169422485ef011a5adc452878509f9063e72685d91e75053e457911b088e440a09fc13f0a6a14bc5fa413f8896339a05fc5ad291217fc6888d1281771324051c005006a37e40344071aa22357c030806303ad016e336864912e100d6335866900b6030401a84c9000a133416b801b0516126202dc035099a19a433580a300b626ec03840738da612d202dc005003619ac24c86690cd6028c01a8753099616b4169814f000a006c2f984c90b221a24345805b041e084483381d924ce452c05f893d027e1dac50783d104fa2bec6bd87f90f960f1c2fe85db000a006c1a78381276a57d40268073017504fe33580a300b6083c33485ad0be600d43a984cb0d16164483381d9017e24f4108914b0d120b4c0a780050036132451088eb0e4e04fc09c949b036104fe002801b0be61c9c13e8afb1af61fe43e5821124ce083c1e385fd0bb60d3c0cf83812bea02ea05fc2112296001400d89a723d61b4c9e6801714422fa202dc0350ea619a4051866b0d161a242fe84cb0b5a0b4c0a78005003617cc264805b031e02fca6e813f0b7601340da81e10ad6274205fc68b003624f405f85bb0099063e2f980050036227c57d83c5078e17f42ed827d134e12446bd87f90f960d3c1ee8381276a57d41cb82ff0177063c05d81f11c2a0edc36e41f1810a05fe3048e4c817722d405d817e831f00148dc821482ff05fc7ba90f111ca43aa0bfc14906d9016e2d6805a829f028c01a84c90bfa17cc2d686690cd6001400d83bb0c36419c2ce814f00b71d4c02d862301eb14e427b405b8d161a0c34486d3116e12d4a738bad2cf6003c00f80f529ba06d402d856b0961053e33580a30cd2001400d85f30b5a00d426483bb0c3626ec2ce40a3806a132426582bf1bfa17f413e800501464ed4043c03307ca0fa470b8d851b6e3494a2b8053010d028e15f83e7000a377c6b7818e810f1b3c6d04035800a006c33586690be617f401a8087001e126431885ad228a013c0518dfd0dae11cc07cc693057d028e341868b1396001400d84f70da612d40ad8186810f16b4334866b000a006c24c80a301f200348a2815b010d03e6679808708fe5432051c66b000a006c24c862b0cd200d42fe85f30b5a03e405182e909ed03e63188187009d021e49689ca806b00d402740718cd6001400d8498806b01c40438005003617f4335856f041a00d43b5807101f2082c2f985ad0cd209f424c868b1376))))) (q (q (q (ReplayFast.packedGroup 6 0x16b423f8047055e173440895e70546098a2a4c22f2a75145635e86ad0e49143e16b905e8a0b1dfc9ea4503804a206227ec12d2e4100063a8807f000113867ec81c11e8d137e15989ab05710fd60428c3c800300041fa4071800201c205fc001017d13660008a3c898f00042e744c580021d12034c00100d1079e00081e68407000410144a980021cfa05cc001017111d6000859e8277000409d41d78002075a1a6c0010699114e000851488a300043104135800204d2216c0010c050fb6000889487d3000450043e780021bca1f2c00114290e2e000838a877b00044864347800211421a0c00112950c7600085488637000449d4307800224e217ec00112690b2e000855c857f000449842b780021a2a09bc001026d0ad60008914855300043bc428f87ba221a142d3d9105222043ea92c7088e4a7a140c22b111509fe1178315056909c642e928284c700044a2425f8ed6219212dc37100450966110952a83630aa40d842438712486a114c00f003e04ba109c00f0425086e2d28258824703bc34281228433544416c4213803e09c2097c12f10e5066e000807f06e2043c088819a841b0e5c1ee8cf72665078e05b8078839f11148c3419b8fea04d41a841538d722e52091c2c5229e0bf4131876d2de227e41e141198e2a1e0c07c8381143103e6a0187e311c205044178d55069d039632481cf2dc5023611492732709021e16283bd042218a201cc263085900ce0c081c102910006000821b041a00e4019847f023100e60008769041a513a019c77700721da41b6800100660954267808700220ac2043c77700721da41b680010066095410c87730b62021c157870d106a17fa043d42d000100e61f48039000208340118757010e01e46fc827f08fe1324a269305132e2cc40274087804627f201cc08700723702043c001010e12f46dd4087806635d40438dbf050a02346ad803b04a21fe43e587f110de000433a8e21095245d429684c91b79021e6ba808d1ab616a401d80871b5600cc2ed80f91b62263468a87f10fee1ff443788b301ca36a4a198dbb0cea049c7108e09094e508c3be845305961b02072cd75011a356c07c898d0fee22cc3fc87cb0fe221bc08e87fd0066021c6d58db11a2a014c2ed85a90076341409286772926048c6dd8e21048612a4a0e91751c12508c3be819b08a6088423a80e51ac1048e25e800081f30004a168756811b1344000408780020e040438dbf011a03e46e08001070213446ad86df006635d414085a9131a1fc43fb811d116638246dd94331cca36a207cc0871b7e1c040438dbf00020e04046c03304aa054ca1682ae810f0e04000803304aa0f9410682130bb60a3c0438da9011a03e419e82b11b5a0eb421986b302a503e62ed80871b5202346ad94331b7637042d086e51c12232c3fd86e91ae902361c0803304aa0cfc1588122810f000404384d900660d5c14785db070209541f38dc114261b941588c2a810f0c641c0834f0073133c000c0330002021c0f18dab051e097c6fe8039000200cc04381e31b560a3c2ed82551aea09443f987a50966021c0f18dab1bfa00042d185db006629f468a830700a6519c0464087810e03e40f1c0470002176c6fc40f98002176c0198255096600042ed803304aa0fa415b80b7236201e2000cdfd07ca0fa400080f9010e35442378e1f28ae0b6207cc0f9010e00046fe83e507d20b64a2b8e1681f300040f184c5057e09fc2cb4087818203e2000c25b00020afc18d8dfd00660954023803500460efc043431b857e37f470b861b0b5a00cc12a831b22d5096e000869304b634e413f8dfd08e611bc6de8db50ea625ca13fc0350df5096e349825b067637f41f383e906820c74433827f07be16b4a1784cd09bd0c761a0803304aa0c6e05b82e5806a14ea13fc033098e34ea12dc025236100060008347000200cc12a83410562379c091ca1302a500060198dfd1b7e363c26b87f711661fe43e587f1023a1ff4402827f07da35c427080391a120f741ef82e51c82048c1698da7014a0b742b882c1000e015c00085770af6183c3088e550442096c38b87090d410b960198dbf1b1e09fc684825507ce1a5419e83431baa0ac46f3812506ae0c6c3ff831d177230b4172867b03820fc4ae744e181f2354212fc0330b7e37f40f184c51b0a0afc01f82510d261fc46a98d3b0ffa0d5c12f44c581f2131225ac0050a1d12c62e68982848b091440f864b05f21e8a257c02501d6008c0dd87f48933014c1204491800a2d7a066c1030199032e26e8681019512266478c42890b12140e181c11e5512166e290da88f3049c38e4475adbe236ca8f40af862202ba233c3111201115e0e181bf1e81112e2d381250cee34da10ac2151e8a00bc737432b865654c221acdd1084b13348df43c5882e0d4a12fc84f000e097a1dbc6751ac90dc63498a7486df1f4c2124243880a090a039c59900e5069e0d389e686bb18bc3d4412d800a04b20edc1db0d262552199c24506dd0c3e8ca8920851700944c9424786e20ae210fc3e9191907ee1b68f9480e7162c03941cf8b96269a0e6c247123106ae0d7872b26710626abe82b882e7140c35a93d68107020c52b81ab01060014572817303f607340c496450722593c115830f2392149441e88d3039e087c1cb82b90bb613bca3c8cd8843f59c465841cf800a) (q (ReplayFast.packedGroup 6 0x5460b58df681b309b4a6284f707020544002807103121ef4989826d003607ac0d18b2107ae0f0415882b900ca0cb49bc88c301b207cc2eb94f883d70e040a8800500e206244ae81510c560e040028071031218bc16982b1057201949bc949b03d60b3c4db872484eb501c64b426d84da001400d838100e2160c2c8858b13c509b6038800500360e045a44151870201c43128023070223c40a880b70b6a001400d83dd0c5611fc20b81d3161105460a884b700e20f743178a490702008c98b84cf078905461c088f104d609b4002801b07ba05441638cf30756230a0a8c64b000a006c8a7821728aa230a038c035070201c41ee88f102a2008c24780b71d0616bc28f4245871e0e445b1407188a2054401a80230702123c05b85cd04ea09141a6826b060a0b1c2138070860b1e5c36885f70b9a00d48a7837506090d363688035069a12c2122c2750bee0e0401a8023091e02dc002801b103e0c9412244518bee00d40118381091e02dc002801b041209d4b5d8d45069b17dc3cb85cd06e909d62fb879702a20e0401a8023091e02dc2e68005003609d43d18a8305920f741a6859c82a300d40118381091e02dc0a885cd2441054601a80230702123c05b85cd0f2e05440ab8825098e09d43d18a8308a241ac1ee831d0695131e01a80230702123c05b86d102ae05442e68035102631e41ee82770962005c8b9448f89a21324929950c88e72df45a1446d91aa098a090c12113222b5a222c12d2505110e2f08ace85d3195421d8c8705d110e640c82ae885f00141518ce0885314bc6294129908604a20edc1db1abd109e06b804c882b00ec4c687f90f961fc44378e2122de14b48ba438b931a1fdc45987f90f961fc443785a9024e19d471084a722ea582470443898c4e512c34d85310a6a2cd209ec13d127d0d1602e82f9899e1c042d780350a3d0bd618a9592856b0c44608410981c20422123c0050036207a0e3c2db038e2172102c2b10572019432b40038006477a0fdc0031699075e00196de81ff000c07f419780061f9a0c1c003040905ae00187aa8257000c3f4412980061d82074c47b12fd018e031937880e30bd41c5405b8c960be496c80b6800f016c003800500361c044c4405b8e0a001e3cb8005003618ac16b862f11a2001c38783ed0695001e23f879707021c341c4800702d64944323805b00e210e4a4a8e73048e13cc6858a8880e31c3436f930d1a16060a003c00508fe1e5ca60816b24a2191c003808300e24c5ca6e843d2c56075c5254007800a006c317879711ba19bc0b5946d05ae11fc36f89b5000e03a488b81971fa503a6236910d032e3f2a003d0ed21e23f0c8778735052e03a2001c007000604a4066c5af0b961c042ff803524f9001e71781fb088637fc6c380cd00ea17a40948415056a35ac00395091b9604aa066c0cd03f604a471783451ad60ad420a4345868a04a20fdc0cd084e349c09481fb0829000e0018e0e83f7000c70781fb0252019c6c395b1068a0a9c6b58db91b2e59246e584d6884f378471781291b0e109c6b586e90fe221bcb248414884f134c09442b5a4be23da0edc1db26f1000615a8751000201fc44742b5ad86344c213400180021d0c15a4427911e16bcaf384730b39000e0948003082b12fc712400383f6000c02485b70251000e0018dfe86db49f42d78701033f00d42ff400782520cfc6e740038006211c3d0886f2c92067a001c1290aaa15442a9836d2c9204ac25284a30006001c2ba8579082a10bc22288590ff6109c687833f1a31109e6b5812900460cfc13e95091af10db6438881b084e067e1b6819f025210a4717947509a6355a214c4291a4d109e438881b0852349c21388711036067c0948d9728ea38ba0fdc1290996033420781fa819b04a42678dfe805b00b406641a58a7a069411b81ec82571a040958dd68887133c09444278886109c72d44738c320ad20edc06300c2076a237c4ef1899067e2aa85532a1d04a671981290b6a45140158d870b5245ec3f8886f2cba12f471241299b72067c71981291a9237842378e252cba21dc3fd845b1b0d11be0cf84bb03f5118e31a86f50e0e0d02094c19f025207ee6a48e2b08e637fa094c0470c5636e40cf8e331a9237fc2378e190252142c2838e252cba21dc3fd81fb1c5e00d426341fb911a361a094c005003615442a7812908c611a49328649001e007c247838903f61e6c59480bb0241116e2d482932921109e8c08426833f36e40cf82d50a9e144423f8da31b0e37fc6b987f110a2116c70c861b28da510c9328cad08fe011c16b833100f200540c44511833e0b542a78da31b0e144471780251a4e0a54018824b0fe2214422d8e1928da499495582a317ad14466c38e3305ae37bc16a8da3052e5b2c3f887f90fee214443788911166116c70c861b0aa2153cb2e8e25287638ac39a85370d3a190c0e186e51b9e35ac19b8de086db110c213419f833e1e6c23f8dff05aa368c0028e330c56361c01f88cd0fe2214422d8e1928da02cca2186492b8e51641b684c7257e14420cfcdb908fe37fc16a8da3000a1964719854f05ae361c6f7803f119a1fc4428845b1c3251b4a2192651a62158401a8e2f0106067c2248e0f1a4e019c10c45618c6200140908802885315542a98055088a10a2208c023082115762c486b30ac22ea2151c025000a) (ReplayFast.packedGroup 6 0x11c82d86e51092328c7d4905b0bb6094425987f708b222cc1db907a807b3a5c20e85db1fe2342c2df805720d200f42d38fa904a21fcc3d285eb0cb2011a02bc2530bb6342c7f89069007a3a5c03385a70d2a1b7c7d4802304a2015c70a87f10ff21fdc03f905f0bc204743e588b30896414404481bf1e2e544408881bd003e01bc1834089a0be0504ac58e5520f6047ca1c869109ce50c427b8d9d097212ecae38587110e02246054057a0d200fc12887f90f96015c449833520a1015e02b82d71571015e83486e3007e09443fb88b30fe204741c083ff0a420cd482881250cee190ca49831f1b060d7c0c9822102a24ab491180570481094e2ed8d0b1d2e121c11f421b8196333408587010b5e086c834410b8b5a042a09ecccd1731042e0658e9720f6420483485a70216094c09e8ccc84a7420483d80cb1d2e41a42d3810b04373ea470a827d24360efa09ec5cb0169042e36f870d0216416a065c05d027a008c13e85f5019504f609e821b0046050413e803500a602fc83e421b868a000209ec4bf036a3ea4834805d20b6340483881412a12032c3f8858b0b9a1ff47f8821b0d8241441aa813c819741a47d4905b06da4204a8487f110de094c838829720f61ff401281410b02008c09c8ff101961b043488355127d0a5ea8487f7116616ac70486df0429094eb488d0109ba256c83d423f959208fc7d490692a121fdc4598253210241a4a8487f110de16ac70a8ca3287250dc83d84dd024e129472a852b04e7132c83e4253a0fe416c8348fa90b561b94704839b20f650e4564423f84e6175c25940cb9f524144834827d047e54247f887f90556213483f80cb0bae094a065cfa920d254243f8886f04e650e40b480cb20f509ce83f8fa920d254243fc884d04a7396c838423f87020954157905106ae09541c0812504fa0ac47d4803b109e4204267821b86ae41a4a8487f10ffa0474360934520e2340483d42158b5a02d20f4c2bf004a07a20f9cb1b062a33a20f4c42f022d06f63fa810f026906de4038916800300045ce86a50c9d02b605695e683431734670418b81c609b20bcc89d057d04ae1318129857e02d2056ccdb0c0d01ee58d8b1d162e01ec55d40a99e4a3c8c79384151de9029e3de85170a3608448e889da80a741ec8408fa9082a3d72028c813119e0c0a016ced7015a4452013c52308523162005c4471f0d002623f84c909a2133c9b78009004e002c169843b1dca3e1488b8fd320fa29cc472838b0105002e2da9145001a009c005874d0e8e13141f284e907d21924b6e400b8b6a4514006834d001600b436485b5228a0034005802d00260d3426884cf09de01442c588dc80a310f44618649056e01cca868186805b344c31a843f09d20d02005c5b5228a0034005936f097a00b4689843f09de13c43ce402d8ec600143cd84650711002e26784d100a23e2401380090b6a45149b78ee5069a029c1698951024e1014054800b0382014c12887f10ff21eec016903509323fd2016c02d014a4122029d02b210a412c02986ce815325447298f431e363c3c783805305ba086a053c1691ce6137405382b905a649944f689a906aa0a5c84c4051804e00242da834d00a2105413e8d0b014f0b4c1fe405189a23bac01380090b6a451400784d100a2029c30d846909f23d7433a888d12361fc47b4886f1ad20cd47b140a78012009c02884cf0b6a4514005867509a211c47ad888d0fe21fe43fe886f0f760b4c7a880a506b600b47a7852b02d213742514051869a13447c34027801216d48a2800f09a24dbc772834d097a133c02880a70152009c2d4966d0e6a388c4658e210ff61cec721829d1ddd009e7c48457024e05343e487f7280204a4013825309f25b2488741299ca60a747a140a9899e13441a6936f001212f402880a71ede049c0548f2d21be3adc0e085a5053a3952054c34d082a09f46e98cef226d029e7eb8fbd1dca029c7a585a10151029e71185a11fa9014620285b5228a003c77288af00a23bec7df8f491fbe3f746b381270cea16843e2886f22de129c27c84dd2d9205a47e68f9b014e115411f40519dca10640288f6f181a437486d8127131a388433a85a90fe21fdca11886f116645bc2538e090e264fbc371921310f501460288f89223e3d04093827280a33b9420c85a90252049c0288d5d0f923cfc3fb8d4e825316a433a81f31dca3bb47c6873b053a1c5c48d87f11c421b8c37088050e6604ac1e581791ea6029416182bd0f72183c094818a82f31cbc09681a103d235fc16284de82570f3c71040518cea101409391751ace06dc0a58485037a1b1c0bc8d4f0fe221bca0d916f094e13e49f796c911063cd4028812a801312f488884bd1e6e13449b7834d097a444c7e88ed51f06169414e81c11a9e39543fc80090f7600b483d40a9842a3d147118fbc80a301440548912847f08fc9ae4375a7da515c3a58518869b16c42e59147016a0034278941e84070b5c025419f8b5a0ae205ac19f0c0901662d88059006a486c9309253291218c43359221099213448a284bd057e172416c8351001e0ee405a93230406457410886d480b30d342d886070bfe1734a168059055d0d362d88005004a181c2ff85cd087102d69c880b4865b05a41574305876a2e0214bc821268909b60c9818310660eca0f5c2970b4a2d3a0b5c213279d))) (q (ReplayFast.packedGroup 6 0x2e6188830080c70c346b140618c6611d2021c04301be008c1ef937900ca12cc01a85ad00c2256405a4061804600d437a870708a5010e269804326f2019401180df096600d42d6828b099a526c031810f0696018438385f5043901862d68023006a018430e83e1016a0b3c05c85c907720c6c2b68a1709ed043e0ed82d881bf008c268805d00d1023605396632c69021e0438c61011a0c3460d8b37049213f406f408d811a05dc0878c5d011a4a745e48795026e0f2461a87212c0a0234087854518b90236620808718c2043c62e8c6501be2d84046824083bb366c83a4137878e04dc0bbc08718c2043c62e929d17924a2c42087c116c2120456d8a67020d04de1e38087021e317406f8547046e31942b784ef0ec6313c5b08167010e31843c6822b07f220ec463883d10fa21d483a8c570ebe58a4a254087810e001456d82b5005d021e0878c5d026e2f2494e8c6516c2001456d822f010e03648e4883d0fa231041ac84ef189d04de0d9863118ca05dc09b822916c104de29a8005036607743c187ad193204da0bbc63118ca00140d981dd079e1e0c56d92c11835043e1198bc9021e31940bb8d21186905de0bb810f0466089c56d800501bd089e60d810f18ca08cc5e480e1056a4e3a0bbc10f18ca08cc2af84231792037c1e7800515b6482c11f8b60821f05dc3188c61021e0c341378c1a821f18c41198bc9044e157c0bb810f061e21048cc9300821f0e0408788f082ef30d41198bc90326157c3188177079214c42cd8253a96a05041c083df272d09062088ada8467094c0108c650466306c04382f0846708cc129824118c200843758c6484a70904124cc61166e0c3460d80230d2d09060108c65000a2b6c12082b5010e03641844087938e0f1caf5808720d60c9c07b8e0d13a909060108c6501b2150a11fc0fd166e192c3d7822981be001456d82b50c9631945e483cf044a1e0c53380c9045230d46be8d1d18ad08a606480950e2a1f643ef882f0f7e4bc432040df96c231846328bc9079e08ac06f8c5d0846482c1868c1b1a424ecc09bcc351afa315a06fcc6501be2b6c63083cf04724acc3658c1a81bf362c630408d8f1a03f459b809d010a5764615808d07020f7406f96db026e095460d863b0b1d037e94e95eb1d61023604297470402023206ec7f101be03743cf421b96be2d842f08b56837b3b7c2f1417596be2b640428c3e829b0f74999413783460c8447c413582b6125a087c3df2c86589436c83a28167106c87e4041888e38da005c00b1ef500a60118029070200940dd80b30082033c1b840b3870200940dd81110122043c09a883680831ecc014c02302ea0fcc3e380288077044412481bc80530444048810f004a02cc13e804103760ac401481bd06e2095408f8137005e11fc86190a9217e421c7b490af291e1fc4437941d141a1fe43e5811d0076203c0a6934504420a120bacd5f02ea009440690c282eb008c6af85db08fe086c08887c701225634158882b1ce6026424a81752c4d086e6af847f004609f401788e9054e2f3c04141bfa0161b0487141b1a85e0cba0d6ca55263d066e5668315186506163cc89d882a3590c477414baae20f445c74149806a0ae209ec00d0026003c0ae403f8b5a171201bc13d007e00dc797413d94a23f0a091c005101610c2077c0ef078e048c66187750a2a10c4281822903361932085d137140e12da072d289058a1a8a065cc5b19ae52d203fc005008e109202bc4ef18a100f604e94e900ca0ac2017c02f097a00f2017cfa9005e09f403f90691592385401a80571999014e3729522805f00bc7ae84c1007900be03f8e97005e060482d80530e1a032c066c5cb0429032e03f803d097a04f2029c03d00fe014a017c07f007a00bc029c4bd159100be066803d00fe3a5c01780530f92052c09290510d22092408f814901ca3ea401e807f097a12ec8348ccd20fa38540e180ca81cb172c27394b90b3a12e40d6845d01c9033603f803d097a16b456440cb85ce0cd482f4053807a014c25f908080a73ea442587f700fe3a5c017803d131a38b41df82e70e1a1434834818508b2333201ec07f1d2e014c84084d31eba00bc26780cb20fe38b401e40cb80a6420426984cf1eba033410d405380fe3a5c0298fa90532416c06584d11eba263413e8e2d077e1c3428640cb80a601fc564807f1d2e3ea414c905b20d254240d883be80a71fdc45987f9109a1a5483d8fa900a6032c0858f5d099a41f455c966d0a1d032e2d4807f1d2e00c43fb88b30ff21f2c3f8886f20f619d426884c91eba0e9483e405380fe3a5c83f8e2d11ee41a426880528113173410a407f81123d7403f81b500ba41fc7d4803b007a12f40da8089099e014e02984c920f901fe03f942d00fe133c8408fa90b5202247ae905b20fe1ba437287f71166382425e907a80ff02247ae9069019601fa044c4d120d2008c0a8802520fe09f4044415189a213340ed8ab881133ea401f803c80ff0a6c83f8fa9007e103c01e406f853608fc7ae40578b5a3a5c2e5836d21023ea42d594b9016a1b7c386905b055e0a6422c87f720f622cc704403da0d2176c02b8f5d1c3a1124651806f210200f411f406f8bb641a402b8f5d0b4608fc19c83431f52414482f81251caa070c1394057a0d238742ed92151946232402b84d32101015e00285db20d2) (q (ReplayFast.packedGroup 6 0x3c411a80d526ea008c025811303da056443c40f198c61c543c184910456151c2a08c5b18aa0674b6b8c4901e2008c08941af818230a4025953c8333021c61f84ef048105ee1158c911a0d042607e80790f06009cb5140eb8b161e441ef8434814301a4651409185ea2b0a046d12b18f60c2c585406980064c5c046951100d21bbc98b408d80d24c5c3778003262e4de403480910c3a0234169835300460a24b1a408d80d24c5c312863100460b4c996835319ee12fc197808d0ba50246001931726f201a400d82d9004602443b380a105e60dfa050c61700460f7c48396dd2c6a4a640f2954102110246034931700460ac416c83df07ba0f1cac692fd0526000c9bc8d7b0122028413d93912bf2453c197821101d6241c2658109827224fa075c7bd0cf23112050c0692b1a4bf41498d7b05b20f1c1ee83df262e008c15880910006006c03a858b12b22d241bf83790ef636345828081148d024698b80230fe22014034958d00060984050809106f233541c88cc481234c5c01180910c5e18ac20040918fe220140018cd50a0232b43c48090814301a4ac680030c4a14041f884f5195a02464f583a116f214bc44b86110e2a21848ed91d308ed000e98b80fd1946008c13e8093012201a4ac681bb02121b7c12b92fd056200a4aed8431034a06641aa836f2d760284075833b067a3b8428e8d7b25d2296459987f10ff21fdc3bd94a1100a1eec416839502f604b44f5941b0af615e4339867105860b0418682e105be07ac00183e31e750666218800512b209ea084d317004601a40dd800504ae4bf41588029290a10c408481990472472c4ac82fc834b00142228ccf0ca606da0ccc109262e521477096a1095e03ac6ac832f064625b2084d317194604b427b95db290a008c0dd810713ca13b420184bf098212ac256893f2abe07942e941078eca1dac3b886db088a0812034d3170046011c002806881c31c3401a802300c603341df80271476013a068c5c90429027e1c88ce880e316943f240638b5a19a4121406181921412013c05700420344297809f00ae1484030802715ae018c0708071020e0f1c003860a820f2d740848783020d04260b384f11895041e61e8b5d010a4b6a038c6b90f2e0e04239807113b1038603080d10a5e25ec068852f00c230f402b8027013e2b5c290810701c2305c10080db187a021c5ae8085074e41ac60441078f062b5c0a680c10a922d7409080851afa3024942406398b62b5c0ad8063010e1ae40838315045e19746378c0907020f4c239410798b618ec60b81071afa3022083cc5b0ebe2b5c03180870d722d7418a8783223a20f443e84f11896059c08384e31861041e56b8c5b062a1e0c88e8839105e056c0a6942501820c6495e81ff27c9018e18a8b5d047630f2030c0d10a52027c02b8521020e066427a80870efa08dc0ad847d00c6018461984ef079631340ba8af280c313d4043877d0332056c11b847d00c6042456a84ef15a6110c030410989ea021c3be819902b608dc23e806309ea021c1d4810880c72a6c5ad801d17da2d545af822f034a0fec38a80c1107231bc03192bd105e18dc9788b50833313d40ad808707220a3c5ad4109820a30ea083d4c500ad04160ad828e81a3027c02b852115ba0344082935318c5041627a808716c60ea462140d1813e015c290802718be0344631814d15ba08c43c7856711361efc5b180c118861e3c1188085020a080406c92ee81a3135462f878f15ba006c1b38a870f0e0f1c1c0838302b61ae4305835101820c8c0848e0d01a205dc60e409f94ae015a030c6c504560e4440a8ddd02820f1c443405780c2184c04f800500ae14a429a8bc3044e2f1c59e8bbd09ea08ac5b5808704f21b141c889af1bba35f4219405780c2184c04f80051796318c5b1878d0442015c27a80870d8a09142448ddd038651c204fc061020e2f2c294809f1785041e03085350a56316404fc0610c26027c59e84f5044e2acc277808707222ef46bb957b0452119a04fc0610a6a184c56e8057013e2d8c56e84f5010e2bcc0428c42813f088c1e3843303725174b4b8929183a0c64616838314590186290806103d20664598871f013e2b5c5148b5d020e0f1c74381b903ea5174b4b8087182e0c6419080e103f6309a083cb5d013e2b5c3188c5b062a4a2c42087c107ea041a04fcb5d04421c7c04f83df03e9027e096800518b61e345ae808712f6027c0d78e8707ee20f441f88d3117630f42f093c4813f027c9f1823f1d0e52fa11fc49b09564f5c62541998a42066411f4241800a218c248423f83d214ac11f82338d7e08ca11fcc3b15aa08fc3188c54847f2d6c1d484f5010d08ce1ef833083d301845e281e90902021c5de8ab3167a0e441c98631178d08b61c8827e83d3018427a8bc480c314842988bf10c622cf4116871f178e08cc5de952d1142210c11f87910d6207d41e381e900c21c3c1c0969c80c308b45e3952d047e25dc3b886cd00c108fe5e3808716d60e443064233977a2acc5e38b3d010a027411984f116d6181c76c42338f162acc59e822d2a5a226c45d9381176e2f0474682298cca2efa113c4ef178108763b2856e811f01540474177801a0baa0a7c76304bd00e60068038826f1a14138403b8076008a039c58300e50126024814e81574a0c055410f8d96175206fc33310bd) (ReplayFast.packedGroup 6 0x242000c001001a0be202dcebd03023dd2026c6b30d7a02bc2b484b306c1004e1ef855c80232fe41078ce501022c6a006c01106ba003400980352626016c026805d08fe105c2648009298a09d2026c0110c960034009804d07ba056c05d82d501ae02aa02ec011002600d402e80a1017101760098011006a0014026966509bd016e1ce8012809b0044009800d009a055c05d950c809b004400995ff014500360088013001a4dbc051400d801a004c00880350f7a0e5c159804d0f3619e432b400d80220d74009800d228a028a026c0130022013400480a2809b01340088013006a11fc1ce86310176197c0c393a7014d01360088631002600d405180bb097a029c0c3804c808b52d45fa4011850e1ec40084013802601140088045050d01660818ace808b005c02c80450f360a0c031870d01a218c416982d70686521c1cf88571472017c104930480b301143cd80130036005c2d6828300c61c3402e86310c560e7c02c84cb00b6017e2d68129016a05e42848d2d01e9016e1cf805b295a215c0b8815c80b30e7c3189353260a3b44103820904160d8c4c0840922ba01641b5837b13660efc219405b988e0e7a026c2fb0e6101160268045050d013602280130021011e5598ad70a662b72022c01701c2527a009c00506ba004c37c870b068245ac0914013800a011c009839f09ee0024a634013808a0134002804709ea021c1cf86070046202c742835d228a003c6ac8013001a009c02581150702053409183c704060cd44ac83df296e0f543468277035228e458385e10d86537c5bd4045809a008c002880b1d0a0454023835d228a105c006800f1ab2527c26784f5097a0114735895904ed0116738873708e20112026c00500bd00b60508082802f4c4c002801b0046005c0168b4929822ebc34384cf00b500b60168023009a01cc0658a4880e701340168017004600145088acf102e11fc474404d802e1232016c017004601cc00480b6802f18bc98987bd000a006c01680f10c92191c123804d002e0e7c00383e715964ae416c404d805a0424078402d818e0134089866d0f360e0401186310f7a00bc013802d1886020c61e855709fe2c84617402d814213240164113809a0426011864b018e02e4065c0a10992009c01640b9810600ba026c005003601cc02680cb118501360398d0b0732021c00b843b0702008c31893130f7a001400d83bd0f3600bc013808318420484004844f099613dc2668857086e2ed47038daf06460b648c48e0d0171005e00b80090099005e317862b01e21924325824726c659d400b82cf065256f2078d4c1073d013616a82d3004601cc05b83811a1618bc3189313000a006c07888c3048e23743cd802f004e042419b8323064201342fc8daf10e605fc60a8085010504260b78a1b03c21a32078c58b01975374b6a40738c5e12dc89b83fd02d2247c16381cd17460c943578072818f008c71640c3a61e19b205fc035012902c6b48832c815f00d40004095804a025416a80af14960b5c10c40af80460ab404a802503b600046b740958a7602542fd80af08c60ab421240af8a76025400085f50bf650b40d883df0e35025629d802f055650b401285ad017e06c4197861b02d602c404880d1291203341f485d305b20d8c09984c106e9012e0618c6300962b640578c5b0462009c0fc8897114246b442180c7178e025461980f1262a31546be8078818f02bc0258ad918b608c40618c6303f222643e8802716be05d404e82811dae30a426684cb07ba50941908a1d1d61030e013804b018602740ba8ed68187030c20681e70521030e5af80af01960e040258ad918b6021c97388990fa2270c61f809d02ea4e148c48e6f02c6058406180c71225032e0258a69013a05d475540af804e032c0258175015d032e2a38545019502be01180ae8197032c5e340af815e2f1c11b929d18c6056c1ee847d143a3aca057c04b1d3601e406580af07be3aca057c1b300962b6413780ae8197318c0258ad9019203c462a853901963ce2078c04b15b2318c1e781b3032a04249ff87d9105e22143db8c4901f6195493292b505764c22065c04b079e2b642778c4d019603c46198d7d00f24182078c0c90f06088c9ea40cb80962b641e7822307a20b446198193012a04248d692651892038c0cb816716bd012e248802301e2012c27a92ab09de021c61f8c49189a0cac27e8c18809703c40ac8c5b004e04d4078871f0226012c1ef81f5025a29a40d580ca81e3012c5e3849118c6066462d954b29da06bc0788c54835f0f3c11593b28333012c5e3849109ea021c61f960908dd05660ac84f5033105660258bc718b6056463183cf093d056662d811300960564013920a82b30f1c66b872103ea29a401388888227012c5e3849104561484089815918b62224905838114d253b41e38cd7079e5b6c36883212b1e4adc63184b1175105662a2853918c631541e7939a8227012c5e38023022613d495585450a7229a46248c6318aa4d840e887b68227148462d81130a7e04d662a804b178e1e3c24892550d7e0f7c3ed8c3304de30640ca8899104e1f44450822b026a0fac0ac814106a20c641908c2903ae0b8cb4641598046124412c81af0ac904d63c7825311bd044e0258bc718b6148492a88a11086318c9b094ed0a9a03c64948ae08097008409a8c33081a)))) (q (q (ReplayFast.packedGroup 6 0x9403a800501fa000c016803721b221a4868802f025a11fc21d8cff010500de01381e721ad00b60128075006d000e0128075006e009400280d5005e01d49a6803b005a009c006847f000616ac0298633084a113ca5c805880a700342268cf7222900ee041949d1c762e22016c44900b50096012806326de000a012c063005a033c01d8023004a003416b81bb04b60d22016c00d0046024c0da8025081e12cc0168053004a028401181bb2bb600bc096861b26623b84041955f034a4a0c53c877129f21392029c025096606d40118093005a4d1c73996a102d210c42078005025a186c08383e90a9658d4327833b09b60c142788052805b06ec017840f000a20c41978afb10a604b421295090fda193c3f987a5005a16cc4c286e52842238c4f68a6302d100b60dd840f026e0934739802c80c700349688eab1d620fac017405f801a02b202dc47f0005016607e8fd3039e43f201bc00d006d015e2f085e5010d004e0e48012801f133c007404988fe41b201bc2b9055e1734217403189a2000a014c295005d000e01b8002802b04f423d4003805200c4001802f00920e0402b8035012a00bc0018031005201241c08057006a33140148049070200bc0018057055e51241338031006a172c00d805b027a47ac058917914c60cec23081510029015e22084b703c5012600690a8806300dc0188017001a18ac3178029056251243f78168806f00348548029006e00ba018c029005e00c400690a9006f10ec16980488063015c006802900b20ac4a24816922f23f0c8778003005e017c16982d7207e3cbc01b80a5111a1fc4402806319aa07ac2798577195a28cc1ee80310585018e006833d0389017e00690a9009200ba02bc00d215200bc024802f00060164014800d056205a487780830bc233542798cad2892052c51983dd011a00c62808d21012100a60188029001a015c2d6805f0c56037c25a405f806200a402cc00300bd015e00690a9006200a4001802f21de028400b82a11f2e2b3a018c029005e00c401a802c806300a4017802d012a010401a8ebd04fa000c00d800d033e02bc8788fc3055e560401885cd0dbe1c1c37a83410b3a19bca1495a28053003401490a9005e0b5c024c3eb219900ce97282d50b5a00fc17f80070f8500a60068f2f1f8600bc8548293005200cc04380490142176c00090f108b61fc43fe83eb07de554404481be809300cc7e1802f21520a4c79780030092016475e4049804600ce0148fc3005e42a414980371e5e438c001803321de07c4050955f04a21fcc3d285c3062a266a019c02f05260b6c0018049049e1fc43fe8d6120160aac1308ebd02063632014cfc3005e42a414980371e5e0b6c87186df005200cc024824f0fe21fe43fe811d0f6a358480582ab1d7a0154081808b00b60e141f590cd0676422c260934521d500ce8719391005e3f0c01b90a905261b7c0148033005e3f0c85482931e5e438c00180231d7a040c568841b09e22b4a019d0a91f8600dc01782931e5e000c0198acf0626040c1728ebc806700bc14982db0092093c3f887fd1ac2402c15580331d7901262d4804880670a4c02a8103230900a687190ef0142548a001c02f1f86015c13e80290066009408890ef006e003485482b100c6000c87180830b7a098471e86df14f1018e019802500ae00341588073138a018a039c00d0066015c012800505d21112031c033004a015c00682b102d239cc0dd8029022200bc218823904124b74002944903ca53cc8bc809914c60c84a2a83df08c2117c39680538f3a0aa2019c00d00ae0ae415181168053015c96e8029022e57749a6811b2356033c1658033215212a415c95ed00a500ce40c80299f8600a4012802f290a576c8e582cb01060284739803280a721e41aa811f00ae3af47e180530ff21ed408d80ed00624b7413e80fd1a96438c02a8001011643c402d884f08f6422a014c0d50051015e7e18005005e008c0ea8ebd2bba033c0698295001a42a402b91c104722dec0c6805b01da11ec0878c0e80af00bc0ea80d51f86008c75e829500ae43b416b812d00fe43342a681ab0865014e14c8049815e43c2019c00d096500ae5fb83151575003e007936f08fe16d48a284bd0285003e015803326de1344004847f001a12f426495ff001e01247dc875900c50126772800d00e601247ef80531fc101ce0068f4b1e92014e1528062809306040248ef91fb63f2427082a5088e023a024c181081611e47ee84f909f65b247e7402b8066134423f800d097a13248a3800f00563f5c7e88fb71dee3d147e9818108e211e47e584f92d9100ce9b7800d05ce12f40194041801a0ae2019d36f001a010401382b90082009c01884d108fe003401a824b0ff21f2c02480331ed2105485f403380663bac7c184710fae3e043978572806710540198f3680933e2479e803321890106264800d2182444488b86750b52132402087d705321cbc3fb88b30d3e1b7c88a84c90b6a013c4a6404180624dbc268800908fe00342ed829d0b4a01cc25e84c9008257fc02480530cea028c14c94171ac9028e7b480a9018a562a039c29d0bb64dbc00680638572009a020d0cb220a01047c440538092018c7b48f7f088e014a031c23d131a018c3f840498092431c029910280c71014093840b0f3e015485c405f80f200ba02ec5010a6a) (q (ReplayFast.packedGroup 6 0x1f0c0aa8872807b0c5404f401f827a21fc00f80e88007000c01e408d8006023202ec00300b9011e00180468087000c02140dd8006066a00dc01b1c19036600191b881ab006c67940d380060622048c003012103460018146819f006c20940cd8036144a065c0030cf903260018138818f000c28040c58006367a061c003146103060018d7e817f000c25040bb8006282a05cc01b0d4d0076001801c816f006c47740b5803623f203cc00300f102c60018d8c815b000c59340ab80063312054c00319a9029e001949a814b000c55640a380062b4a04fc003156502760018aa08133000c574409780062ad204ac00315e1024e0018aea811f000c552408b80062ac2044c003159d020e0018aa28103000c571407f80062b5a03dc00315cd01d60018a9c80e7000c577406780062aaa031c003154d016e0018a9e80b3000c557405380062a62028c00315d9013e0018aa8809b000c0488501195a3484046401b8006006a022c0030ded01060018d5e807f000c04e801b0f32000438286f1007e00142d98341082500fe00080e680775a440b482b0806f001402f4035800a012a012c52d044a0f3c5a34017817e14ea005cd410062002c72e4005800a0026003802e800b003c00b862b0c5e003405b81490012001400d8fc7262e0b9c334866b000204ac2e68025004e440442d86df07da013c284810c802f4dbc004802f000e0b940504009801a005c7398009016e52ac2594017802e008c01d803502d2175c002806726f2006c006862f0c56230c3f78037136d00ee00b8023006a00341584017802e00d402040178c92005c00685ad0cd604ac066861907da06b489b800f016d00de00682b1005b0b4c4f64025806a486a008c0a1000f000c00680250022008c0128011000e00dc685808323460aec162802d0ab245741058211003602dc46783dd075a35ba01bc083004a004400384930046457410b801b016e05f42d89253159e2d5c584922d102d00b63188024800f009400386310059001e01b803b004a00440038a49007e000402683112a9601145de404d8e5e2b3c03d804582b635ba01fc0250022005a01dc025002200fc58b4007804a004400b8083004a00dc3258011003617c42fb826308da053c016800701b2011401d803e808b2b3c1c68aa2807f0c4461e403b804a00441888bbd16ee30ba003c0250106192c131801b0bee17c40a7872708da004404e84f1083e001c40b88a6806f13d40128011013a005c286803e805b00940088c4306222c72015c2c526822c82012c01b01060c4c026822f062a00dc016804500a633ac01d802b105e20e48e4805b0592018c012402b8076013418a831301060164015805b14ca0bdc014402b8036020c189804d062a00ac01d8059006e00b4022805319d6014402dd35729ed014638a82bb05a24c1c1d78bf7063201441a44059809a00dc016831500a633ac38a80450106016c1d982bb24ca334c0718083062600ec0268037005a0c54022805319d61c5402d822f0f060fdc42080590049016e01d804d062a00dc016804503262fdc1ee90a080b3060c1d9816505764d5c658403b809a00dc0168315008a0c4c1cb839d004a32c429281f280570034026831501060c4c1178037005a01140298ceb0e2a016c015803b00e632c402c81930f06290c51f827d004a53dc0b283f71e3a3bd407f8841024a50040a280dd030501ce13086ed26ae0ddc66982bb02be062a02dc04d006e00b418a805319d61c5402283130106006c1ee895d004a0034164805b00c753dc04f9541288e23f202dc22f14320a7c290936f09c90166064804c80a70134010802b0192013401b802d004200ac0c983df062a011402982d90576016466f852b26be4a9a02cc04d062a00840158037005a064c02283df00a6003478f83f107b6338c38f849c80a70c4c041800d00b501161e583c919d600845fb4037809a0c541898083003600dc13780451c3501360418b1900a61e3402c802b009a2c0c1378d7d2ada2c7458a80c12261016e02d85150d7a1acc07b951106c1016e1ef834b06a604c409e8b65025d0136189808300b62c741ef800d084a01341a583530bbe04c409e812e80b7016401583c9004a014c38a85350232236435c839103e5016618980830036011402c8b02808b55b406b804480b300340ad8021163a0f2c38a83dd004a2c643c680530626020c6b783490d2a0c6439c88ad11c20e441c2882f03e62bd41d782bb12d5014e1158024808b0b141e881a700720a3201dc3190792064cb1193e4806f0c5404180371afa337a01bc3d109f200dc015831501064d5466982c5045e0b3401d83c30422453c9de959e80770b143908ceb0f061a6201bc31501064d5466983d716425194166872908d6567c66f402d862a3302014c095056100460068631010600d433c80830022192c01a83d1018500460088083006a006c1ee82b9056201949bc8265012e0d2434388c28023330c01a808324a21decb1e954104fa18bc15c941500ea04fc008802911d2266c04085ec80532f7c1c38044804b2e4c18a8aa28007009403a8117004a01d4968802f004a01d401480030106494c00682a30065000e01492530006009403a8fc70b9610ba014c0031f7a00bc06a802500ea38b4014847f2a4d00a69a68083007603bc15c4003804a00a4012807525a2) (ReplayFast.packedGroup 6 0x13d40518af30049010e01b809e8073001401740378abe002a012c4ef015d008e5ba8d8b167d007e00f80368037198400d802502d20f7405b8023018602ec52484f7062a012404d402589de002a00dc38100363c2c478401b82b60f741c088f109ee006c11b8547043a0df200dc16d02e2006c0e940218dbe00e200cc00b001e022c05280550042013c00c8053079e009495780ab0086023a02ac021009e006402985270a5a019c007808a80430134045801900a6008405593151076231c41c91b310821f8441e8827079e0364052877f00ea18ec02a809d03560f4449496970576016c18c82ef03fe080429a858d03961cf434a81410eb60d4c1c0836880ab0134045801900a6008405593151076231c1e7863901490086010808b009b003c0054021804235f404e4021810600640298535014a0084033877f24460aec277853900c601ac93280b3011d010e32a80fb014a1dfc00c805324ca4ad415d92230139008600c80531afa348404e4019803200840454019809a019c29783dd0086006444b88c7076202740ad86b900aa380c01580aa80ab0e046b7404d801e022c27a8019814a01643bf83dd02b60064021804d11361d7438987151176198c027809d28ba02aa00cc3dd02b602943bf82370a8e221c277847d009e018c04e85290d8a0f2c1d88fbf1ede0064473812700e2239446986e6809b0f74052805900ce032c021852f0cce22842ad83cb10861a5404e942506420c9c02d80b100ee465403a804d20d602aa026c0f700362752015c1a3271a1db447c8327058a41ac71380d713a90066052877f009a014c389896103ee06440ce8b4714320274055801d07020b14015906b26ae0f5c00c932104ca03cc05880b901aa35ba026c3cf032a2582021c0a500ce032c492403d845e0fec41e88d310fa1f440b3929f28f200f49eb81fd00aa01f42ee842b0dfe45d2020c4c3101100e62f3808c801f003c319806d001a031c000400f801e08cc94e8041014e00e4b64832e8023010c02f8001805e003c00682b90bd2013400580330002001c0088057004e10ec1ec859505da214c88a80bd22a2139c275848b0275023602b8034800b0014046405d800a0172023c005008d031e00295808123001404840c5800a031a061c00514d10076002801c815b001405640ab800a02aa054c005015102de0028606814b001405240b5800a2dc2057c0051929028e0028ca480a30014028409f800a327a03fc00517b101ee0028ca680f3001464d4069846e4d9202fc00500da017a001d42d0005013615c85e90069012e6218d8b1779011e0de821a803f1c1c00f403d872205ea01cc00d0849006600c8038806300146894029879a03e200fc0050dea114a005c00500da00c400f80290c0e008c685804b007a0504017800f000e00cc005805704264f3c2ca8852807b00f4006801f06a60d24343806d000a00c401486070e9202dc3a1802f001e0ef4008403d803e00341a985b30062007c0148005005e4fcc0234029801a0abc1588043015e0d4a00fc031000a003400f8029055d007e1ee83d107be0b5c018801f00da001430380231a16021c062800d16a6205a018c01f00da0014006804d0c0e008c89b85e9009600bc018800705ae0f74050800b00ae063c01e84c903824452018c005009a00340368607004617a4025801f226e00bc0038d41014228440058057006211fc26484852a1a2a4a026c01f00da0014006802f001e001c0348215009a0ae432786ad00861082034c5cd0bae01a2026c007001e00140068215016e0ae4034804313da18741698af6803f01b4002800d00f2007c1308269042a0ae49b78043090600bc003806902d213aca2a80b701a60834026401f80da00143038079001a00bc0078007006601a413582ed02d213ac21d85d1003e515416988ab1d0501e6036800d13e901b6030802f00f21bd4383806d000a114a03cc00d0562001c00789c5014101b6002800d0c6618b4017800100da033c158406d805e0004006862d015e03ac05a4061800200ba023c03300020b64300847f0b2a0042019c00500f10056277807a80030014000807880270c540514001801a000400986a90d6e071c1a34001802600043b68015092600cc20380b88067004c2678005002a4d9c0008d0b0eda0c0c108820b09b2106417f8217043e012c01180071bda2d6406184731b92452200ac0010026133c4e2801080270054002801d0046000400980d1122e0a6c025803306960d4c18c8141027a04c40858a071c4e21fc15d82c9058a01b406e8c7128620c742c180cd0f32558406581530e2a10cc01e8eb104da4df4080804680670014000829b0096005400980d1122e077c1e883dd01ba00f4019914f05760c5c27a80608067001402580f7085a1e646908060802b001400e80010026034448b81df0426342c17f830301ca012c15d80db042e03dc06e865b0e2a00541e383dd007a0364136831702ca55842798c26802b0d2c00a83528003001404f8001027a04c401985c71c4d00ce04f800106760cfc00282c7058a00540bb88fb18e10006000802324a600ca030c31500fd000600281a1000235bc06c8023000a0d4c1ef80d12ada05f4025803d00c20aec97282fe80c3001406e831700c2076403f4061800a0374030804a813f027c000834e813f001409e85ad25ca))) (q (ReplayFast.packedGroup 4 0x97441f88bb062a08ac3c69381004e00240ee83c7005623fa00cc035002a021c1d4804d009500560058019045e00740078b63006a362c59e84f5008e006a004c009002a00dc5b74009802a003c00c80ab16ea08bc0048b3f046e151c0ad810508fa2db401c8b870a520f2c97f4009802a0064004800f0366008a00ac00b001e00540048095004a010a00ac025006e010400480151b1600f40048015062a08ac012804907522f6c2a3815b07ba01a4546803880930094644803d0012005412e883b118e2f442a3815b07ba01a4027403d802a0144024805309de00241d48391062a1e340828bd5045a00f2029c0090752320a028c0151b160022024c02517b6041464e4015804a01cc1c880090092259441d88c700a2025c00a96090101014611b8547020a056c04c847d009f14a41d880388093009403983910456012404882370a8e04140ad809908fa14a4389886b00710126012807309de001cb0480ac808732a41d48c8a80830024020809307523212020c0371941009601b802509ea024a012c009062a00ba004c00900f6003c0214009801201fc1ee80b5001201fc02184f501460e442a3823700a208bc04d810502b601e4277847d03de1c4c29480af007206440b983cb0936010423f86952de500260048037013e0f3c05a8051010a) (q (ReplayFast.packedGroup 3 0x2c0078017036a002406480a7096601140328013000e0f74005800f036a002400b84b3008a0194002801386e655b4018827a800b005c02280a7019206d40048005000f2154aa0951a800b002c06c8017008a12cc0da8013014e002400380a1005a557c00780a1007653cc1b28015018a024400280a900ba1df4014401581422ae41dd93470275001e003806e8027032401f835307a20d3c48b8799030a0c72004c061009a021c0048019016e02240108015002600ba00ac3dd005602fc86c4013810e01340048015011200841c8800b045600d40608c6709de004a00cc033005d002600c8087006a00541d4804d1886) (ReplayFast.packedGroup 0 0x16003c001801f0002000e008800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40352 : (runProg 6 (evenMask 217) (s40352,get4 s40352 0) p40352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h76 h82 h86 h88 h90 h100 h102 h104 h106 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s40352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7340,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z4448,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2695,(R (R Z6544 u40 40) u104 104),Z2695,Z2695⟩⟩,⟨⟨Z156,Z3722,(R (R (R Z7551 u40 40) u88 88) u104 104),Z156⟩,⟨Z972,Z4710,Z972,Z972⟩,⟨Z1996,(R Z5467 u100 100),Z1996,Z1996⟩,⟨(R u49 Z2932 49),Z6775,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z359,Z3927,(R (R Z7781 u40 40) u104 104),Z359⟩,⟨(R Z1179 u88 88),Z4837,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2317,Z5879,Z2317,Z2317⟩,⟨(R u108 Z3111 108),Z6922,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,⟨Z1394,(R Z4989 u76 76),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6198 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3560,(R (R Z7380 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4496,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1773,(R Z5237 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2739 113),Z6626,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3764,(R (R Z7636 u40 40) u104 104),Z194⟩,⟨Z988,(R Z4739 u76 76),Z988,Z988⟩,⟨Z2099,Z5504,Z2099,Z2099⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6811 u40 40) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z4002,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),Z4879,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4184,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R Z5044 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R (R Z7203 u82 82) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R (R Z7454 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4578 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5275 u100 100),Z1817,Z1817⟩,⟨(R u63 Z2824 63),Z6706,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z3832,(R (R Z7669 u40 40) u104 104),Z247⟩,⟨(R Z1046 u22 22),Z4764,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5669 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6848,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,⟨(R u90 Z1326 90),(R Z4908 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u106 Z2381 106),Z6062,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3203 u54 54),Z7033,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z689,Z4242,Z689,Z689⟩,⟨Z1496,Z5067,Z1496,Z1496⟩,⟨(R u49 Z2606 49),(R Z6398 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3397,(R Z7245 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R Z7518 u88 88),(R u65 Z115 65)⟩,⟨Z948,Z4648,Z948,Z948⟩,⟨Z1913,Z5310,Z1913,Z1913⟩,⟨(R (R Z2882 u40 40) u54 54),Z6747,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7733,(R u15 Z308 15)⟩,⟨Z1133,Z4801,Z1133,Z1133⟩,⟨Z2204,(R Z5781 u100 100),Z2204,Z2204⟩,⟨Z3073,Z6880,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z513 15),(R Z4098 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1356,(R Z4935 u76 76),Z1356,Z1356⟩,⟨(R (R Z2475 u40 40) u44 44),Z6126,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7092 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z713,Z4350,Z713,Z713⟩,⟨(R u90 Z1545 90),Z5122,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2664,(R (R Z6467 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3456,(R Z7291 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7354,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4456,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u100 100),Z6566,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z161,Z3737,(R (R Z7581 u40 40) u104 104),Z161⟩,⟨Z976,Z4718,Z976,Z976⟩,⟨Z2003,(R Z5471 u100 100),Z2003,Z2003⟩,⟨(R u113 Z2952 113),Z6789,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z377 u40 40),Z3962,(R (R Z7799 u40 40) u104 104),(R Z377 u40 40)⟩,⟨Z1188,Z4845,Z1188,Z1188⟩,⟨Z2327,Z5943,Z2327,Z2327⟩,⟨Z3115,(R Z6932 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z588 u44 44),(R Z4152 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1402,(R Z4998 u76 76),Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7157 u40 40) u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z7392,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4504,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1787,Z5244,Z1787,Z1787⟩,⟨(R u118 Z2781 118),(R (R Z6638 u40 40) u104 104),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R (R Z7645 u40 40) u104 104),(R u1 Z207 1)⟩,⟨Z1005,(R Z4746 u76 76),Z1005,Z1005⟩,⟨(R Z2108 u42 42),Z5508,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z2995 90),Z6820,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z424 1),Z4020,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1268 90),Z4894,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u38 Z2356 38),Z6006,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3165 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4196,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,(R Z5050 u76 76),Z1464,Z1464⟩,⟨(R u49 Z2550 49),(R Z6350 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R (R Z7473 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4584 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,Z5289,Z1834,Z1834⟩,⟨(R u127 Z2840 127),Z6716,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3848,Z7682,(R u38 Z262 38)⟩,⟨(R u86 Z1053 86),Z4769,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5703,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3037 63),Z6855,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4052 u76 76),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4917 u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2390,(R (R Z6075 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u118 Z3214 118),(R Z7049 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z693,Z4248,Z693,Z693⟩,⟨(R u32 Z1503 32),Z5071,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2622 113),Z6414,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z7259 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R (R (R Z7524 u40 40) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z952,Z4680,Z952,Z952⟩,⟨(R Z1922 u102 102),(R Z5433 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 Z2886 118),(R Z6752 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3877,Z7744,(R u15 Z320 15)⟩,⟨Z1142,Z4808,Z1142,Z1142⟩,⟨(R u108 Z2223 108),(R Z5786 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),Z6891,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4108 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1364 u31 31),(R (R Z4956 u76 76) u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 Z2492 108),(R (R Z6142 u40 40) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3252 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,Z4358,Z717,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5126,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2668,Z6490,Z2668,Z2668⟩,⟨Z3463,(R Z7309 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R (R Z7363 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4464,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1724 38),Z5210,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2718 49),Z6586,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z173,Z3747,Z7606,Z173⟩,⟨Z980,Z4726,Z980,Z980⟩,⟨(R Z2024 u104 104),Z5486,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6795 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,Z3978,(R (R Z7819 u40 40) u104 104),Z390⟩,⟨(R u32 Z1199 32),(R Z4860 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2338,(R Z5962 u82 82),Z2338,Z2338⟩,⟨Z3124,(R Z6948 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R u32 Z1413 32),(R (R Z5017 u76 76) u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2534 113),(R Z6230 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z7176 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R (R Z7404 u40 40) u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4512,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z5254,Z1808,Z1808⟩,⟨(R u118 (R u86 Z2794 86) 118),(R (R Z6650 u40 40) u104 104),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3806,Z7651,(R u65 Z226 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4750 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u106 Z2115 106),(R Z5614 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3003 106),(R (R Z6832 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z4898,Z1280,Z1280⟩,⟨(R u38 Z2363 38),Z6027,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3183,(R (R Z7002 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z669,Z4208,Z669,Z669⟩,⟨(R Z1470 u31 31),(R Z5054 u76 76),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2570 113),(R Z6362 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R (R (R Z7494 u40 40) u88 88) u104 104),(R u1 Z89 1)⟩,⟨(R Z888 u26 26),Z4628,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1874 38),Z5302,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2849 127),Z6728,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3859,(R (R Z7698 u40 40) u104 104),(R u86 Z281 86)⟩,⟨(R u86 Z1110 86),Z4776,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5707,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3051 127),Z6860,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4070 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4922 u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6090,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3221 118),Z7074,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z697,Z4320,Z697,Z697⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5092 u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2633 113),Z6426,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,(R (R (R Z7532 u40 40) u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z963,Z4692,Z963,Z963⟩,⟨(R u38 Z1933 38),Z5441,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2914 49),(R Z6760 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R (R Z7753 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R Z1154 u31 31),Z4812,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5858,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6901 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4116 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1375,(R Z4963 u76 76),Z1375,Z1375⟩,⟨(R u49 Z2509 49),Z6158,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7122,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,Z4366,Z721,Z721⟩,⟨(R u32 Z1624 32),Z5136,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2678,Z6510,Z2678,Z2678⟩,⟨Z3488,(R (R (R Z7313 u40 40) u88 88) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,Z7374,(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4482,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5219,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6603 u40 40) u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z190 u100 100),Z3760,(R (R Z7617 u40 40) u104 104),(R Z190 u100 100)⟩,⟨Z984,(R Z4733 u76 76),Z984,Z984⟩,⟨Z2029,Z5499,Z2029,Z2029⟩,⟨Z2976,(R Z6800 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3990,(R (R Z7831 u40 40) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,(R Z4865 u100 100),Z1235,Z1235⟩,⟨Z2343,Z5979,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6955 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4176,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1424 90),(R Z5032 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2538 113),(R Z6294 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7423,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R Z4572 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1812 u100 100),(R Z5269 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),Z6662,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,Z7656,(R u65 Z237 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4756,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2135,Z5648,Z2135,Z2135⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6839,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1318 90),Z4902,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u106 Z2375 106),(R Z6046 u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3199 u54 54),(R (R Z7018 u40 40) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z681,Z4234,Z681,Z681⟩,⟨Z1491,Z5060,Z1491,Z1491⟩,⟨Z2594,(R (R (R Z6375 u40 40) u88 88) u104 104),Z2594,Z2594⟩,⟨Z3375,(R Z7234 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R Z7503 u88 88),(R u1 Z101 1)⟩,⟨Z938,Z4638,Z938,Z938⟩,⟨Z1891,Z5306,Z1891,Z1891⟩,⟨Z2859,Z6739,Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),Z3863,(R (R Z7715 u40 40) u104 104),(R Z295 u102 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4781,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u106 Z2182 106),(R Z5776 u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3062 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4082 u76 76) u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1344,(R Z4929 u76 76),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6110,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7086 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z707,(R Z4332 u100 100),Z707,Z707⟩,⟨(R u86 Z1535 86),Z5099,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2645,Z6454,Z2645,Z2645⟩,⟨Z3451,(R Z7279 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z149,Z3716,(R Z7542 u88 88),Z149⟩,⟨Z967,Z4700,Z967,Z967⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z5450,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u49 Z2926 49),Z6767,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7773,(R u79 Z344 79)⟩,⟨Z1171,Z4832,Z1171,Z1171⟩,⟨Z2295,Z5869,Z2295,Z2295⟩,⟨(R u108 Z3107 108),(R Z6911 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,⟨Z1389,(R Z4983 u76 76),Z1389,Z1389⟩,⟨(R u49 Z2515 49),(R Z6183 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z7133,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4430 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5155 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2686,Z6534,Z2686,Z2686⟩,⟨Z3495,Z7332,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R (R Z7346 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z4450,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5187,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u100 100),Z6546,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z158,Z3724,(R Z7561 u88 88),Z158⟩,⟨Z973,Z4712,Z973,Z973⟩,⟨(R Z1999 u40 40),(R Z5468 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2940 113),Z6776,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z365,(R Z3934 u100 100),Z7783,Z365⟩,⟨(R Z1180 u88 88),(R Z4839 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2318,Z5883,Z2318,Z2318⟩,⟨Z3112,(R (R Z6925 u40 40) u104 104),Z3112,Z3112⟩⟩,⟨⟨Z582,Z4142,Z582,Z582⟩,⟨(R u32 Z1399 32),(R Z4990 u76 76),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2527 113),(R Z6202 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7152 u40 40) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,(R (R Z7382 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4498,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1774,Z5239,Z1774,Z1774⟩,⟨(R u113 Z2743 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3765,Z7640,(R u1 Z199 1)⟩,⟨Z989,(R (R Z4741 u76 76) u100 100),Z989,Z989⟩,⟨(R Z2104 u42 42),Z5505,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6814,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z4004,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1264 90),Z4881,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2350 38),Z5998,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3162 127),Z6976,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4186,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,(R Z5045 u76 76),Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R (R Z7204 u82 82) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z7461 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4579 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,(R Z5276 u100 100),Z1821,Z1821⟩,⟨(R u63 Z2826 63),Z6713,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3842,(R (R Z7670 u40 40) u104 104),(R u38 Z251 38)⟩,⟨(R Z1048 u22 22),Z4765,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2167 106),(R Z5671 u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3018,(R (R Z6849 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,⟨(R u90 Z1327 90),(R Z4909 u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2384,Z6066,Z2384,Z2384⟩,⟨(R u118 Z3208 118),Z7035,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z690,Z4243,Z690,Z690⟩,⟨Z1497,Z5068,Z1497,Z1497⟩,⟨(R u49 Z2608 49),Z6402,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3399,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z7519 u88 88),(R u65 Z116 65)⟩,⟨Z949,Z4674,Z949,Z949⟩,⟨(R Z1918 u102 102),Z5311,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6748 u82 82),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R (R Z7734 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1135,(R Z4803 u100 100),Z1135,Z1135⟩,⟨(R Z2212 u44 44),(R Z5783 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,Z6882,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z517 15),(R Z4100 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1357,(R Z4936 u76 76),Z1357,Z1357⟩,⟨(R Z2477 u44 44),Z6130,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,Z4352,Z714,Z714⟩,⟨(R u86 Z1546 86),Z5123,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3458,(R Z7293 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R (R Z7355 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4458,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6570,Z2700,Z2700⟩⟩,⟨⟨Z162,Z3738,(R (R Z7590 u40 40) u104 104),Z162⟩,⟨Z977,Z4720,Z977,Z977⟩,⟨Z2015,(R Z5472 u100 100),Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6790,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z378 u40 40),Z3966,(R (R Z7800 u40 40) u104 104),(R Z378 u40 40)⟩,⟨(R u32 Z1190 32),Z4846,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2329,Z5954,Z2329,Z2329⟩,⟨(R u108 Z3116 108),Z6937,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4158,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1404,(R Z4999 u76 76),Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R Z6210 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z7159,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z7396,Z35⟩,⟨(R u32 (R u15 Z764 15) 32),Z4506,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1788,Z5245,Z1788,Z1788⟩,⟨(R u118 (R u86 Z2783 86) 118),(R (R Z6639 u40 40) u104 104),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,Z7646,(R u1 Z213 1)⟩,⟨Z1006,(R Z4747 u76 76),Z1006,Z1006⟩,⟨(R u106 Z2110 106),Z5595,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2997 106),(R (R Z6822 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1271 90),Z4895,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u38 Z2357 38),Z6014,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3166 127),Z6989,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4202,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1465,(R Z5051 u76 76),Z1465,Z1465⟩,⟨(R u49 Z2551 49),(R Z6354 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z7211 u82 82) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7487,(R u65 Z70 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4586 u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5299,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z6721,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z265 38),Z3849,Z7684,(R u38 Z265 38)⟩,⟨(R u86 Z1057 86),Z4771,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5704,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3045 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4056 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z4918 u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u106 Z2393 106),(R (R Z6076 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u118 Z3217 118),(R Z7050 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z694,Z4250,Z694,Z694⟩,⟨(R u32 Z1504 32),Z5072,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2623 113),Z6418,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z7527 u88 88),(R u65 Z127 65)⟩,⟨Z960,Z4684,Z960,Z960⟩,⟨Z1923,Z5435,Z1923,Z1923⟩,⟨(R u118 Z2896 118),(R Z6753 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R (R Z7748 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1148,Z4809,Z1148,Z1148⟩,⟨(R u108 Z2224 108),(R Z5787 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),(R (R Z6894 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4110 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1366 u31 31),(R Z4958 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u108 Z2493 108),(R (R Z6143 u40 40) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3253 127),Z7119,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,Z4360,Z718,Z718⟩,⟨(R u32 Z1617 32),(R Z5128 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2669,Z6494,Z2669,Z2669⟩,⟨Z3464,(R Z7310 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z7367,(R u65 Z22 65)⟩,⟨(R u79 Z749 79),Z4466,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1725 38),(R Z5212 u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2719 49),Z6590,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z179,Z3756,(R (R Z7612 u40 40) u104 104),Z179⟩,⟨Z981,Z4728,Z981,Z981⟩,⟨(R Z2025 u104 104),Z5487,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R Z6796 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z400 u88 88),Z3980,(R (R Z7820 u40 40) u104 104),(R Z400 u88 88)⟩,⟨(R u32 Z1200 32),(R Z4862 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2339,Z5970,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z6949 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1414,(R (R Z5018 u76 76) u100 100),Z1414,Z1414⟩,⟨(R u113 Z2535 113),Z6252,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R Z7177 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R Z7407 u88 88),(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4560 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1809,Z5255,Z1809,Z1809⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z6651 u40 40) u104 104),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7652,(R u65 Z227 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4751,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2119 106),(R Z5615 u100 100),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u90 Z3004 90),Z6835,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1287,Z4899,Z1287,Z1287⟩,⟨Z2364,Z6030,Z2364,Z2364⟩,⟨Z3184,(R (R Z7009 u40 40) u104 104),Z3184,Z3184⟩⟩,⟨⟨Z671,(R Z4216 u100 100),Z671,Z671⟩,⟨(R Z1471 u31 31),(R Z5055 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6366 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3355,(R Z7227 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7498 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4632,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1875 38),Z5303,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2850 127),Z6730,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3860,Z7701,(R u86 Z285 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4778,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5765 u100 100),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3056 127),Z6862,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4072 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z4924 u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6098,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3223 118),Z7078,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z702,Z4322,Z702,Z702⟩,⟨(R u90 Z1532 90),Z5094,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),Z6434,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z139,Z3703,(R Z7535 u88 88),Z139⟩,⟨Z964,Z4694,Z964,Z964⟩,⟨(R u38 Z1942 38),Z5442,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2917 49),(R Z6761 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7767,(R u79 Z340 79)⟩,⟨(R Z1155 u31 31),Z4826,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2274 108),Z5863,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,(R (R Z6903 u82 82) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),(R Z4118 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1381,(R Z4964 u76 76),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6166,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z7124,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,Z4368,Z722,Z722⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5152 u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2680,Z6518,Z2680,Z2680⟩,⟨Z3489,(R Z7317 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,Z7376,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),Z4484,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,Z5220,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6604 u40 40) u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3761,Z7619,(R (R Z191 u76 76) u100 100)⟩,⟨Z985,(R Z4734 u76 76),Z985,Z985⟩,⟨Z2083,Z5500,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6802 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3992,Z7837,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),(R Z4866 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2344,Z5982,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6958 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4178,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1429,(R Z5033 u76 76),Z1429,Z1429⟩,⟨(R u113 Z2539 113),Z6306,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),(R Z7184 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R (R Z7427 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4574 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1813 u100 100),(R Z5272 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,Z7659,(R u65 Z238 65)⟩,⟨Z1023,(R Z4758 u100 100),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5650,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z3008 106),Z6840,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),Z4903,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2377,Z6050,Z2377,Z2377⟩,⟨Z3200,(R (R Z7019 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z682,Z4236,Z682,Z682⟩,⟨Z1492,Z5061,Z1492,Z1492⟩,⟨(R u49 Z2595 49),(R Z6378 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,(R Z7235 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,(R (R (R Z7505 u40 40) u88 88) u104 104),(R u1 Z102 1)⟩,⟨Z939,Z4640,Z939,Z939⟩,⟨Z1897,Z5307,Z1897,Z1897⟩,⟨Z2866,Z6740,Z2866,Z2866⟩⟩,⟨⟨Z300,Z3864,Z7727,Z300⟩,⟨Z1129,Z4782,Z1129,Z1129⟩,⟨(R u106 Z2187 106),(R Z5777 u100 100),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3063 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z4084 u76 76) u100 100),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1345,(R Z4932 u76 76),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6114 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7087 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,Z4338,Z708,Z708⟩,⟨Z1536,Z5100,Z1536,Z1536⟩,⟨Z2647,Z6458,Z2647,Z2647⟩,⟨Z3452,(R Z7280 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z150,Z3718,(R (R (R Z7546 u40 40) u88 88) u104 104),Z150⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨Z1977,Z5451,Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6768,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3895,(R (R Z7776 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1174,Z4834,Z1174,Z1174⟩,⟨Z2300,Z5870,Z2300,Z2300⟩,⟨Z3108,(R Z6913 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z568,Z4130,Z568,Z568⟩,⟨Z1390,(R Z4986 u76 76),Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z6186 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R (R Z7138 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),(R Z4432 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5156 u100 100),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2688,Z6538,Z2688,Z2688⟩,⟨Z3496,Z7333,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7349,(R u1 Z6 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4452,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5188,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2697 u100 100),Z6554,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z159,Z3733,(R Z7565 u88 88),Z159⟩,⟨Z974,Z4714,Z974,Z974⟩,⟨(R Z2001 u40 40),(R Z5469 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),Z6778,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3942,Z7793,(R Z375 u40 40)⟩,⟨Z1181,Z4841,Z1181,Z1181⟩,⟨Z2319,(R Z5899 u88 88),Z2319,Z2319⟩,⟨(R u108 Z3113 108),Z6929,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z586,Z4144,Z586,Z586⟩,⟨(R u32 Z1400 32),(R (R Z4992 u76 76) u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2528 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7385,(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4500,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1785,Z5241,Z1785,Z1785⟩,⟨(R u113 Z2744 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,Z7643,(R u1 Z200 1)⟩,⟨Z990,(R Z4743 u76 76),Z990,Z990⟩,⟨(R Z2105 u42 42),Z5506,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2992,Z6818,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),(R Z4012 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),Z4882,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2351,(R (R Z6002 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6978,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4188,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1455,(R Z5047 u76 76),Z1455,Z1455⟩,⟨(R u49 Z2545 49),Z6334,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R (R Z7205 u82 82) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R (R Z7470 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4580 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z5286,Z1822,Z1822⟩,⟨(R u127 Z2834 127),(R Z6714 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3843,(R (R Z7672 u40 40) u104 104),(R u38 Z256 38)⟩,⟨(R u86 Z1051 86),Z4766,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2168 106),Z5700,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3024 63),Z6850,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,⟨(R u90 Z1330 90),(R (R Z4911 u76 76) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u106 Z2386 106),Z6070,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u118 Z3211 118),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z691,Z4244,Z691,Z691⟩,⟨Z1499,Z5069,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6406,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7254 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z7522 u88 88),(R u65 Z117 65)⟩,⟨Z950,Z4676,Z950,Z950⟩,⟨(R Z1919 u102 102),Z5312,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2884 u40 40),(R Z6749 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3875,Z7735,(R u15 Z314 15)⟩,⟨Z1136,Z4805,Z1136,Z1136⟩,⟨(R Z2214 u44 44),(R Z5784 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,(R Z6884 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R Z4104 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1361,(R Z4953 u76 76),Z1361,Z1361⟩,⟨(R Z2478 u40 40),Z6134,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),Z7103,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4354,Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5124,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2666,Z6478,Z2666,Z2666⟩,⟨Z3460,(R Z7307 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7359,(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4460,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z164,Z3739,Z7591,Z164⟩,⟨Z978,Z4722,Z978,Z978⟩,⟨Z2016,Z5482,Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6792,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z379 u40 40),(R Z3974 u76 76),(R (R Z7802 u40 40) u104 104),(R Z379 u40 40)⟩,⟨(R u32 Z1191 32),Z4847,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2330,Z5958,Z2330,Z2330⟩,⟨(R u108 Z3117 108),Z6943,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4160,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1411 32),(R Z5000 u76 76),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2532 113),(R Z6218 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7167,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R Z7400 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4508,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1789,Z5246,Z1789,Z1789⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R Z6640 u40 40) u104 104),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,Z7648,(R u65 Z221 65)⟩,⟨Z1016,(R Z4748 u76 76),Z1016,Z1016⟩,⟨(R u106 Z2112 106),(R Z5611 u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u90 Z2998 90),Z6825,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z4896,Z1274,Z1274⟩,⟨Z2358,Z6018,Z2358,Z2358⟩,⟨Z3175,Z6991,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4204,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1468 u31 31),(R Z5052 u76 76),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6358 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3335,(R (R Z7212 u82 82) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3639,(R Z7490 u88 88),(R Z87 u82 82)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4588 u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1871,Z5300,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R Z6724 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3854,(R (R Z7690 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1063,Z4772,Z1063,Z1063⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5705,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3049 127),Z6857,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4062 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1337 90),(R Z4919 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2398 u102 102),Z6078,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3218 118),(R Z7054 u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z695,Z4252,Z695,Z695⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,(R Z7268 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z7528 u88 88),(R u65 Z128 65)⟩,⟨Z961,Z4688,Z961,Z961⟩,⟨(R u38 Z1929 38),Z5439,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6756 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R (R Z7750 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R Z1150 u31 31),Z4810,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2241,(R Z5788 u100 100),Z2241,Z2241⟩,⟨(R Z3097 u44 44),Z6897,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,(R Z4961 u76 76),Z1369,Z1369⟩,⟨(R u108 Z2499 108),(R (R Z6144 u40 40) u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3254 127),Z7120,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4362,Z719,Z719⟩,⟨(R u32 Z1621 32),Z5134,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2670,Z6498,Z2670,Z2670⟩,⟨Z3465,(R Z7311 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R (R Z7370 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4468,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u42 42),Z5216,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2724 u54 54),Z6598,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R Z188 u76 76),Z3758,(R (R Z7614 u40 40) u104 104),(R Z188 u76 76)⟩,⟨Z982,Z4730,Z982,Z982⟩,⟨(R Z2027 u104 104),Z5496,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R Z6797 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z401 u104 104),Z3982,(R (R Z7827 u40 40) u104 104),(R Z401 u104 104)⟩,⟨(R u32 Z1202 32),(R Z4863 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2341,(R Z5974 u88 88),Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R Z6951 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1418 u26 26),(R (R Z5019 u76 76) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2536 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R Z7178 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R Z7410 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z4566 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1810,Z5256,Z1810,Z1810⟩,⟨(R u118 (R Z2800 u102 102) 118),(R (R Z6652 u40 40) u104 104),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R (R Z7653 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R Z1020 u82 82),Z4753,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2121,Z5628,Z2121,Z2121⟩,⟨(R u106 Z3005 106),Z6836,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1315 90),Z4900,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u38 Z2368 38),(R Z6034 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3196,Z7012,Z3196,Z3196⟩⟩,⟨⟨Z676,Z4224,Z676,Z676⟩,⟨Z1480,(R Z5056 u76 76),Z1480,Z1480⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6370 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3357,(R Z7228 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R Z7501 u88 88),(R u1 Z92 1)⟩,⟨Z917,Z4634,Z917,Z917⟩,⟨(R u38 Z1879 38),Z5304,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2852 127),(R Z6731 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3861,(R (R Z7705 u40 40) u104 104),(R u86 Z287 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4779,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u106 Z2179 106),(R Z5766 u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3057 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4074 u76 76),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1341,(R Z4925 u76 76),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R Z7083 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z704,Z4324,Z704,Z704⟩,⟨(R u90 Z1533 90),Z5096,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2635 113),Z6438,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R Z7536 u88 88),Z141⟩,⟨Z965,Z4696,Z965,Z965⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R Z5444 u100 100),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u49 Z2920 49),(R Z6763 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3883,(R (R Z7769 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1167,(R Z4828 u100 100),Z1167,Z1167⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5865,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3105 108),(R Z6905 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4120 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1382,(R Z4965 u76 76),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z723,Z4422,Z723,Z723⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5153 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2682,Z6522,Z2682,Z2682⟩,⟨Z3491,(R Z7319 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R (R Z7377 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),Z4490,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1771,Z5221,Z1771,Z1771⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6614,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3762,Z7633,(R (R Z192 u76 76) u100 100)⟩,⟨Z986,(R Z4736 u76 76),Z986,Z986⟩,⟨Z2095,Z5501,Z2095,Z2095⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6803 u88 88),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3998,Z7841,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R Z4867 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,Z5986,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6959,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4180,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1435 90),(R Z5034 u76 76),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2540 113),Z6310,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u96 96),(R Z7185 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R (R Z7437 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4576 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5273 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2820 63),Z6690,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R (R Z7660 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R Z1044 u22 22),Z4760,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5651,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u90 Z3009 90),(R (R Z6841 u40 40) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4044,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),(R Z4904 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2378,Z6054,Z2378,Z2378⟩,⟨(R Z3201 u54 54),(R (R Z7021 u40 40) u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z683,Z4238,Z683,Z683⟩,⟨Z1494,(R Z5063 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2597 49),(R Z6386 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,(R Z7509 u88 88),(R u1 Z103 1)⟩,⟨Z940,Z4644,Z940,Z940⟩,⟨Z1911,Z5308,Z1911,Z1911⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6741 u40 40) u104 104),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,Z7729,(R u15 Z302 15)⟩,⟨Z1130,Z4783,Z1130,Z1130⟩,⟨Z2189,(R Z5779 u100 100),Z2189,Z2189⟩,⟨Z3068,Z6870,Z3068,Z3068⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4090 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1350,(R Z4933 u76 76),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6118,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,Z4340,Z710,Z710⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5101,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2652,Z6462,Z2652,Z2652⟩,⟨Z3454,(R Z7287 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z152,Z3719,(R (R (R Z7548 u40 40) u88 88) u104 104),Z152⟩,⟨Z970,Z4706,Z970,Z970⟩,⟨Z1989,Z5452,Z1989,Z1989⟩,⟨(R u49 Z2929 49),Z6769,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z353,Z3902,(R (R Z7778 u40 40) u104 104),Z353⟩,⟨(R Z1176 u88 88),Z4835,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2312,Z5871,Z2312,Z2312⟩,⟨(R u108 Z3109 108),(R Z6914 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,⟨Z1392,(R Z4987 u76 76),Z1392,Z1392⟩,⟨(R u49 Z2524 49),(R Z6190 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7139,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4440,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,Z5183,Z1659,Z1659⟩,⟨Z2691,(R (R Z6542 u40 40) u104 104),Z2691,Z2691⟩,⟨Z3498,Z7334,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,Z7350,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4454,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5189,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2698 u100 100),Z6558,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z160,Z3735,(R (R Z7571 u40 40) u104 104),Z160⟩,⟨Z975,Z4716,Z975,Z975⟩,⟨(R Z2002 u40 40),(R Z5470 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z376 u40 40),Z3958,(R (R Z7797 u40 40) u104 104),(R Z376 u40 40)⟩,⟨(R u32 Z1187 32),Z4843,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2326,Z5907,Z2326,Z2326⟩,⟨(R u108 Z3114 108),Z6931,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4150 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1401 32),(R Z4997 u76 76),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2529 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7387,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4502,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,Z5243,Z1786,Z1786⟩,⟨(R u113 Z2745 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,Z7644,(R u1 Z201 1)⟩,⟨Z1004,(R Z4745 u76 76),Z1004,Z1004⟩,⟨(R Z2107 u42 42),Z5507,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2994 106),Z6819,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),Z4891,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2352,(R (R Z6003 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6981,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4194,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1456,(R Z5049 u76 76),Z1456,Z1456⟩,⟨(R u49 Z2549 49),Z6338,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R (R Z7207 u82 82) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R (R Z7471 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4582 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,Z5288,Z1828,Z1828⟩,⟨(R u127 Z2837 127),Z6715,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z260 38),Z3847,Z7674,(R u38 Z260 38)⟩,⟨(R u86 Z1052 86),Z4767,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2172 106),Z5702,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),Z6852,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4050 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1333 90),(R Z4916 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u106 Z2387 106),(R (R Z6074 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u118 Z3212 118),(R Z7047 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z692,Z4246,Z692,Z692⟩,⟨Z1500,Z5070,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6410,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R Z7523 u88 88),(R u65 Z118 65)⟩,⟨Z951,Z4678,Z951,Z951⟩,⟨(R Z1920 u102 102),Z5431,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u40 40) u54 54),(R (R Z6750 u82 82) u88 88),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z317 15),Z3876,(R (R Z7741 u40 40) u104 104),(R u15 Z317 15)⟩,⟨Z1141,Z4807,Z1141,Z1141⟩,⟨(R u108 Z2217 108),(R Z5785 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),(R Z6887 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4106 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1362 u31 31),(R Z4954 u76 76),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6138,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),Z7108,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4356,Z716,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5125,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2667,Z6482,Z2667,Z2667⟩,⟨Z3462,(R Z7308 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7361,(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4462,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5209,Z1712,Z1712⟩,⟨(R u49 Z2713 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z165,Z3741,(R (R Z7598 u40 40) u104 104),Z165⟩,⟨Z979,Z4724,Z979,Z979⟩,⟨Z2022,Z5484,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z6794 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z380,(R Z3976 u76 76),Z7816,Z380⟩,⟨Z1192,Z4848,Z1192,Z1192⟩,⟨Z2331,Z5959,Z2331,Z2331⟩,⟨Z3119,Z6945,Z3119,Z3119⟩⟩,⟨⟨(R Z591 u44 44),Z4166,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1412 32),(R Z5001 u76 76),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2533 113),(R Z6222 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7174 u82 82) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z7403 u88 88),(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4510,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1791,(R Z5248 u100 100),Z1791,Z1791⟩,⟨(R u118 (R u86 Z2792 86) 118),(R (R Z6643 u40 40) u104 104),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,Z7649,(R u65 Z225 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4749 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u106 Z2113 106),(R Z5613 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6826,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,Z4897,Z1277,Z1277⟩,⟨(R u38 Z2362 38),Z6026,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,(R (R Z6994 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4206,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1469 u31 31),(R Z5053 u76 76),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2569 113),(R Z6359 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R (R Z7214 u82 82) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7491 u88 88),Z88⟩,⟨(R Z887 u22 22),Z4626,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1873 38),Z5301,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2847 127),Z6727,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3858,Z7693,(R u86 Z276 86)⟩,⟨Z1075,(R Z4774 u100 100),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5706,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3050 127),Z6859,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4064 u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4920 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6086,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3220 118),Z7060,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z696,Z4318,Z696,Z696⟩,⟨(R u32 Z1516 32),Z5090,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2632 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R Z7269 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R Z7530 u88 88),(R u65 Z129 65)⟩,⟨Z962,Z4690,Z962,Z962⟩,⟨(R u38 Z1931 38),Z5440,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2912,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R (R Z7751 u40 40) u104 104),(R u79 Z334 79)⟩,⟨(R Z1153 u31 31),Z4811,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5833,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3099,Z6898,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),(R Z4114 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1370,(R Z4962 u76 76),Z1370,Z1370⟩,⟨(R Z2504 u104 104),Z6146,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3256 127),(R (R Z7121 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4364,Z720,Z720⟩,⟨(R u32 Z1623 32),Z5135,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2671,(R (R Z6507 u40 40) u104 104),Z2671,Z2671⟩,⟨Z3467,(R Z7312 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,Z7371,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z4476 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5218,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6602 u40 40) u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3759,(R (R Z7615 u40 40) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z983,Z4732,Z983,Z983⟩,⟨(R Z2028 u104 104),Z5497,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,(R (R (R Z6799 u40 40) u88 88) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3984,(R (R Z7829 u40 40) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1205 u22 22),(R Z4864 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2342,Z5978,Z2342,Z2342⟩,⟨(R u63 Z3138 63),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4174,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u90 Z1422 90),(R (R Z5020 u76 76) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2537 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R Z7180 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7412,(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R Z4568 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1811,Z5257,Z1811,Z1811⟩,⟨Z2806,Z6658,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7654,(R u65 Z233 65)⟩,⟨(R Z1021 u88 88),Z4755,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,Z5647,Z2125,Z2125⟩,⟨(R u90 Z3006 90),Z6838,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4038,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1317 90),Z4901,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2371 u42 42),Z6042,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3198 u54 54),(R (R Z7016 u40 40) u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z677,Z4232,Z677,Z677⟩,⟨Z1490,Z5058,Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R (R (R Z6374 u40 40) u88 88) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7502 u88 88),(R u1 Z100 1)⟩,⟨Z922,Z4636,Z922,Z922⟩,⟨(R u38 Z1880 38),Z5305,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2855,(R Z6734 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z290 86),Z3862,(R (R Z7714 u40 40) u104 104),(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4780,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u106 Z2181 106),(R Z5775 u100 100),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4076 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1343,(R (R Z4927 u76 76) u100 100),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6107,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7084 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z706,(R Z4330 u100 100),Z706,Z706⟩,⟨(R u86 Z1534 86),Z5098,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2636 113),Z6450,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3439,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z146,Z3706,(R (R (R Z7539 u40 40) u88 88) u104 104),Z146⟩,⟨Z966,Z4698,Z966,Z966⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),Z5448,(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u49 Z2921 49),(R Z6765 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7772,(R u79 Z343 79)⟩,⟨Z1168,Z4830,Z1168,Z1168⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5868,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3106,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R Z562 u76 76),Z4122,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1388,(R (R Z4981 u76 76) u100 100),Z1388,Z1388⟩,⟨(R u49 Z2514 49),(R Z6182 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5154 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2684,Z6530,Z2684,Z2684⟩,⟨Z3493,Z7321,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3559,(R (R Z7379 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z758,Z4492,Z758,Z758⟩,⟨Z1772,Z5235,Z1772,Z1772⟩,⟨(R u113 Z2738 113),Z6618,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3763,Z7634,(R (R Z193 u76 76) u100 100)⟩,⟨Z987,(R Z4738 u76 76),Z987,Z987⟩,⟨Z2096,Z5503,Z2096,Z2096⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6805 u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z406,Z4000,Z7850,Z406⟩,⟨(R Z1260 u26 26),Z4878,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,Z5990,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6971,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4182,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5035 u76 76),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2541,Z6318,Z2541,Z2541⟩,⟨Z3317,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R (R Z7446 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4577 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5274 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2821 63),Z6698,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z244,Z3831,(R (R Z7667 u40 40) u104 104),Z244⟩,⟨(R Z1045 u22 22),Z4762,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5668 u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6844,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,⟨(R u90 Z1324 90),(R Z4906 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u106 Z2380 106),Z6058,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3202 u54 54),Z7031,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z688,Z4240,Z688,Z688⟩,⟨Z1495,Z5065,Z1495,Z1495⟩,⟨(R u49 Z2598 49),(R Z6390 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z7244 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R (R (R Z7515 u40 40) u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z941,Z4646,Z941,Z941⟩,⟨Z1912,Z5309,Z1912,Z1912⟩,⟨(R Z2881 u54 54),Z6744,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,Z7731,(R u15 Z305 15)⟩,⟨Z1132,Z4800,Z1132,Z1132⟩,⟨Z2203,(R Z5780 u100 100),Z2203,Z2203⟩,⟨Z3071,Z6878,Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4092 u76 76),Z512,Z512⟩,⟨Z1355,(R Z4934 u76 76),Z1355,Z1355⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R Z7091 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,Z4348,Z712,Z712⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5117 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2661,(R (R Z6466 u40 40) u104 104),Z2661,Z2661⟩,⟨Z3455,(R Z7289 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z155,Z3721,(R (R (R Z7549 u40 40) u88 88) u104 104),Z155⟩,⟨Z971,Z4708,Z971,Z971⟩,⟨Z1990,Z5453,Z1990,Z1990⟩,⟨(R u49 Z2930 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z356,Z3922,(R (R Z7779 u40 40) u104 104),Z356⟩,⟨(R Z1177 u88 88),Z4836,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2315,Z5872,Z2315,Z2315⟩,⟨Z3110,(R Z6918 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z576,Z4138,Z576,Z576⟩,⟨Z1393,(R Z4988 u76 76),Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6194 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7141,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4446,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),(R (R Z6543 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3500,(R (R Z7336 u40 40) u104 104),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40352 ok40352)
