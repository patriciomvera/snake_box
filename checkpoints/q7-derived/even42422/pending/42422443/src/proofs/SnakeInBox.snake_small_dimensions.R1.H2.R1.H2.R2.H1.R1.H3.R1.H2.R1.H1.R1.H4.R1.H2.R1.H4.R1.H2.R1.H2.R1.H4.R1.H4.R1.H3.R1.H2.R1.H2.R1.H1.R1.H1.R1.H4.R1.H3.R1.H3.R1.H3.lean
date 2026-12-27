import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s25778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212853116956) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 117659019165736) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618214931) (lf 1004400584578973734) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 9002920912068589207564) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 6420223621556246741008) (lf 1138699) (lf 1138699)) (node (lf 1369155863667130408) (lf 16912449588) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 51133398212635) (lf 936853738470637628) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 9002857875967457067046) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 936836693155233932) (lf 981870486713761816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7010609527555859234970) (lf 138555109113976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 972891875097378896) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 7748569363040101335100) (lf 3375389) (lf 3375389))) (node (node (lf 33537050976269) (lf 1135043453861691416) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023044231) (lf 1004384090159480844) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449731119) (lf 9002758780282980319240) (lf 7449731119) (lf 7449731119)) (node (lf 3490135) (lf 134148204101724) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 123158389325876) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 8855256906177794457646) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443449555) (lf 91265841201190) (lf 16443449555) (lf 16443449555)) (node (lf 113643749955258445950943320) (lf 8560036929110215540756) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1206980094371930122) (lf 864770297587728400) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4094074931) (lf 138550679928886) (lf 4094074931) (lf 4094074931)) (node (lf 1826911) (lf 936856481008582724) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 1098969576328888358) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161436819) (lf 1135002771930857496) (lf 14161436819) (lf 14161436819)) (node (lf 11658900736126696718364) (lf 9150593986731289870426) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15638257831) (lf 1044950569250971730) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 1098981670956793916) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413179532) (lf 927827290380206108) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13893197963) (lf 936825694683004940) (lf 13893197963) (lf 13893197963)) (node (lf 7584194665) (lf 891787499184635912) (lf 7584194665) (lf 7584194665)) (lf 3490145))) (node (node (node (lf 1220741) (lf 14630469699) (lf 1220741) (lf 1220741)) (node (lf 15772016811) (lf 9150548926545760272430) (lf 15772016811) (lf 15772016811)) (node (lf 48934106587207) (lf 936842187357421610) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 846758099980615700) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286285) (lf 105562780467216) (lf 1286285) (lf 1286285)) (node (lf 855784546461073558) (lf 131954281152576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 141302345441489) (lf 936857586962661446) (lf 141302345441489) (lf 141302345441489)) (node (lf 17248821441) (lf 8560262121186212380714) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 864793387331960856) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 747672311309844488) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 134155384815708) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 1044942872938086468) (lf 3547567) (lf 3547567))) (node (node (lf 1826959) (lf 113260167282716) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 747678908379611156) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 74774039199752) (lf 7718199347) (lf 7718199347)) (lf 3260781))) (node (node (node (lf 7305658333200028598407) (lf 9663873040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 927843783054671924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 909824987639660594) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329235005) (lf 8560262109091584475156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 8265123208911926280208) (lf 1187857) (lf 1187857)) (node (lf 4362510361) (lf 136353267253326) (lf 4362510361) (lf 4362510361)) (node (lf 1892581) (lf 945866978798223434) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 9002983983354093436978) (lf 3293449) (lf 3293449))) (node (node (lf 3959644179) (lf 15033171992) (lf 3959644179) (lf 3959644179)) (node (lf 178127595151426) (lf 1004413776705437704) (lf 178127595151426) (lf 178127595151426)) (node (lf 7181262891) (lf 9002641686692668473352) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 945870277131780176) (lf 3260747) (lf 3260747))) (node (node (lf 15100813457) (lf 783718697629237288) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192783) (lf 1004418175557320724) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798452) (lf 9002758782482003574796) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3416479)))) (node (node (node (node (lf 90119) (lf 1008913529384468508) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 136350717116456) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 882796792805621798) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880247) (lf 9002947933666353479692) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033385995) (lf 7084306408210998558736) (lf 5033385995) (lf 5033385995)) (node (lf 32439284441139) (lf 1008926169741606964) (lf 32439284441139) (lf 32439284441139)) (node (lf 1126021967331868874) (lf 122608163717180) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105567) (lf 7969885243834116915238) (lf 2105567) (lf 2105567))) (node (node (lf 3422724115) (lf 1134992876326060056) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 9150548944137946316878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908965) (lf 122609505894480) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 936852083834486844) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 92369446043676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 860280996711710732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 765686710691774472) (lf 16175194287) (lf 16175194287)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 878304194132918326) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 105564793733166) (lf 7046766601) (lf 7046766601)) (node (lf 16443400341) (lf 91266713640998) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283625) (lf 9002776801278559600660) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731940491) (lf 1008885487811067920) (lf 9731940491) (lf 9731940491)) (node (lf 64325524299827) (lf 8855301948771138011194) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 1004421477313478724) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 9002812842170206535722) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182728842672787832836) (lf 426008) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559197) (lf 9298240000213807661152) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 7674737355146901635140) (lf 3244337) (lf 3244337))) (node (node (lf 1319067) (lf 1080949679992504348) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1004421473555382284) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192074449) (lf 7748569334452799012872) (lf 132507192074449) (lf 132507192074449)) (lf 3195235))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 9150666020136072118318) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834326425623) (lf 122606955757610) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 7674728321559367811092) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301723143) (lf 9298023783451228373008) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 9150512907644345892928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909216) (lf 108858027245638) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195139) (lf 9003056036550084984874) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 1008908577555300376) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 860285394489851912) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899561) (lf 1099005860212703327) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 972886378411655238) (lf 3260741) (lf 3260741))) (node (node (lf 2214830097) (lf 131951865233436) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 846758098034458644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 1098953083654602760) (lf 16443662515) (lf 16443662515)) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 1080943082922508304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 1135009369000722484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956297302) (lf 122607492628530) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 114852565098911132447113276) (lf 81371108966420) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5435957261) (lf 9150593946049359642640) (lf 5435957261) (lf 5435957261)) (node (lf 8120606745) (lf 131955757547606) (lf 8120606745) (lf 8120606745)) (node (lf 1925351) (lf 111057050501194) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 7674728343549600366652) (lf 3244301) (lf 3244301))) (node (node (lf 12550643867) (lf 963883575726948376) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 1004421473286946824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 7748299118475156291592) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 1044949469739319376) (lf 3457359) (lf 3457359))) (node (node (lf 352291) (lf 9297942731852075089960) (lf 352291) (lf 352291)) (node (lf 1513271052884099088) (lf 122605479362580) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549875) (lf 801717705660317708) (lf 16980549875) (lf 16980549875)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530189774888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981128999046) (lf 837765192095268910) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14430134419) (lf 1004413778718703654) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 972854492574449676) (lf 2039929) (lf 2039929))) (node (node (lf 11476770955) (lf 783705503489703952) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 105565330604086) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 1099000917242314812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 945847187387596838) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 95661001654296) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 9150666037728258162766) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 114362027966544) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 945859283089244220) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 95667980976156) (lf 103914386186389) (lf 103914386186389)) (node (lf 50033081278475) (lf 882810539720867852) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 801715507710803976) (lf 16040911023) (lf 16040911023)) (lf 3244381))) (node (node (node (lf 4630683653) (lf 12482797626) (lf 4630683653) (lf 4630683653)) (node (lf 15637749897) (lf 117659421818926) (lf 15637749897) (lf 15637749897)) (node (lf 16443285653) (lf 1099000915765919782) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302812360920) (lf 801722104780570644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852171285) (lf 9150548933142830039098) (lf 7852171285) (lf 7852171285)) (node (lf 1827023) (lf 1044942872669577284) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 882798991627550762) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182836931263069331460) (lf 136347495333912) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1135012671898730652) (lf 122606687084582) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642343) (lf 1044957723592818776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 936856480807256132) (lf 3195187) (lf 3195187))) (node (node (lf 1826977) (lf 9297978754052024352796) (lf 1826977) (lf 1826977)) (node (lf 13624713357) (lf 1044912086343999500) (lf 13624713357) (lf 13624713357)) (node (lf 132507124957392) (lf 9002947931467330224136) (lf 132507124957392) (lf 132507124957392)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 1135030264486920288) (lf 10134560903) (lf 10134560903)) (node (lf 12684976269) (lf 864791188308672564) (lf 12684976269) (lf 12684976269)) (node (lf 135804250415303) (lf 93465736896554) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 909808494763917332) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 123154966773776) (lf 11745239183) (lf 11745239183)) (node (lf 8120623157) (lf 9150593972437638709312) (lf 8120623157) (lf 8120623157)) (node (lf 876645) (lf 108864469827654) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 8560136024794692288562) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 12885426200) (lf 48929945329673) (lf 48929945329673)) (node (lf 581699) (lf 882810539452432392) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 5460866824533992112136) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 936859779342139466) (lf 3211591) (lf 3211591))) (node (node (lf 6509830169) (lf 8043708243428550230044) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967751) (lf 1004410478975811604) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 7748299120674179547148) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 6862891436130552741904) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461201) (lf 1080969471201902644) (lf 4362461201) (lf 4362461201)) (node (lf 15101272279) (lf 1098976173398679602) (lf 15101272279) (lf 15101272279)) (node (lf 140754468946164) (lf 1098959680724369428) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 114908697059469) (lf 9298275985030361579536) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120508441) (lf 131956025983066) (lf 8120508441) (lf 8120508441)) (node (lf 1925315) (lf 1044957722653294666) (lf 1925315) (lf 1925315)) (node (lf 3391763) (lf 891816086486958140) (lf 3391763) (lf 3391763))) (node (node (lf 12550627467) (lf 1008926169741606936) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 1044909887320743944) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 9002677715489687502856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342673) (lf 115455969427538) (lf 3342673) (lf 3342673))) (node (node (lf 15302197380) (lf 1080956277062271016) (lf 15302197380) (lf 15302197380)) (node (lf 16174948559) (lf 122605479493652) (lf 16174948559) (lf 16174948559)) (node (lf 16980549861) (lf 7969840193544191967244) (lf 16980549861) (lf 16980549861)) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 100059182432291) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 1080959575597154350) (lf 2751782921) (lf 2751782921)) (node (lf 133605092909203) (lf 1004418176765280294) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131113) (lf 9003056020057410568204) (lf 8121131113) (lf 8121131113))) (node (node (lf 13624500363) (lf 9150368766067990708240) (lf 13624500363) (lf 13624500363)) (node (lf 133053390700723) (lf 113261912113206) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057693) (lf 909834889686761540) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 972868786225610790) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 11677319192) (lf 12013723795) (lf 12013723795)) (node (lf 35738221977629) (lf 8855446079352376918102) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 1099000918584492112) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 972880880853516348) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 819740897712701468) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328519691862294538) (lf 891789698409218060) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 846751503984590856) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 1080971125435793466) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 138550143057966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098997070428668052) (lf 891817740988891178) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1153058410315186392) (lf 7453331363877431509012) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1187981) (lf 9150404794865009737744) (lf 1187981) (lf 1187981)) (node (lf 3691307031) (lf 113262583201856) (lf 3691307031) (lf 3691307031)) (node (lf 53332555800609) (lf 122608700719172) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249018081) (lf 936842187156095018) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 12214255640) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 1004379691844468744) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004648) (lf 127550328922204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506491) (lf 8560262135479863541828) (lf 3506491) (lf 3506491))) (node (node (lf 1826971) (lf 105563585773596) (lf 1826971) (lf 1826971)) (node (lf 114362766885004) (lf 122604942622732) (lf 114362766885004) (lf 114362766885004)) (node (lf 1990771) (lf 972852292477452296) (lf 1990771) (lf 1990771)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 79168327057424) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 1116992771199516724) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 882810542271004722) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019293) (lf 8560226080294565445652) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745222791) (lf 8855364976076177129488) (lf 11745222791) (lf 11745222791)) (node (lf 3691323417) (lf 117661569302606) (lf 3691323417) (lf 3691323417)) (node (lf 942183) (lf 1099000917913403462) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 9002902918560800620594) (lf 3178761) (lf 3178761))) (node (node (lf 84628054144109948558278664) (lf 1135012667535654936) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1630403) (lf 891787499385962504) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 7969624018563054534664) (lf 8255283307) (lf 8255283307)) (node (lf 3342663) (lf 972888577434910794) (lf 3342663) (lf 3342663))) (node (node (lf 10805813393) (lf 9150593952646429409308) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297806) (lf 1004413777510744084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 7748380185467472363532) (lf 68727597867061) (lf 68727597867061)) (lf 3187075))) (node (node (node (lf 756683911430455428) (lf 8264843985735028801552) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834153) (lf 14630469684) (lf 7583834153) (lf 7583834153)) (node (lf 136354476007638) (lf 1004410481660166204) (lf 136354476007638) (lf 136354476007638)) (node (lf 140754468896956) (lf 9002812839971183280166) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 114909770817677) (lf 819740897712504856) (lf 114909770817677) (lf 114909770817677)) (node (lf 94905178124558541550600218) (lf 136354475212896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 1098989367538212938) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 909830484996472892) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 1117015860944044056) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 122604674187272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441600868452) (lf 7969741112153366380552) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277139) (lf 9003056061838852423768) (lf 3277139) (lf 3277139))) (node (node (lf 88859811084653856798556166) (lf 102265856147496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206673) (lf 1099000914557960212) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 9002857861673805905932) (lf 8121147447) (lf 8121147447)) (lf 286744))))) (node (node (node (node (node (lf 90117) (lf 878301993364799516) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972421186) (lf 860290894061338662) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130775) (lf 7969930265536739541004) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885787659) (lf 756683905725431824) (lf 2885787659) (lf 2885787659)) (node (lf 1369155862459121680) (lf 1008919572671742004) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 104575551798932480008470554) (lf 936852082962071612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105595) (lf 7674728331454972461094) (lf 2105595) (lf 2105595))) (node (node (lf 936836693155233928) (lf 1008892084880637976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150620029098) (lf 8043744299713359953998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 1004421478118785104) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 7969930291925018607676) (lf 3391773) (lf 3391773))) (node (node (lf 51129237020685) (lf 756690502795198492) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442498) (lf 860278797688422412) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 7748398197666958622728) (lf 16175194347) (lf 16175194347)) (node (lf 3178841) (lf 1099005860212736104) (lf 3178841) (lf 3178841)))) (node (node (node (lf 873778601320824964) (lf 131948911951907) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 335881) (lf 9150404811357684154414) (lf 335881) (lf 335881)) (node (lf 14564352149) (lf 122606687322150) (lf 14564352149) (lf 14564352149)) (node (lf 136905775554793) (lf 9002758786880050085908) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1206980094170578948) (lf 9664102416) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3557187605) (lf 8265105215404137693238) (lf 3557187605) (lf 3557187605)) (node (lf 794719) (lf 945863680263340100) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 1044926380263669798) (lf 8658067577) (lf 8658067577))) (node (node (lf 7748434236364146507923) (lf 100059182432280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 9298239996915272777818) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 1044957723190165586) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 1044938474891575356) (lf 3326251) (lf 3326251))) (node (node (lf 270351) (lf 963856087936040988) (lf 270351) (lf 270351)) (node (lf 15772377291) (lf 945832893937762316) (lf 15772377291) (lf 15772377291)) (node (lf 8657969261) (lf 909801897694150664) (lf 8657969261) (lf 8657969261)) (lf 3514795))) (node (node (node (lf 1613957) (lf 16107044899) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 8855419035764380090414) (lf 12550758539) (lf 12550758539)) (node (lf 65426915254343) (lf 1004418177033715754) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599027) (lf 8560136008302017871892) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 8265006115321614434320) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161190) (lf 136352327729216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622460577) (lf 936857580520210502) (lf 123709622460577) (lf 123709622460577)) (node (lf 9482761497348356702400) (lf 9002983978956046925866) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14429642899) (lf 12482723864) (lf 14429642899) (lf 14429642899)) (node (lf 532541) (lf 1004393985495842824) (lf 532541) (lf 532541)) (node (lf 136904835915945) (lf 127556167499880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 1098986069003436100) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627507527822) (lf 117658213859356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 1004393986301149204) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 1098953083654471688) (lf 16577896691) (lf 16577896691)) (lf 3309933))) (node (node (node (lf 1122313) (lf 927820693310210064) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 963872580610506804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348761) (lf 936853737799548978) (lf 53332287348761) (lf 53332287348761)) (node (lf 68726792364093) (lf 972858890620960788) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973577) (lf 9150566924451595370512) (lf 1140973577) (lf 1140973577)) (node (lf 8120705077) (lf 138552290541646) (lf 8120705077) (lf 8120705077)) (node (lf 1925349) (lf 1004418179181199434) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 1098976173398655026) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 16107044888) (lf 6107389979) (lf 6107389979)) (node (lf 178125514752004) (lf 936853734980976648) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943819) (lf 6936642379230459625480) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 9002956978249003581520) (lf 3293515) (lf 3293515))) (node (node (lf 15101075617) (lf 6715398561528040243240) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412305) (lf 972858889748545556) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250566708) (lf 7748398199865981878284) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3506557)))) (node (node (node (node (lf 155655) (lf 1116999920441557020) (lf 155655) (lf 155655)) (node (lf 819750800968704134) (lf 138549740404776) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 102158438020456222074355730) (lf 1004410480183771174) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 945832893736435724) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 92368640737296) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 1080987063388209204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999919527894007962) (lf 1044957721713770556) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105535) (lf 909818390368567334) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 92362466721816) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 9298122896727891165262) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 1044949475577888848) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 9002947960054632546364) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280076) (lf 8855193845887406506012) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 1004396184787566604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 6936777487219280986120) (lf 16040943823) (lf 16040943823)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 8855301942174068244526) (lf 11342766217) (lf 11342766217)) (node (lf 16443449541) (lf 122606687453222) (lf 16443449541) (lf 16443449541)) (node (lf 141303956283609) (lf 6936777493816350752788) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537246859) (lf 1080943082922737680) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 9298023806540972556346) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 107758515617860) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 846770195682263082) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182836931263069331474) (lf 119852807651352) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16980123837) (lf 9298276029010826690656) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 118753631895640) (lf 15503777959) (lf 15503777959)) (node (lf 3309873) (lf 7674755369545411149892) (lf 3309873) (lf 3309873))) (node (node (lf 1319063) (lf 1134992876326256668) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 76972190040076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419314385) (lf 7969930263337716285448) (lf 141303419314385) (lf 141303419314385)) (lf 3309923))) (node (node (node (lf 4764917767) (lf 1008926176385433690) (lf 4764917767) (lf 4764917767)) (node (lf 1053944579064422538) (lf 9298239972726016966702) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 103367511432038939215151174) (lf 1044940128319766570) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 113259361976336) (lf 5301985295) (lf 5301985295)) (node (lf 4362526773) (lf 9150548936441364922432) (lf 4362526773) (lf 4362526773)) (node (lf 1153045214564843680) (lf 122608834805830) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3219847) (lf 1098971775352274986) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 1080966172666970136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922720) (lf 1004400582565707784) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803241) (lf 1099005867393450088) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293509) (lf 108858899660870) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 136349911810076) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929432590) (lf 846758100181942292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 6936642381429482881036) (lf 16577880275) (lf 16577880275)) (lf 3178869))) (node (node (node (lf 9740061028098481635332) (lf 1116971880478343184) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362461225) (lf 12885426228) (lf 4362461225) (lf 4362461225)) (node (lf 1549291054346977304) (lf 1044957721042681906) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 114852675792886373586534460) (lf 1098959680724238356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214731785) (lf 9298167898639304491024) (lf 2214731785) (lf 2214731785)) (node (lf 4362412057) (lf 136353804124246) (lf 4362412057) (lf 4362412057)) (node (lf 1990887) (lf 122609103241290) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 882808888305942588) (lf 3260685) (lf 3260685))) (node (node (lf 14698127515) (lf 1008919572671741976) (lf 14698127515) (lf 14698127515)) (node (lf 1876165) (lf 74773166784520) (lf 1876165) (lf 1876165)) (node (lf 15772246187) (lf 666607517815701512) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 114356457799760) (lf 3490127) (lf 3490127))) (node (node (lf 417827) (lf 819747494782468136) (lf 417827) (lf 417827)) (node (lf 12396716473473078771728) (lf 1044916484390510612) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028069) (lf 9002812825677532119052) (lf 139104933028069) (lf 139104933028069)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 95661001654307) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 864786790262145070) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16309248211) (lf 936853736994242598) (lf 16309248211) (lf 16309248211)) (node (lf 66528440393833) (lf 1044912086343974924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624254603) (lf 6715398548333900709904) (lf 13624254603) (lf 13624254603)) (node (lf 133602945163411) (lf 8855301946572114755638) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 891820491177246788) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 9002956955159259398182) (lf 2056383) (lf 2056383))) (node (node (lf 10403094675) (lf 819750793317302296) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 8265123247394833252438) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274567) (lf 114356457824336) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 9002956967253887303740) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 8855220867485170778140) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 882782499154460684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 9002812823478508863496) (lf 16040714415) (lf 16040714415)) (lf 3277149))) (node (node (node (lf 9463472261) (lf 927848738104918074) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 123156980039726) (lf 127554691580040) (lf 127554691580040)) (node (lf 134154915823812) (lf 882810541734133802) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153058410315284712) (lf 9002812830075578630164) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731940485) (lf 7896026197850478526480) (lf 9731940485) (lf 9731940485)) (node (lf 64325524299797) (lf 9150566947541339553850) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843297) (lf 1044957722250641476) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 909820589391822890) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537312403) (lf 138546787024920) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 122609640030271) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 118754504335448) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 8560226106682844512324) (lf 3309875) (lf 3309875))) (node (node (lf 1269911) (lf 7084387479601361141788) (lf 1269911) (lf 1269911)) (node (lf 14027366541) (lf 1044957718492545036) (lf 14027366541) (lf 14027366541)) (node (lf 140753663541456) (lf 945830694713180168) (lf 140753663541456) (lf 140753663541456)) (lf 3228009))) (node (node (node (lf 11208302727) (lf 1135043453861691459) (lf 11208302727) (lf 11208302727)) (node (lf 1548429) (lf 12214255668) (lf 1548429) (lf 1548429)) (node (lf 119311441649815) (lf 122606955888682) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 9002920916466635718676) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 131951059927056) (lf 13892722831) (lf 13892722831)) (node (lf 4362526761) (lf 9150666030031676768320) (lf 4362526761) (lf 4362526761)) (node (lf 942181) (lf 108858899685446) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 9002857882564526833714) (lf 3318163) (lf 3318163))) (node (node (lf 5972893717) (lf 1008911876090232856) (lf 5972893717) (lf 5972893717)) (node (lf 614467) (lf 882780300131205128) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 6124949611188743929864) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227975) (lf 9002947967751213940810) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 8855419025868775440412) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 891794096455729172) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 666609716838957068) (lf 16309182643) (lf 16309182643)) (lf 3424633))) (node (node (node (lf 92918464454789) (lf 7084252365015470014480) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583834159) (lf 1116998268757737524) (lf 7583834159) (lf 7583834159)) (node (lf 16711885015) (lf 1099000916571226162) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 8560054953404329705510) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 114908697059465) (lf 756690501989793816) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 111063493083210) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 8560181066288524214332) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 1117012562409111576) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 1044957718224109576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639371844329750628) (lf 6272640657369000624136) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162451) (lf 1098993765584830546) (lf 3162451) (lf 3162451))) (node (node (lf 1368103) (lf 1134999473396023336) (lf 1368103) (lf 1368103)) (node (lf 14027448465) (lf 1098959680724000788) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863588) (lf 846753701934104588) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3489947672)))) (node (node (node (node (lf 1138823) (lf 1597492) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 1135002771930906670) (lf 7046766631) (lf 7046766631)) (node (lf 133605361344659) (lf 972882534013272102) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131097) (lf 1098955282677858316) (lf 8121131097) (lf 8121131097))) (node (node (lf 7453250302387237781643) (lf 9297942718657935556624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133053122240658) (lf 123157516910646) (lf 133053122240658) (lf 133053122240658)) (node (lf 1567320846489067610) (lf 909834883244310596) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1958111) (lf 9002983976757023670310) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 1008901980485435416) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311925) (lf 9298167937122211463254) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 1004421478253002834) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 9002983988851651575868) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413228692) (lf 837755296490618908) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99740291233317385788735498) (lf 1004411577950584844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 9002857859474782650376) (lf 7584211053) (lf 7584211053)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 1135014320964337722) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 8265069182209072152622) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134154513055892) (lf 1004411579963850794) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410180968664) (lf 7674692292762348781588) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10537246853) (lf 102264245534736) (lf 10537246853) (lf 10537246853)) (node (lf 7986405415) (lf 117660629778496) (lf 7986405415) (lf 7986405415)) (node (lf 106390194929471084095537184) (lf 1098986069003329604) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018049) (lf 945849386410852394) (lf 17249018049) (lf 17249018049))) (node (node (lf 3691192343) (lf 1008906378532012056) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 666607518017028104) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044840) (lf 127558314950748) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522875) (lf 972885278900027460) (lf 3522875) (lf 3522875))) (node (node (lf 1237135) (lf 8855301932278463594524) (lf 1237135) (lf 1237135)) (node (lf 13960298636) (lf 1098955282677751820) (lf 13960298636) (lf 13960298636)) (node (lf 7852679251) (lf 8560262102494514708488) (lf 7852679251) (lf 7852679251)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 819734300642705424) (lf 11208417415) (lf 11208417415)) (node (lf 3154436111) (lf 1135007169977434164) (lf 3154436111) (lf 3154436111)) (node (lf 9076798002144061472918) (lf 882803389875388466) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889492573) (lf 936830093601931284) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13892706439) (lf 9150512881256066826256) (lf 13892706439) (lf 13892706439)) (node (lf 8120623145) (lf 119860592590926) (lf 8120623145) (lf 8120623145)) (node (lf 942187) (lf 936859785985917002) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 9002920932959310135346) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 13825064984) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1004411577682149384) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 630578720796672008) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 111057922916426) (lf 3162443) (lf 3162443))) (node (node (lf 12953329821) (lf 9150666010240467468316) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125265038) (lf 936830092729516052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681444) (lf 7969741114352389636108) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3219847))) (node (node (node (lf 92368171745412) (lf 8855139796094808195088) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583637521) (lf 15033172020) (lf 7583637521) (lf 7583637521)) (node (lf 1794139) (lf 891816086688284732) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 7969840207837843128358) (lf 1056891) (lf 1056891))) (node (node (lf 114909770817673) (lf 837755296490422296) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916399648939) (lf 138553498501216) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 8560199080687033729084) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025421) (lf 1135030259721961496) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768159698950) (lf 1098953083654496264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 747672311108517896) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 1098997064119713880) (lf 3293523) (lf 3293523))) (node (node (lf 88859811120682653817520134) (lf 8855274917277769089064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174948497) (lf 860280998456541222) (lf 16174948497) (lf 16174948497)) (node (lf 7986896951) (lf 7674728317161321299980) (lf 7986896951) (lf 7986896951)) (lf 1597464))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 123156577386536) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470404365078690807826) (lf 1004406082137194534) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130743) (lf 936825694481678348) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033271307) (lf 6715371526736136437776) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667081232) (lf 1080977167783411764) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 104576584825608357357961242) (lf 972880879981101116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 882796792604295206) (lf 2105591) (lf 2105591))) (node (node (lf 936836693155217544) (lf 1080949679992307736) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227824150620029082) (lf 8265105228598277226574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 114362027835472) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 936852082760745020) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569877) (lf 6862945485923151052828) (lf 51131384569877) (lf 51131384569877)) (node (lf 963883583311200390) (lf 747674510333100044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 7969759126551875895304) (lf 16175194343) (lf 16175194343)) (lf 3211609))) (node (node (node (lf 1089541) (lf 131948912074804) (lf 1089541) (lf 1089541)) (node (lf 860201) (lf 102266258800686) (lf 860201) (lf 860201)) (node (lf 16443400389) (lf 1044940128051331110) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554777) (lf 6936741465019331723284) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1206980094371930116) (lf 927820693310439440) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852171315) (lf 9150666024534118629430) (lf 7852171315) (lf 7852171315)) (node (lf 778331) (lf 1004418178778546244) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 9003056034351061729318) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 102258474123288) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 9298276025712291807322) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 115455969452114) (lf 16040911015) (lf 16040911015)) (node (lf 3178801) (lf 9003056046445689634876) (lf 3178801) (lf 3178801))) (node (node (lf 221207) (lf 981870486713958428) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 1004418175020449804) (lf 14698504331) (lf 14698504331)) (node (lf 7584194641) (lf 909801898767892488) (lf 7584194641) (lf 7584194641)) (lf 3539297))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (node (lf 15772115115) (lf 9298140893534214635566) (lf 15772115115) (lf 15772115115)) (node (lf 48934106488855) (lf 1004421475568648234) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599019) (lf 846758101054357524) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 8855301925681393827856) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220161174) (lf 138551351017536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564909264) (lf 1004418178912763974) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162371) (lf 93465736871978) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 927843783054671896) (lf 12282159239) (lf 12282159239)) (node (lf 106115624304800) (lf 860280996443275272) (lf 106115624304800) (lf 106115624304800)) (node (lf 136905372803301) (lf 127550597431391) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 936857580318883910) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 1004396185324437524) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 1044909887589253128) (lf 16846332147) (lf 16846332147)) (lf 3342701))) (node (node (node (lf 79790579942186610048679940) (lf 963849490866044944) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664260750) (lf 981886979388424244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426882073) (lf 1004418177570586674) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658288700) (lf 9002983966861419020308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140957193) (lf 9298140877041540218896) (lf 1140957193) (lf 1140957193)) (node (lf 3557105689) (lf 119861129461846) (lf 3557105689) (lf 3557105689)) (node (lf 1990885) (lf 972888576562495562) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 9003056040948131495986) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 16643981336) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 936823495659749384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 7453151213295266594824) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 8560262142076933308496) (lf 3342667) (lf 3342667))) (node (node (lf 1008911880453062800) (lf 6862972514117985091624) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62127843434513) (lf 1004421474092253204) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 7969759128750899150860) (lf 139104933028083) (lf 139104933028083)) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 878304193193394216) (lf 155659) (lf 155659)) (node (lf 1035927981531660455) (lf 9298239969427482083368) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14698602707) (lf 1004411579695415334) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 9002956940865608237068) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 8855193839290336739344) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 1135039055815114804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1126021967331868826) (lf 103361341546556) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056439) (lf 7969930279830390702118) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 11274616856) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026805) (lf 8265123242996786741326) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 1044949469739343952) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 7969939299124273365052) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736230924) (lf 783712100559470620) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 801717705861644300) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 801715506637062152) (lf 16040943791) (lf 16040943791)) (lf 3178845))) (node (node (node (lf 1409392645) (lf 1008913531129298998) (lf 1409392645) (lf 1409392645)) (node (lf 15637749927) (lf 9150449847353957941294) (lf 15637749927) (lf 15637749927)) (node (lf 14564237461) (lf 1098983323579875366) (lf 14564237461) (lf 14564237461)) (node (lf 136905641238745) (lf 7674647256766074994708) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537246859) (lf 1134986279256490000) (lf 10537246859) (lf 10537246859)) (node (lf 4094074901) (lf 131953878499386) (lf 4094074901) (lf 4094074901)) (node (lf 1827035) (lf 122608700588100) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 9002857878166480322602) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182836929063844724740) (lf 123151745187864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139101174472861) (lf 9298276037806919712880) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870068535266164902) (lf 122610042765400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326257) (lf 7748569367438147846212) (lf 3326257) (lf 3326257))) (node (node (lf 1319055) (lf 7084369465202851627036) (lf 1319055) (lf 1319055)) (node (lf 14027415749) (lf 122604942491660) (lf 14027415749) (lf 14027415749)) (node (lf 1153054011731804368) (lf 936823495458422792) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342691))) (node (node (node (lf 4765048839) (lf 1080987068958376032) (lf 4765048839) (lf 4765048839)) (node (lf 1548459) (lf 9298276001523035996206) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151126) (lf 1044957720505810986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 9002902902068126203924) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 117657408552976) (lf 9731956875) (lf 9731956875)) (node (lf 3691421737) (lf 8855419045659984740416) (lf 3691421737) (lf 3691421737)) (node (lf 9445746397715736690848) (lf 1044943978019749958) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3252619) (lf 7231970451485188653106) (lf 3252619) (lf 3252619))) (node (node (lf 1677910025) (lf 1116994970222805016) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 860290892048072712) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465828) (lf 134148204101727) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 9003056051943247773766) (lf 3342661) (lf 3342661))) (node (node (lf 2214797329) (lf 138548935098396) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300615) (lf 1004406080929234964) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 7453151215494289850380) (lf 16577880243) (lf 16577880243)) (lf 3277173))) (node (node (node (lf 9740061028098951421958) (lf 1134986279256260624) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3154452497) (lf 981890277923356724) (lf 3154452497) (lf 3154452497)) (node (lf 12691900407449987498008) (lf 122607492759602) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139105067245757) (lf 1044916484659019796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5435957257) (lf 9150666003643397701648) (lf 5435957257) (lf 5435957257)) (node (lf 8120705065) (lf 138552827412566) (lf 8120705065) (lf 8120705065)) (node (lf 1892547) (lf 1044946177043005514) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 7453376421863937851452) (lf 3293453) (lf 3293453))) (node (node (lf 12550627475) (lf 1080977167783411736) (lf 12550627475) (lf 12550627475)) (node (lf 1613957) (lf 122604674056200) (lf 1613957) (lf 1613957)) (node (lf 1126030764498567338) (lf 8559955857719852957704) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211601) (lf 1098992666073071696) (lf 3211601) (lf 3211601))) (node (node (lf 1384581) (lf 864783491727261736) (lf 1384581) (lf 1384581)) (node (lf 1513271053890756624) (lf 1044957719029415956) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980582645) (lf 7674692288364302270476) (lf 16980582645) (lf 16980582645)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 95662008336430) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 11677368366) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 936839988334166054) (lf 14698569875) (lf 14698569875)) (node (lf 70926621122665) (lf 76973062455308) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476885643) (lf 7084333429808762830864) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 9150449851752004452406) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555816989) (lf 891820484734795844) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 972868785151868966) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 837765192095219736) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 8855419057754612645974) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274535) (lf 122609506025552) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 972880879779774524) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638229) (lf 9150368772665060474908) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175256455500754599946) (lf 1004410478438940684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 7969840191345168711688) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293533))) (node (node (node (lf 10000343173) (lf 981891933633462330) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 118761350267028) (lf 882798991828877354) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153058410315284696) (lf 7231970434992514236436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537279629) (lf 8264961079325340647440) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 9150666026733141884986) (lf 1499191) (lf 1499191)) (node (lf 53332555800657) (lf 107764958199876) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050817) (lf 9002920928561263624234) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537312389) (lf 837769590141796376) (lf 10537312389) (lf 10537312389)) (node (lf 516151) (lf 860264503768612872) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820840) (lf 122610042896472) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 936856481880997956) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 8855274910680699322396) (lf 1269903) (lf 1269903)) (node (lf 13960298692) (lf 105012756578316) (lf 13960298692) (lf 13960298692)) (node (lf 1153054011731804368) (lf 945830695786921992) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3260777))) (node (node (node (lf 13355786375) (lf 702640708586242064) (lf 13355786375) (lf 13355786375)) (node (lf 12617859212) (lf 1008906378532012084) (lf 12617859212) (lf 12617859212)) (node (lf 9076798002144061571270) (lf 1099000916034355242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 7748569341049868779540) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 136349106503696) (lf 11745222795) (lf 11745222795)) (node (lf 4362526745) (lf 9298239982621621616704) (lf 4362526745) (lf 4362526745)) (node (lf 827427) (lf 122608834936902) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 7674728338052042227762) (lf 3326211) (lf 3326211))) (node (node (lf 2214797321) (lf 1080969471201902616) (lf 2214797321) (lf 2214797321)) (node (lf 680003) (lf 1004410478170505224) (lf 680003) (lf 680003)) (node (lf 1117024664621449384) (lf 6272523563778688778248) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3260743) (lf 945866978596896842) (lf 3260743) (lf 3260743))) (node (node (lf 6509830161) (lf 9150566931048665137180) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297862) (lf 1004411578487455764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 666609717912698892) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251))) (node (node (node (lf 756683911430455428) (lf 85771570872336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583686673) (lf 1135012667535654964) (lf 7583686673) (lf 7583686673)) (node (lf 136904298930391) (lf 882810542942093372) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754468946108) (lf 6936777503711955402790) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 88520417976457) (lf 783712100156669976) (lf 88520417976457) (lf 88520417976457)) (node (lf 33539064487979) (lf 138553095848026) (lf 33539064487979) (lf 33539064487979)) (node (lf 1089999768121016514) (lf 111057922941002) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3195157) (lf 891816087560699964) (lf 3195157) (lf 3195157))) (node (node (lf 14698373275) (lf 1135026961187029016) (lf 14698373275) (lf 14698373275)) (node (lf 12027664488512300269574) (lf 105012488142856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868458) (lf 6936723444023752441864) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195219) (lf 118754504310872) (lf 3195219) (lf 3195219))) (node (node (lf 88858040197222780681601030) (lf 100066832859176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085573265) (lf 1098983322371915796) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147507) (lf 8560136003903971360780) (lf 8121147507) (lf 8121147507)) (lf 4496719896)))) (node (node (node (node (lf 1204359) (lf 113254932578339) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 7084369475098456277038) (lf 2751782921) (lf 2751782921)) (node (lf 8929206034056095482002) (lf 1004421475300212774) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658034793) (lf 6936723450620822208532) (lf 8658034793) (lf 8658034793))) (node (node (lf 1155085) (lf 819734300642934800) (lf 1155085) (lf 1155085)) (node (lf 133053390676114) (lf 131953610063926) (lf 133053390676114) (lf 133053390676114)) (node (lf 1567305453124927516) (lf 1004413780731969604) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1958079) (lf 1044926379995136038) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 1080959575597105176) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 9150666042126304673878) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 115455097012306) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 1044938474623041596) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228684) (lf 864776894657495068) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14698537163) (lf 909832137485139980) (lf 14698537163) (lf 14698537163)) (node (lf 70926084186217) (lf 7674728314962298044424) (lf 70926084186217) (lf 70926084186217)) (lf 3440993))) (node (node (node (lf 1155205) (lf 12885426211) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 9150512897748741242926) (lf 12550791339) (lf 12550791339)) (node (lf 134154915709076) (lf 909820589593149482) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389615707) (lf 7748479269057321205780) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246853) (lf 8855274904083629555728) (lf 10537246853) (lf 10537246853)) (node (lf 135801968418983) (lf 119859653066816) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095471648) (lf 1099000917779185732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952545) (lf 9002956957358282653738) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838675991) (lf 1080963973643681816) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 1004384089891045384) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860028456) (lf 7248535644) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326269) (lf 1044942872669552708) (lf 3326269) (lf 3326269))) (node (node (lf 1826967) (lf 9150449837458353291292) (lf 1826967) (lf 1826967)) (node (lf 13557596300) (lf 1099000914021089292) (lf 13557596300) (lf 13557596300)) (node (lf 7852679219) (lf 972852293551194120) (lf 7852679219) (lf 7852679219)) (lf 3195245))) (node (node (node (lf 13355901063) (lf 837748699420622864) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 864793387331960884) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 1004410480989077554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 9002947938064399990804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 8265105194513416765456) (lf 13892968591) (lf 13892968591)) (node (lf 8120623129) (lf 123159127523406) (lf 8120623129) (lf 8120623129)) (node (lf 942147) (lf 936859779543466058) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 936846585202606130) (lf 3227913) (lf 3227913))) (node (node (lf 3959660571) (lf 14362001432) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 909832137216704520) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 8559919828922833928200) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 1098989367538188362) (lf 3195211) (lf 3195211))) (node (node (lf 15100813469) (lf 9298239962830412316700) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 1004417076045676564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 747674510131773452) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3375485))) (node (node (node (lf 92368641532038) (lf 9150287701274697891856) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583834129) (lf 16107044916) (lf 7583834129) (lf 7583834129)) (node (lf 51133398278219) (lf 1004411581171810364) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 846767995585265702) (lf 1007735) (lf 1007735))) (node (node (lf 720655664502898824) (lf 864776894657298456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648923) (lf 136355548954736) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 945870277333106768) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 909830486070214716) (lf 3326229) (lf 3326229))) (node (node (lf 51129505521685) (lf 1117024657037197336) (lf 51129505521685) (lf 51129505521685)) (node (lf 127008023109831) (lf 1099000913752653832) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 8560036922513145774088) (lf 7584211023) (lf 7584211023)) (node (lf 3342675) (lf 127550597431388) (lf 3342675) (lf 3342675))) (node (node (lf 88859811120685952352403462) (lf 105564391079976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898670224) (lf 1004396186532397094) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 9002902897670079692812) (lf 7986798647) (lf 7986798647)) (lf 123158389325848))))) (node (node (node (node (node (lf 548869) (lf 981891931620196380) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512451469747699730) (lf 882810541465698342) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880279) (lf 936825695555420172) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885902347) (lf 6862945479326081286160) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 1008923970718318644) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 103360469106748) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 8560172046994641551398) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 1116978477548142616) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 8855401038958056620110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 114355585384528) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 8560226102284798001212) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569869) (lf 7084306414808068325404) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035941177349128326) (lf 1004393985764278284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 8560054936911655288840) (lf 16175194319) (lf 16175194319)) (lf 3277145))) (node (node (node (lf 872488965) (lf 138551552344116) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 9150422825756193669166) (lf 7046766601) (lf 7046766601)) (node (lf 14161584277) (lf 105014501408806) (lf 14161584277) (lf 14161584277)) (node (lf 136905775456473) (lf 765693306687799316) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86321394720907) (lf 981863889644191760) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834773) (lf 105565599039546) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 972885278027612228) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 1098969576329019430) (lf 8658067553) (lf 8658067553))) (node (node (lf 29139004497941) (lf 105557411659800) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 9150666047623862812768) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 122609640243282) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 1098981670956924988) (lf 3211569) (lf 3211569))) (node (node (lf 86441664369572614215221262) (lf 1008892084880834588) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772246155) (lf 972854491702034444) (lf 15772246155) (lf 15772246155)) (node (lf 7584161873) (lf 9002920909869565952008) (lf 7584161873) (lf 7584161873)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 9150593962542034059310) (lf 15771984011) (lf 15771984011)) (node (lf 65426781003847) (lf 93464864456746) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 9002857866071852417044) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301723147) (lf 9150449830861283524624) (lf 5301723147) (lf 5301723147)) (node (lf 1107989974220062870) (lf 7896134310629814681664) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1013431976446263456) (lf 1004421477447696454) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3187075) (lf 1098971775352143914) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 981886979388424216) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922748) (lf 1004396184519131144) (lf 140750441922748) (lf 140750441922748)) (node (lf 132506789388457) (lf 127558314983528) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 8560262136579375169606) (lf 3227973) (lf 3227973))) (node (node (lf 2214830105) (lf 123155772080156) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 1004400583371014164) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 9003056017858387312648) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 1008885487810838544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 1080966172666970164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769369) (lf 1004421476105519154) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672121417788) (lf 1044916484390486036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361882121) (lf 8855446040869469945872) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120606761) (lf 123159664394326) (lf 8120606761) (lf 8120606761)) (node (lf 1876163) (lf 1004421477716131914) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 1098976173398786098) (lf 3195149) (lf 3195149))) (node (node (lf 10537361547) (lf 16912449560) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 1004418174752014344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 7674512142180183867400) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 972891875969794128) (lf 3359055) (lf 3359055))) (node (node (lf 319523) (lf 95668786282536) (lf 319523) (lf 319523)) (node (lf 62128917192721) (lf 81370236551188) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114419) (lf 9002776796880513089548) (lf 16712114419) (lf 16712114419)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 11274616867) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 819750793317351470) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16309215443) (lf 909818390569893926) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 972854491500707852) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 9297915697060171284496) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 102266795671606) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331803290) (lf 122608163848252) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056431) (lf 936839988132839462) (lf 2056431) (lf 2056431))) (node (node (lf 82814444134824463330082835) (lf 981877083783626776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738222026781) (lf 9150593980134220103758) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876165) (lf 1044957723055947856) (lf 1876165) (lf 1876165)) (node (lf 3522847) (lf 8560235109484052758588) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 7084333436405832597532) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 1004400582834143244) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 8560090965708674318344) (lf 16040911055) (lf 16040911055)) (lf 3195229))) (node (node (node (lf 4630618117) (lf 1135014320695902262) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 9298023799943902789678) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443449493) (lf 1098969576328912934) (lf 16443449493) (lf 16443449493)) (node (lf 141303956185305) (lf 8560090972305744085012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1155211) (lf 7084369458605781860368) (lf 1155211) (lf 1155211)) (node (lf 7852236853) (lf 136351925076026) (lf 7852236853) (lf 7852236853)) (node (lf 1827031) (lf 1044942878508122180) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 7674728333653995716650) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182836931262867980292) (lf 131948911951896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980091037) (lf 122605479125012) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 1044953867785855064) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 7969930296323065118788) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 14027415693) (lf 1044940126306500620) (lf 14027415693) (lf 14027415693)) (node (lf 140753663541480) (lf 936823496532164616) (lf 140753663541480) (lf 140753663541480)) (lf 3178857))) (node (node (node (lf 9597689991) (lf 1117015865977405536) (lf 9597689991) (lf 9597689991)) (node (lf 1400973) (lf 837769590141796404) (lf 1400973) (lf 1400973)) (node (lf 119311441748167) (lf 105014769844266) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 7674755343157132083220) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 119856431841296) (lf 9731956871) (lf 9731956871)) (node (lf 3691421721) (lf 9298140903429819285568) (lf 3691421721) (lf 3691421721)) (node (lf 843877) (lf 1044957722384859206) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 7969840214434912895026) (lf 3285391) (lf 3285391))) (node (node (lf 1677893641) (lf 1135009369000722456) (lf 1677893641) (lf 1677893641)) (node (lf 565315) (lf 1004406080123928584) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 134155384815724) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162439) (lf 1098987168515063878) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 7896134290838605381660) (lf 4362346521) (lf 4362346521)) (node (lf 131405666967755) (lf 882786897200971796) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 7674512144379207122956) (lf 16846315731) (lf 16846315731)) (lf 3309941))) (node (node (node (lf 9740061028098951421956) (lf 702640710196887568) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583686697) (lf 1008911876090232884) (lf 7583686697) (lf 7583686697)) (node (lf 1549304248486510616) (lf 1098976173398417458) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141304224719037) (lf 9003056024455457079316) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 79724190736521) (lf 9298239956233342550032) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120705049) (lf 123159932829786) (lf 8120705049) (lf 8120705049)) (node (lf 1990891) (lf 1044946171204460618) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 7674737350748855124028) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 1080981565829988376) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1044940126038065160) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 666607518889443336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244369) (lf 1044950569250947154) (lf 3244369) (lf 3244369))) (node (node (lf 1876137) (lf 11274715176) (lf 1876137) (lf 1876137)) (node (lf 15101206735) (lf 81371108990996) (lf 15101206735) (lf 15101206735)) (node (lf 16712114405) (lf 7748479264659274694668) (lf 16712114405) (lf 16712114405)) (lf 107212047810576)))) (node (node (node (node (lf 1204357) (lf 13087653934) (lf 1204357) (lf 1204357)) (node (lf 335911) (lf 1008901980485484590) (lf 335911) (lf 335911)) (node (lf 133605361377491) (lf 1004417077253636134) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077785) (lf 1098955282677727244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624369291) (lf 95667175669776) (lf 13624369291) (lf 13624369291)) (node (lf 102266796662930) (lf 9298023804341949300790) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718605853) (lf 1004411581708681284) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 8560262118987189125158) (lf 2023647) (lf 2023647))) (node (node (lf 14161191059) (lf 864786790262095896) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 9150566962934502342742) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 1098992666073096272) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 8560262131081817030716) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 9297942725255005323292) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328513094792527882) (lf 891817738975625228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 8560136001704948105224) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 1122437) (lf 1008913531397734458) (lf 1122437) (lf 1122437)) (node (lf 10994736881380318601250) (lf 136351119769646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134154915823764) (lf 1004410480452206634) (lf 134154915823764) (lf 134154915823764)) (node (lf 1121531563521933528) (lf 7305757411287486660628) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537279629) (lf 8855256889685120040976) (lf 10537279629) (lf 10537279629)) (node (lf 3691405351) (lf 9298239979323086733370) (lf 3691405351) (lf 3691405351)) (node (lf 70925010313305) (lf 107759388057668) (lf 70925010313305) (lf 70925010313305)) (node (lf 17249018097) (lf 7969930282029413957674) (lf 17249018097) (lf 17249018097))) (node (node (lf 85771907383428) (lf 864791188308672536) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 630578720997998600) (lf 516143) (lf 516143)) (node (lf 13282160193960349040680) (lf 1099000919121363032) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 9002947964452679057476) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 9297996768450533867548) (lf 1564827) (lf 1564827)) (node (lf 114362766885004) (lf 76973062479884) (lf 114362766885004) (lf 114362766885004)) (node (lf 140753663492304) (lf 9002956938666584981512) (lf 140753663492304) (lf 140753663492304)) (lf 3309929))) (node (node (node (lf 11208351879) (lf 783705503086870544) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1080963973643681844) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 1004406082942500914) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 936830092528189460) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 138548129792016) (lf 13892706443) (lf 13892706443)) (node (lf 8120705079) (lf 9298276011418640646208) (lf 8120705079) (lf 8120705079)) (node (lf 876647) (lf 1098987168514957382) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 9002893911361545863218) (lf 3350935) (lf 3350935))) (node (node (lf 5972893705) (lf 1116998268757737496) (lf 5972893705) (lf 5972893705)) (node (lf 1614019) (lf 891817738707189768) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 7748263089678137262088) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 9002956974950468698186) (lf 3293511) (lf 3293511))) (node (node (lf 6510092321) (lf 8855446047466539712540) (lf 6510092321) (lf 6510092321)) (node (lf 8191291231262545068174) (lf 909808494965243924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 9002677717688710758412) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 79174032212100) (lf 8043483056850111528976) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362412049) (lf 13825065012) (lf 4362412049) (lf 4362412049)) (node (lf 16711950553) (lf 882808887433527356) (lf 16711950553) (lf 16711950553)) (node (lf 139105000128700) (lf 8560090982201348735014) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 114908697043081) (lf 85765396856856) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665754) (lf 131956428636256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 122609103372362) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 7969903270327254335548) (lf 3227925) (lf 3227925))) (node (node (lf 8043618171440365453450) (lf 1080987063388209176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736546106338197510) (lf 74774039224328) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399517284) (lf 7231871349203642138632) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227987) (lf 1044953868054364248) (lf 3227987) (lf 3227987))) (node (node (lf 88859811120685952419553314) (lf 8855256902879259574312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16175079633) (lf 1098959680724262932) (lf 16175079633) (lf 16175079633)) (node (lf 8121147479) (lf 846753703007846412) (lf 8121147479) (lf 8121147479)) (lf 107214866432024)))) (node (node (node (node (lf 1204363) (lf 113254932701236) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 100067235512366) (lf 7046766631) (lf 7046766631)) (node (lf 14564352197) (lf 105014501277734) (lf 14564352197) (lf 14564352197)) (node (lf 8121032793) (lf 747678908178284564) (lf 8121032793) (lf 8121032793))) (node (node (lf 1206973497100812292) (lf 837748699420852240) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1089973376620322962) (lf 136351656640566) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1567320846489067548) (lf 936856487451033668) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1827007) (lf 91266713616422) (lf 1827007) (lf 1827007))) (node (node (lf 14161240211) (lf 1116988373152940056) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810909) (lf 8855446081551400173658) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 122609640112210) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 103361341521980) (lf 3244331) (lf 3244331))) (node (node (lf 846763051944411276) (lf 10469408796) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15772278987) (lf 909804096918732812) (lf 15772278987) (lf 15772278987)) (node (lf 62129722695761) (lf 8560172030501967134728) (lf 62129722695761) (lf 62129722695761)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 8265105211006091182126) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 936853737262678058) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7969840197942238478356) (lf 8389615675) (lf 8389615675))) (node (node (lf 1155205) (lf 9150422809263519252496) (lf 1155205) (lf 1155205)) (node (lf 135801968418967) (lf 123158187999296) (lf 135801968418967) (lf 135801968418967)) (node (lf 106390194929471083827036192) (lf 909835989198389318) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248952513) (lf 972870984175124522) (lf 17248952513) (lf 17248952513))) (node (node (lf 3691175955) (lf 1116992771199516696) (lf 3691175955) (lf 3691175955)) (node (lf 1564847) (lf 860278797419986952) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 14966161500) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 107759388033092) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 9298023790048298139676) (lf 1564815) (lf 1564815)) (node (lf 13960249484) (lf 860278798225293332) (lf 13960249484) (lf 13960249484)) (node (lf 8255332435) (lf 1044909887320719368) (lf 8255332435) (lf 8255332435)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 864770297587499024) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 12482723892) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777753) (lf 1004411580500721714) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 9002956945263654748180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 9150548910053085855760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362510377) (lf 131955220676686) (lf 4362510377) (lf 4362510377)) (node (lf 106994141370981130044981282) (lf 1004417079669555274) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 9002947954557074407474) (lf 3260681) (lf 3260681))) (node (node (lf 6107144219) (lf 14630469656) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 909801897895477256) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 630578721870413832) (lf 7449960523) (lf 7449960523)) (node (lf 3244363) (lf 1098989367538319434) (lf 3244363) (lf 3244363))) (node (node (lf 12953329809) (lf 9298275991627431346204) (lf 12953329809) (lf 12953329809)) (node (lf 1712209) (lf 945837291984273428) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272316468) (lf 8560036924712169029644) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3391869))) (node (node (node (lf 92368641532036) (lf 9297861653864642740240) (lf 92368641532036) (lf 92368641532036)) (node (lf 1369129474180055056) (lf 16643981364) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 67626206978123) (lf 909830485197799484) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 8560136018197622521894) (lf 974959) (lf 974959))) (node (node (lf 936828446616682632) (lf 10469212184) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001260109995) (lf 138554572243056) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 1004418179583852624) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 9002920938456868274236) (lf 3424537) (lf 3424537))) (node (node (lf 33537319477261) (lf 1135039055815114776) (lf 33537319477261) (lf 33537319477261)) (node (lf 118211393151111) (lf 666609717040283660) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 747672312182259720) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 1099005860212703324) (lf 3424599) (lf 3424599))) (node (node (lf 100617059377319) (lf 113260972589096) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 909804096717406220) (lf 16712130803) (lf 16712130803)) (lf 138551552344088))))))
set_option maxRecDepth 524288 in
private def p25778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42362c6c500211c0e0e584a3097a1e6c3f0870302ba06243ef863f0cca1e643f4873505560bde19982f685f30ccc17c4485894a1212225c4a708951136253844c879712a41e5439586a60e521ccc35307310e4e1a9839288130d5420444bb894612ea03fc4ad00fd01d611580748697078c1a5502583aa4092819c561206540662e990189f870d3c7e1507b83ba13227fac3511fe9400e25690029f670cfc7d94263867e098a134c33f04d10f7625883dc891312b424443ab86b60eaa1ebc4b107ad0f5625883d487b712c41ed42c3867a0b0a163c33d058d0b2619e82c886130cec184430186760c0220ec35d08390e261ac838888bb12bc22e445b895e116a22cc4af08b10b0619e82c0858b0cf4162438786b20e1a1c1c35907050e161ac838488ab12bc22a4457895e115a1a3c339068d0d1619c8344892312b4248448d895a1232245c4ad0915123e256848e898f12ac26344c589561312265c4ab09950e2e1ac838aa0f3143480d432d83b60cb27dec4af1f793f4619e8fd0a0ef14142f946ff8faa1bfa132c20b04221494132470b8e16069a83ac0311fbd40b68168fdea0e713ac2f947818f461e02838c5890b5d41be105820d002613840f8506d8bbe3f7c835c74b0f9d41a60ed8348a0cf1bec3e7438b80be14ac1c540d581b203540114f8782e23e1a82cd06720b2243416a89f4a0b30bac82c506792a22a4416c89fca0cb072c3d281890e0f1d0438344bf894612fa831c5210aa116162c2858309e91f4e3ce87d50fa541866cb8d5d030235b282fc6850d1a19c21b3c34f006204b48168366a0bb0d6c2b584f4860b0cec1824075806e014c03a47238e7e1c8a82dc053042114a629485250d410c0e11e8302851707ac1454a2d84ea28b282cc93905a6254282bc513009214e403590558f6e1b863cb86e0a0a70d6428f8386a0a31484106430786760c1a827c33b0c920c1a826c1690339412e35185d90cc941260ec80b50201099e19f826694e70ce40ed8344911b29cc821488989fa14e2440c881111209cc446504784c641162c8858d09e911be220846ea08707a4041823aa08311942318af886971b041a5503f89fa0d9a81ec2c5042540ee1d583cf077d29ce7d586e494b32a5481d8a7314a20bbc52c4a7385aa0b74539503b952a24c449182d7124d40e60208136a06f1a3434186389bbf089c10c8dde9aff35fc10d8dc4a06b0cec2e285c906113e861a985611f4240ca1b2c02f06c940ce0f4808b04751c6e2e3843486d314042ae834f03d2020c017823b0e360da23a5c7970e9540c6287804303e140be28685f28df71e5c37d502d8e9a1bf639f86fca0571ad433a50298d82078c1a4432d865a409e35a8348a04b128c35683e70979408e0ef8348a0430d3c1b2c50106c93fae0418fea9f4f13fc7d3501fa0161abc350501d86b212c4257838a899b1b04266472f811608e2082c7d90e5d03fe08281ad01fd406e02081f0912b09bc13c8894899b12ac0f184cca033048420e501780560d9403390158db61d12809c02b004e37ea808c02b06c90a4e0118f9705260b12807c79b201b1f84381500b8c8a190c27a50098ac61652803c3390d760d2a802c33906950f6625880dd07b1400e325841309191e863d187a0a00300ec7d680229fff0cec32885830d41132625584c89ffb07c4021804108793fee0f1834a9ff3174c090829a9fef03440d0c1df01f9067e0cf81a903413f9e26f8fe70aed3fd628c804d06f1025604a84ed09d2092c0b680228db71f6c36d4ff381ee01e231dc5890b6518de31d86850c6d3fc635886709fdf05e409b4fed8cba15da7f5c02701ce027a7f4c6c70e850d861a783609fcf1eec3ec87a69fcb19742f04fe38b3e3f862ad85729fbf0d3c1b44fdd8aba15ca7edc65f0ae93f6601b80769faf1c443dd4fd586ca15dc7e6c7470f7f1f443df471b9f9a1c6a7e9c7bb0ae51b3e36787cd0bc13f46307814905893f3e072809e8eb71d6c7e6c7d90e851b363a386cd0f7e3f2e2d085729f93006c00a80769f8f006c00a8fc581ee01da7e1c50300620da27e0c5d10ca60a727dfc10b025d3ef6307814908b11be63e386f88f17069c3c587e10e153eee3ad87d90dc918a631186290d413ee61f88fb78b0e16ca7dac1ad0356099c34a82c69f671624133407f8c8e123203ec07f002601f27d8c4ab099915e6313862f0d4115d62bc84d10ae916de7d681368b6316c434385b69f5f156c2bb4fad822604440e143d98b260f6233cc33f04c919de33b86830cf13e963d78538800f001c0018fa48e3312c41ec46d78dae1c623abc7970ead1d3e3ec875a8d8f1b1c3a74fab8fb21c6a7d4c7510eb93e9e32f85768ef31b3c3bc47b1800e000428983768d971b2c3d847518d961d427d2c55b072d3e8e3af87d10eed3e861cb8f9f8da61c823b1c75b0fb21eea389c7db0e25098619f82608da71b4c3b14f9d8e261f6c38e47118fb21c4238fc7d10e3d3e6e35386ad0add3e660a1814700453e5e0a2814100450d2619c83489f2b1cd43f487dc9f27045414d4f9180e201cc0114a959f222a5449bc2e905a224da54acf91152a0b3c4ab4f9185c60b2c170893e9f1f04547c6c5c905353e2e0d581b303393e260d681b503390a46275829104253e1e345868304860c1a7c2c5a50b4e3c8a44cc27304fa22621b1c34f06c5) (q (ReplayFast.packedGroup 6 0x458634586990c65457e8ab8bff22ba0a94616515da2ae2ffc83c82a3177d456e01b91598a1a07c28abc33b067a0a6414b84e5002e07c28aac33d067e454e029820a8f4f0ccc31f87a6a2a34544535831114bd454618a831b154d453e8a7915115ba0f94468515187ce0f84465514f91a62b7c1f18af6883313ac1c3841908b9430e35b854b0b5d17462e890c2a29b18fc33346d58046035436a514b8bd217c482251498cf2099c120820309e9451e0658580a28b1a1434a85aea07f124c31e86a7039642cc18f903e8f3f0754062879f097d450e023802b00d640541b1514182ea194c24651098d4e442289fc0cd019e008a17bc15d0c7e0bda89ec327209d43c60f190f0a2771a9c24984bca2730ca41a4513783be401a89ac499031540060489000961f2c3c57e513387c22722898c61f0c363e0a897c96120822b9a896c14908b944ae2498908a253449c575846712b9449e230846312c9046e08f811b0385449600a801b00f5448e19d81690385448646a8afd07ca2b8288fc6bf1f7144760b583a3091d42ae46383e315912c464c0849312e50596855816500452c3e1f08ae091b7236c59388ed07c62c4246dc8db07ce0f9458748db91d20f8446d511b8b2603741ed50dda1ba3f7a2e6c1150b9a0a722aac8d507c62b822a9c55309c2155288cc0d90412099a7f9c40d08b104f62518463027a3fcc25f5117808e07ea880c5932201445609381c7031143ce8798188a22700d403b511182820b023cfc3c90ed31da43cf504d81820c94826510f818205960b281330331443608a8296a217052422d5109897640fe81f8664a20f0ca48144a3d818a030c51e510581aa099a1d2c3a5081a1a34246510386ba0d6c245510181ba099a1d2c40d091611641d28f98a1ff007409b50fd873a1a0c343848f21f706d438c50f9a00a43de342868721d543d61919028a1e71c1439c50f18d82132a877c27513291c0e24c87028dab08fc33c413986661cd436a82f702720a1c16250ed8d96137a874c1ff04c6098434a90e8a1d707fc13390e983760b1a873c299052e047480150e58a56017c1c450af864642ba871c23d2103037484050e19fbe437e04f86ef0e99437629c90db8d961d1286cc651048a0c1a86bc0351fca008a86ac1b50205434612190d0a16308c42d8463b8d7a18ea857d0b1047a0d240d481ad215d1f9634787e4a1a706b41a450d1851e008a0b3c16502ce3e4217cc15d05f1433e0b2816700450be618b82f8a04f077c81350cd82ca04cc0cd50cb8d0a1a3433a50c98dde1f12863c22d20f1431630386a08b0316041e450c38b9a1a82860c6bf069142fe3438266a17b1b4c38450bb80aa01da85cc569049542de3288306a16b0724859857f862e15fa859c4990d4e12f2858c23d0d061a1c18381b50fc942be3f2868f060d0be631f82f8a15b1cfc3d450ab817a04d40cc50a9858e2962853c6cb0f7942963599086816701cc05980fe8fd73e5c16345fd816602a4011457f8c7e057419984990d4e072c25187990f361cd480687ad05f20bdc0c4818b0cce19943f580830aba16f408485730f763eac082870f04720a2c2fe857f0f4d422e2be908aa14719340b682950611428606887e5847a19e2383c7070fc9427e0b1864105f142760689048a137014c10750998a42083a84bc57d079140960e59024a12b0e74849c1750ca6123a848c0b90201423e0688678a11b00dc0f85025a04a403c0c5508b818a0f22844c5050aa1421e0f083f90995421601b8ffaa107162433c50818b2619e283fc5070a3e154283ec03700f5411e3bc8748a07f1eb43cd434b86720d2a81dc74b0e11405e391870ca02301047fdc50903e13fce36a87989fdb076c8024fe5809e01440e146d18da21c220d3c1a70f513f56281906c9f6b1a9c7d0c499097522562c482628e771cec3d247ed8242174c14e47eb8cca13fc33347e986b640ea149c33d05251f9e1a78fd48fc30cfc82347df869e405a3edc4ff1fc91f6627f8fec8fab00ac81f47d181163e82181c33f06051f3613d88948f930d3c808472f8ac21cba3e3c6bf0b651e8e0d78fb48f2f1af47fd476b80663fca11bc1e9046d08ee0f4823a847307a411c439b86a60e6a25ec4a309790dce1a8837286f30d441bc41fb83ce07ea0fbc1e703ed07e60f381f883eb079c0fa41fd83ce07f21cbc353072d0a360f5828c8e8300c41b1440786aa101a1bac35106e90dde1a8837686f70d441bd440386aa100a205c355081510161aa84048907129424143c989520f22378c7410de11cee3a0873a834f1e8c0d347058f461c1239fc7a30ed5004639f80108e7b1cfc39e472d8e7e1cb2377c73f0ddd1b8e39f86e28da31e5c36847958f2e1e52376c7970dd91dee3cb877a8ed31f243b4477f8faa1dfa087c7e1021d1eb63f087de8e6f1f8439b47a78fd21e9a36ac7e90da91e263f487888ecf1fa43b347358fd21cd23d5c7c70f991e4e3e387928f0f1f1c3c347918fa21e423b7c7d10edd1d7e3e8875e8e531f4439446e98fa21ba23c2c7db0f091db63ed876c8e4f1f6c393470f8fb21c3a362c7d90d891dce3ec87728d031fac34047a98fda1a023d3c7e70d01137e3d484de8e1f1e9c26f470d8f5a137a384c7ab09bd069e38681a68de31c3c0d346d58e12069a087c6f1021d004636a80108da31b4400846c98d92) (ReplayFast.packedGroup 6 0x39464085a51a160eb46768b49810a027c37386db00d114ee34e868b20a206dc2d781bf035e462c07e82150a762d242ae855b171216845b14b89971245cc5ce4b63836e462c64080e501d22d445b183ad16b9320619e8339118a31d645b82cb115514ee34e868b20a216bc0df81af01fa06dc60d8cb519a22dd45da85130092039403486dd0dc61ba43dc853b0b4e34441d68cf318c7021404f453b867a0ce429d88c505ae22da5a4cb4917f531662898c3989f245ba5a4c1b72316085460d87c30f7a1bb43658c59169213e42d08b4d036e306c5ab8c3901ca45cc04f8085197d316627c8b970b422d36289853696931ef436587c30dda1eec7d581b7010608e404f84f9042a0cf419c85a104e2039454991770a6a0b4453848818a6e429c2b947cd81da1f323e8c1b7067e0cf48374693836e415c8aa905118361a7434580b904a616bc3498b5716a22d245a683b307620bd45b18b5d07861f42349c69318b20ecc3e680ed18c51a4e19d8693196a31d411385a105ea27ea349c69306761a2c1d986750f9a03b46888c811a0a168417a8663156d1f3619f8339044e220229ec1b723160d7c82881b7231a14f45b791771fbe1d1436591970a6e16845ba453d836e0cf419f91950f9a0d7c828918d0f921d14365919b067a0ce48ce918f0a7946760db8c1b0b4233428cdc7cd06be41448c687c90e8a1b2c3a686e3067e0ce4024851300d214dc8ccc275189709f451447cd836e0d7c828918d0f921d1c3df874d0dc61d0c7d58c1b199a1f34625804903d2466403480e501da2ebc68583af1a8633b42ae872f04ea15ca8ccc1b7232f0cf419f9195842a41ba48bc27504fa245a828c1b7067a0cfc1169050a32718b42a64c33986645cc64c503380563f7c80a8068a02f158480b9032a32308a4015874d0e8a1b8c365806b05ba22228c7c61114b1461660d8c930a2608548c685370b4232d23e6cc1b199a462c5b78049005606fc0d7833f067245cc6768d430ab63f7c3a687470dc61efc1278573175e03f43e69184a31b463465785011a85463627c84fd1969462e1159154a3131eac2ef5187809201aa8aed15d14d546160728068a30717cc8c0c42f0c7145fe27785f2a0af0cec19e833f0416083400e9056a2fb01248bdc14f00d545e6041809ea2ef306c19e833f0a22144c109805316ad45d63a587c8a2e70cec19f91718ad60264125516f8b4214da876d0ed0a7145a62b08396a0af13ac14f504388ce2c4a528c4fb055629427e2c379080e1de43aa4c2d88c62c8246ec46508ce237246fc8df10d6118c4744c2789f6185c82b4c258ea21b2260fc85b05ae217a528c5bd14a1306e19e833f182714ac02f8212980f055c0354c038a260dca5ffc59f0ae52efe02a83889707022c2b08398967f02140514aab80aa3f12528c6170bbd0b4e09690670bbd06de19d833d036e0b4c5288b83005e00b46038bbf221a2ffc152843118592946169833b067a094c6018aab177e44341508bfe85a706dc169869d037e1a2c0d78a5104622cfc01580270052301c5c18bbf076610b460981030b66309c60d85a501da055c4344a51984a1a74345833d0672410c61341b786761a743458339036e2efc6138a5118062aac60f916f184a16bc8b485a114e2299c05a830f135145be0db8bbf14a2300c55582d3046245bc59f5169836e2efc5288c031556309c34e868b067e0ce461285af22d145be19c834322db053c4934a51836e094c5288c1f9706309c169869d0d160cfc19c8c1f01ca2cfc1188c250b5e16848b5ca7104e2286260fcc2705a61a74345833d0672307c1188c25208716bc2d08a5714e20b544974c1f977e06fc0d78b3f01fa053c42c4a5194a22efa5fdc4f91f95294619d833d05460ac45284aab86760cf415982a714a330b45ff89ab8b920a620dbcc27155606dc616833d067644345ff86930d160ce45288c030ce60aa432f8a75135629a61878a6894a306dc6168aab067a0cec8868bff06720cc45288bfb054a195c27f855d0aee1f043d585bd0bc12aae613833d067644345ff81b714a22fec0bc8c2d0aba2aac1298b83183e020c3ec90c901452aae616869306761a2c60186730552197c17a8a6894a330b4349868b06720934613867318060aa432f834314e908de04180a2836f309c8b58431180e140481087430e8e3eac3df81b704a609345c18bfb0106157452841b798060cf419d910d17fe0ce40db8b83049e2fec17a855d046e410c60f8663155609cc2ba50438d261a2c33a41b798060cf419d910d17fe06dc60f49b18aba410a0dbc09d0d260cec34581af036e0cf40c38663033a19d44d889b7051226aa8b5cc270dde1d342189021180d45a62d08a71143209c44555167933a266c18889aaa2cb144c0248378a2bf144c444515d942a09cc53e515794a624a416a8a6a94a30cec19c85770146195c0bc833085a70b4c19e833f067245748ab8bff2062301c8b382d3067a0ce46169165177e457c018916914a216f41458733020a1bec3e5812d05de177a8b4d15705562ffa8b2cc2d06760cf48869165054a2ffa8b3d169185a140c8b3516985a60cf419f833922bb457452889eb04d6283a8b3d031180d457e19d833d020e042414b8bfe85a7457c19c916705a60b64493516792160b544f65165985a01040f88509184a45848b1c61914fd))) (q (ReplayFast.packedGroup 6 0x270a58dd06719e124ce026851906ed1dee2dd89331f7d065e6a586910d1212b40cb8cb30ef62c6c6988d3b083e348c1d88cf11a8e19c4820c47d0cba2bd258dc77b032e32cc6a586910d1212ac257904107662c6a820c6970d12117c318892b095641023bdc1971966352c495868909561a5c3bd8d310c6241046a5819719661dec69886892086462c6788691095612bc1d68b1b9a76343c6a38671096a197458d518b9a7624ac23e8d23084e054c5f6477b976606c40dc84ad083e10b469d8d2317da06640c1877b19e22a5623e89c48ef710b45f6841f1a461dec69d49d1895a12c41e1847d13a11dee8338c4d1a8e15743bd4197832e34c4543c689095612bc34b912a832f2a1c0188bed005e2ecc6a586890d2e117c318861b14fe0abc0cb918a950f352c54385bb0a063f7c3a487ab232a2a542f05195a32a0ba449551959a962a1c2dd85031fbe1d243d585db152b2a5469d518b854a462a543cd4b0a063f7c3a487ab0e86041449584af095a348c1ae901918d616f48ca8bed084634c469d8a87152a176a543cd4b12561a4434484ab095e11942338a870bb219c458d4a87895612bc54351958b7a140c15585df8212177c16e828aa08724ac34484ab095e1a5c2568d310c62410c6168b16a08712ac25784ad08ca410a8c6c75b2041461602a901ca307156c23e8392832f065c6455177895e12c465a46cf8d9e1d22837c4ef08392e465c8874c948b09cc5225067895a12c46a1c0990ad60eaa64cc5c905392c3e2d68c9888932c3c57c44478892111c1e383c5034d2c4602283848e831be4064c7490e81031e06380c90d892a5632e8d4692eb12bc2568cda9267419c2f0492b92ea24ac8378d4a92571a2434b89750c66352c69d84ab095a2a5458889330926176449549338d1206c449982e3200a256254ac97b125a17644bc4975952a350a480c90122ee25c424c8974a2ef125424b897a9a8734ec6a184ab095e12b4496892b092624cc2f6893108c211e46984a959a76461454a81bd0d121a5c2869177231a0b142e49182a31b2a5434486971f1e31ac1508c8b0652460452c4a958d1212ac0d88697095a46344808c8b04a62ecc0c18bed085e40e40208639003e008400e902f0526401454a51859a7646148c68c8b0d1206c41298bb3232a2fb40c185ed120e0b8c80288fca32b06f43448697085e40e431c81150656463e1628a58a31b0ab41508bed231733b463551858d221a2458a5177836206e4899c19904a6066a895c63308f141be34886890bae19c282bc46b20a31e143a24fa98dd21b7258ac32f0ce92c0e25584af095a12c45898b1507c22c0a6a1c4af12b93446029807a9a1709640fc4d05842a41e2679c117083933b608a903899b70d7480c4cd1895612bc666c61108f1330625784b1230e450c65fcb9b07162e1a65ac055070932be3298175060d250618e83171281327e2808880993344cc4e04901920244ac4814c938d6e18e2640d0db0a6d3166113916e989f1ae484348dd91ba237a61fc04d03f130e626d84088dd704bc37c86ea8ef71f643e087ab0b760ac43ed47338ef61cca619c6950b59306e15981811f7d2ed63238488975f039c0524397810a156c1cb4b9d8a2a445a5cbc7130d912e4637e812c9713183c8964b75848605c41804b6f830a0ab44d24b6383f20a0c394871496bb04342e0840896af0544035428d801a0a325a8c55d0aed2d163d587c0955700cc5554b3588fa10223a5c74b0f8615da46cc14f06cd22067ef87d19f9a15ca3a5c74b1f851f36023814f00c90a0612c82808f6318642ef46938aba1f6229ec08508fa0e6229dc0a3092e3eba0dfc5a70a6d06de2108638835f41440db853b0d2606bc5d7918b004e2dba0d7c1b7231614ec349853d036e306c0d78027172e144c1148c390f661efc5fd855d0ab62e220d7c1b70a761a4c5ba8b3518362d5c1af853d20a21a740df868b035e03f42d791970b4231643d987bf17f6156c5b146938a7a14ec82881b70fa21a4c015850116de45dc1278b45232e16842ae88808d271f4429e9051036e306c34e81bf0d1606bc3d8869307620ebc2658c9f07b616b4081914e8f6341440df81af195e0ecc08188d88d271f4429e9051036e306c34e81bf0d1606bc3e687b119261a4c5ab47cda0a21a740df868b035e32645ae8693876616b43498103173a1f323d8c53d0ab6144c3e8853b000e1a4c1d98b5109f2089c2d088808d2706fc0d78103173a1a4c1278c3e800f0f0c0038fa90f611f468c581b68a7b14ec0db918b0a7a1f425bacb750056009c5c84b7596a200bc59a47d1976a009c5ba453d800641440db8c1b0a7a0ecc1d88d1119e6350c66883c30f621d4c3af83970ac2093c627453d836e462c65a802b16e914ee29e853b0fa232d40db918b20a21a740df868b035e0ecc2d68d110206350c5ba85a701da32023e8c53b0fa214f405c8b9d8d3a1a2c82885af036e462c46c85a1173a32042ae855b18660ecc1d88cdb01da2d7246cd051195e23641d88cec973b06dc8c5869d0d1641442d78215183613e42d08c810ae61ef436591850766316466080ed16ad236634e81b7183606fc1c683dd0d1641442d78caf199a2dbc1d98d0b0b4a0f0c07688d88a771f4410a853d20a206dc60d869d037e1a2c0d7918b01fa16bc29d8caf199a2dbc6a18baf0092) (q (ReplayFast.packedGroup 6 0x10bc65947e7981a19e481e45f5869e15740f485f48b0315740f484f90b020d3c6a38bed1a3e16ec2fad03b06c916062ae81e909f2329425c8581195916664e78cd1188916061aa865d0a6316ec7f343338aba020c01784f90956128425684b10fce14c47ef865b0cb217d43a1874d0e8e3eac37787bf136208e411b917917fe15cc19984970932030c2cc8b0d215a1602622d067032e34ec30b8c45195234b46a3c34f0d263f341b24d3ba0ce065c69d8c45195234dc017855d0c2213e43f385310cae16e48174d3b8c3e065a298c55d03d213e41a78fdf0e861d1c38787bf0a6215ca5b1c4f9197a31540178fdf0aba1b324e7c1970d121a5c218842d0c62273c69b8d3b1a820eb40cb869b0d1212ac2d68d190b3e12d459349cf886210b404e81971a761a5c2188689085a18c43488671032e1a6c2d783ad038212ac0d884b10202236c684865d0b422cb20dfc19717e206fc27e84fb197210c46a741bf832e1ea4025906718a606fc000802f004e32e45bc83ad1a2a40c410a822b185603a42d3825916c506fe0cb804b0d361a244e78fdf19720eb42d683ad1a2a419c8188215037e1edc3768c53095612c48bc80e1229d34c610a9030837f1ea40df49cf8e8a1b2c5f887a9139e353c83c842f042a34d4597c61f0a71273e3a189cf1a4e0d548338c5303d21ea425684b10b761c3c2ab83ab003e1d3437780411fde08da4e7c0410f52109c2118c4d197210a469a84e509fa00bc7ef8d4f0e8a185c36585390fa308540f847a9895e12c428a851319e11e062ae8fab0e1e26c42e085bb05e6317458d8cbc8c2b2c8c309c4951651157e65c8c370a7715747e5444b822a04da200c3c312650e3e07290e086ef0d542d087d106c9012e04e8197036206e429d840117d22f640cc8d47087a2fe45f48bd109f600bc7ef87430e9e021404e81b10372066422f804b1a620e62025cbc309f600bc7ef87490f561d3437787430d8e02141a98b2f095e1284256847d08fe2f841ae9019178e07ac2de8f9b0c261854387855f071e1ea43c089cf089611340258376939f12ac25784b1160a12544e74bc3895e12c428a851317860e2c5ea4f9b8b7a176c24b80a29a8f2fe40cb868909561a5c6a38be50c62185c221c4431a97272c24a8af89a8f13ec20f8be10b76352c5ea85131a8d352e25784b1070614446a3c00f1a63156c5f84aeb895a12c41e18ada880314ec200892b1a62351c21684270d121a5c3188aeb095a346c23e8af29a8f100429d892b1a62109c0cb842d1a8e13ec30b8d1b0b76065c7cd8d230a2a352a7cdc5131a97003c2ad8d349a8f12ac2568d371a5211f457784af095a11845724d3b8c32187c69b4d31832e33ec6a38d3b0c2e34c26a3c6890d2e10b43184d3b95d634c62168ce695d712ac2578af9224e2baa58bc75b1fbd003e23e83530a7a1d8436987790e12003c20444b9895e12c428a8513096f302c1c58c96888712ac25784ad162e2c842318972878b12ac25784a1095a12c45708af915e62bac1e383c5097212dc240847f088a110c0d34d23895e12c460e838b198d33ce27e84d90a2a144c659802f095e12c47ef87490f56176c32e8cf198560e2c66a4cb3895e12c4618838b19b1313625784ad19e5100629d8197095e12b46758d41010a13ec5f68c4d080232b47ef87450d9632cc68f8423022e34b420e86171112139410a8ffc996733ac29d8085032e35046268401195a13ec7ef87450d961d343778cb30c2233ac042809d095612c41db8cf10b2e0ff4070809e99e32fb42994cb38a7633ac04281971a82313420083ff086631ae2558c2d895e11e2200c1971a8213ec3448697084e10b468f86311a5a185c5f68353095612bc25684b118d61104665838b22ee308c5b681e7008e088429c87af0f6e1b143708401185a01aa635c4af15d531365f68001000a00bc0138cad16da109c21691771a3e34b466585bb08823f125f6c4af096214542898bb398460e2c6654b73808a12bc25883848a772dcc5f48bd917e202140cb84f90ab62ecc5f0842517a200bc7ef87430e9a1d1c3a786ef0f7e14ea5d9c55b032e14f43a787bb0ab62fea5b9c43112552c6e2e48b03822a0a7229dc399010a14ea495c09d0779065e6358b0319662dcc5d9802f06c62dcc0cb8d3b17da2c0c6598bb3005e1d343778d4b014631340428b1a832f33c45818cb316e62ecc0178197125610a42178d231a7634c41b187430e9a1d243b986ef0f26028c24e800d08c61012635ccf1160632cc5b98bb3005e065c0bc8d4717da10a481c8d23022a31ac1b1904716b9351e5b98bb3030634ea678cd3b160632cc5b98bb3005e33c41b1874d0dde02140cb847d1a4610a45f68183014533c66788d3b16e62ecc8338c4d01062c0c659802f06c61d343778d470a02157405184970fcd352e5b98bb3160632cc0178183046d343e3a387bf0e921e4c687849d0936071c32d84469a1f07447cd8446999f12ac2578ae707c22ba2645c74906c52dce69d8b730e8e1efc5818cb304a6093c6458c4d1a8e198c2ae85010aed2dce5818cb306c214046a34b03832e24ac34d8689084a10ac2188d3b1a4634c45f6815116e645dc66784411a960ec41d98cf10b5a343c23e8b029a97065c2128d23085634c4495843117da05445b99177199e110469d84af036206e45d981990306) (ReplayFast.packedGroup 6 0xe2c27e8fdf0e861b1c0928025095612bc0d881b9095a1a7c5728ae706f21254022804913862d0c0cc80bd016e01da34fc52f0c260e2c27e8fdf0e9a1bf425784ad088230641ae90191802042434f86cd030a094c60246cd8212054c094469f824a12ac0d881b9170e06640c189c708c604a2309c031066514460008fde878b117c0928689095612bc0d881b90d2e12b42978c23078a30441d88b870332060c4e189c7138a11842498d4b139a17b431843c587162cc409284af036206e461183c5186214442128b87033230640c1844113850f1622f86890d2e14bc2eb86170c620f12288c3b1182212bc2568c23084a3064220847d15c912de5b6802922f90e2e1c584f90d3d0e2e28886cd0a5e0ccc0a7838b196614bc19986890d2e18cc30c82b112610e2e25b85110d9a14bc1998029004a12bc258842b1a4605443d4838b1996184c37a86cb2062085459747a98a221b342978333096e10ac69181510052308c30986f50db640c460685110d9a14bc1998151005212bc2588215162201aa30acccd20d912de25b834f0a221b343ea87450d9600943d446138c2a04a40c281830c261f9a3d4cc590d3f12bc2588cf0896f12bc25884b68c2b042c08487a90d3e174c30a47e7895e12c43f34511a2ee14423d4c4af095a041c085841d0d3d1446606851109c208ac84645118d121a5c2979185181a0ccc3c08cb30c6612e61589162804b14bc28885150a2612e436691850666145428984b90d9a00946068781056232ca3c0c22b22b512e625c845f0d121a5c297863902ae1e0230ac4af09621ea225cc52f0666144c28a8889196608a469189b1097200ac01284cf0a220ab40a784211fbe2fb434f874d02161bf437181290c2a060c63e8253198126c62898515111210ac6594889804a14bc158833290a71b6c37a47e798fa0e2c60247d1824a0cca012c52f004a0cca3d4cc5f07163002012c0250a26145469181530d2e14bc34486390f03187c4b240258a2a144c3c08975004a1b3403c80290d3e042c3d4469f895e12c460c838b198901e62978332804b1a2425584af0d2e14bc89587810d3e2f0c21584b912ea144c8bb8cc5004a042c28a851322ee2fb403c812f030a060c63e861384a6184a03cc4cf2059009601285150a2645dc60680530a5e0ccc115802d0c2602e403c47818a2a144c28881bd0d2e0b1434f8bc30f0230343e880290fce2d6a3e8c5150a261e0460681bd0d2e0b1428887d10fcf08ac82d47d18d3e2f0c28985150f02317c08486cd0f53053c2898515099e136446c812d09721bec21587cf0f6232ca3c0c5110c291b3625784b116b60e2c5a1469f885e14bc5434615895e12c41c14613895e12c465f45db83d2096439745999a062bac663458188fa2baa298c4ad0962024c1d544438962349c67f8ce3198a167c1e18ade8667012c0cb86910d1212bc0dc84b10666110c32b86710cea41e41268253042a44f45c58bb91636157427c85a1171e15c43dd87bd0e221b2c2988b87071608ac5cd8b390a263162298c51504b20adc0fb44438666012c2218689036214c428690050b021a2434b91808b0306f434b85f30b92463a298c531177a353c6a0866304a63242298c5310cba19845dc8253191d14c65d68d3f0cbe094c64444438666012c0cb869b0d221a240d881b90b5e14c42218bad1a7e094c12785a1069232241838ad5156e0c3454645318d36070434481b1095a2c8c2d08bb904a6093c1a48679148a2b3a221c4af095a110c2d085a717721ea468a8253049e0ebc6478c5319ee0ddc0f4835306ba40642138c4d18da32e42dc82f509fa405a221c689095606c4221913915aa25fc1708a8c8887184c4ee437799ee11f469343698c2a2772199cbe917e2012c5c081970d361a440e086890362094c12780b9179a19d433c85af0692198c2d08ad5149609c447741bf88fa2c92025c36906662f940259067178a06fc0cb8be90aba2f0c27c844317f210842158be106ee2f42221c55d03d2351c32e8bd1083e2f841aa853086670da404e81970d1212ac0d881b90d2e117c1998bf90c62185c5f4819908850cce1b4850d037e012c8338bc5032e2f0c27c838d095e12b45f4858117c2171c20e8425002e2f4401783330fa243722c0c1bf06d22fa422f804b032e1a6c34484ab07fe10d41d685ad17ba167c25a8af686d306fc1b4804a89bb436c4444369939e065c833859906d230dc0178c4909f212bc2588fdf0e921d143d586cb09ba157c62a9079042a43748af851518760e2c5fe455f8cba176a26ecc37005e13e426c85b921ba313410a8c4320f216ec5b143698b32273c0cb84f920ce07a41b484dd09b216e4626858116c641e410a855f194a1e047d2455f89b213e401790dc86d30da42cc89cf032e13e434886890d2e157c33886310d3e17d46798bec8d3f15740f484f9097232b465e865d10a63f9a2afc55d03d213e483c82150d3e31342af855d09f200bc3668fde8d3f08542ae81e909f2419c34f869b038206f434b84ad096213ac27785c70b920eac00d901d0abe26c428a85130fcd26c61a7855d03d213e426f86cb1111157e65284b906aa43b21b4c1e9139e065c27c9067084616044d88369194a0d543c087bb0abd0da60cb89cf084616044d884f90bea16e42178d290b820da463982f3160526c60cb85150a26)))) (q (q (ReplayFast.packedGroup 6 0xb544b14cff82da3e4267bccf719fe2164168885a99ff0b74174889c99ef22e453f82cf10d533ce6798a7f14ae0b744974cf399e60ba4168893c99e72a94167897c99e325541748ad299bf014422e4cd18cae1782667c05f041d330680a806e997f258c57e846715ed32ce02e84530711324617e829c991f168479a4c819902169c2d28e6c9903396c2d08e5898db17e409d81a698b31aac0e88467097d315639f87d698a71b843904c459f3a07e23abc7170eae3fd2621c1bb01f930e682a8068986f11dc1fe4c1d83be401260dc6191ef5305e0239032814b089c6bf40a1814a000c0504c1180aa414a606cfe90f91301680a87c88fa71f4c25f4c0183b202dc07e4bff9d4a08646e34bfd81a209825f6cbed05c60b844be4bed94fe0bbc4974bcd835206d407e4bc380aa0e1a5dec02f177332047ef4baf87a21b325d2c5150a6d2e76097800d01452e2e0ec80fc970f04240444b6389fa437246cc4fd11b11fa68229148827b074409e47b18ac61fa2149c4f3052513ee27d87b08abf13fc2af45f58a0217d23e6c21d0f992cd60138bae966713e462c479f87c61e7a598c1cb22691c0e18a8702965f14041b04531839614c2155c49505552c8e27e9074962300b460d4b0f805e3f7a583c4f91fc52576117895c95d71afc802465b828a196a299c60f0a652ade1108b9c85ef0c5c17b4a95839642ca1b2c34f06c91cbe0f4872e8f2f0ce43cb444787de111a543c1a9036a0402522c4fd0f91273e041855d0471270e2818fde9363183c885495d8a0a18b483149318a3614743504889897a1da41e547f995de233c1f18ada8fcf05ac24647d583ba131a3d4c03900ed1e2e34a868f0baa161220bc64b082d1be602e83848deb06cc0d58198882f05ac20b848c883300740a184188dbf158c1d546cd8a460e1a34fc0590385196e10282c68b7f16fc07680e91ab116fe6d580e51c0516760ec80cf0385166628a81f88b1708c4842456f8ba20a7229cc4b101a6070a299d12d0292108422d4531892a12ea25bc7910eed128619590268907162c27a4447873a111687e84cb035206b4247868f0e31110e0f186c109910f16343868f0ce10e46357863086f30fcc06981df21210aae0af82aa86e3072c0c442ab8396062a044c5bd0515019e25584ad15de271424c8af4809706c40dc852f0112019c21282ab06e22ea468d804b024a0664297804b1a5a060c2568379075a2a5467343798a5e0f14681437180ce10941b88d1f07161104297833306e2003c3c084af16da05444ae437187160aac0338371088212bc0d881b906f2270c218819886f3110425584af095a2b9424a8ae686e30aac03384250a5e2e940258153055606c40dc852f00ce10945d2804b024a06640c188fe8557019c212838b05560ec434d8689095e12c429783b30b5a0dc46848d1f19d634fc2cf83c308822c1a1b8c3710d361a2429785ad06de12bc2588443088211f456c8ccf19bd0dc625784ad06e2110457243718d361a2429785ad095612b46938cff0b3e12d458f42ab8112019c69683b119ce109468d847d07160dbc1d88ce7076616620bec10b1669019e29780670665031e25784ad00f3171c20e406782fa02240338153029e2da2033c089071614bc03c84fd00623f7c3a686e30dfa1d0c34484ab095e1a5c25684b112ba257c4ad89610ff20dc41558067018e042c68d8639224d031e1b883510252031c36281cb02be0e441bc8b69044e461a1bcc4a1088a1104599878b0905019e25589610962256c256895f095e25740188fdf0e9a1b8c37e85d70b8e10746968b6d020e449c0338367025217b41f1903f12cd0aae09284af095a125421a81290b8e041c20e4079811212ac25784ad195201e40be8b5502a225744af8961224e17b44b38493195905f63c0800e817b17242f94089885614bc19980bd01121084007838b194a042c3c08b550052053c8be86df0df204a409682ad18f2094c5ca8183195902f6044800f1a621e041138b548113089405e8089071613f400780250a5e0ccc3c0803102163f7c3a687450dfa1b8c365917d0a722ce425b818302520ba409740bd811210845d2852f009600b41c584fd1fbe1d34371800f02fa08a405e417d805a45f405ec78116cd0226044838b09fa003c297833300623f7c3a686e3007a14343c081f1042a45f45bc4089844a13f4012852f066600c47ef87450d9645ba007c52f0666308c00782ab024a10ec1c5800f181614bc30984fd1fbe1d1c3df874d0dfa1d0c3b9874f055630641bc8b31094202f4608847d080a102426d85bf07320e4c0448c2b1a1e04a40be84470b3a196c2b740bd85563064007852f1816184c27e8fdf0e861d3c3b9874d0dde02f43a387bf0e8a1b2c01283af0a62305c615855709c613bc2cf856f0a66185632b86110be502f61bc8b870306160405e8c108b0311f461c853c817b419c11b8bfc801f0aac60c80bd183a00942158c31184613ec2dd858107662e1c1d68c111856156c0074581855630646118125071606c40dc852f182e160460883b1170e06640c183c58d361a2425584b1161e271a155c0bd183a14bc20f8c0b09fa184c20f8c0b095e12b41ae9019180212ac2108c31055616f430a40bd8a5e02f460583c5066502f62978333017a308a1bcc4af095a042c0848c1919b6300205ec52f0c26) (q (ReplayFast.packedGroup 6 0x29bc1388a16947703140618a3aa033406487085849a9f094c8144a9787de43c2530cc1f04e2292a40fc1c7024e353a40ec81f103a15fc530481594ea0b4454b4813931a205440990b5142146f61f3896294432c6450e493d927a09f4510494d8e0625344dec323068d26564de827113292b5e526827115ad46ee16e8a52922b285c13a8a8a8e0f1aac47a8905129625fc0ae84990c7e1c1c59848f584ea0f9c47a89150e0624828d9c91104ea24ba8ccc2751445237e22f8fbd11bd315662a91b312a93966177827105c6244262ad19f152729ac1748950943b287454988c705d2217a549c2e105c621aa50eca7f11420bbc42c493d943a2a4a476c93d11d926ee62a8620931f26ec13a898e983f2b5413a8a2e916f013472c48af806601da449c8af112622da45cc8b9183e0bbc16e88ae9173231c43582d51171287613a8a1ca0570cac815431986320c6c18e886e863321fc18c88aca2d7205c6f2c271107d28861388a20912709cc4494c4b98962242509d16b04fa09d45094c4b915609cc4504b27948e09d45934ad395fa28de13a8a3694932c6446a4a419482292413a91ba949329046258a3494832c64476c8c111da234a46fc8dd11be376c2308864945b254c138891a92fb291c1388ad092ab255c138891e927b46648de48ed84e6225a44cc8ed11322b4c1388a489133226451648ed948223b248ec93d04ea244a48bc97d123e09d44354857923a245c42f827310ad22ce2fb88b2923b255443482711239376e48d897704ea219a6c2c86112c609d448c4a419132231a51fc463148111962338465147d35e66ed80e51b0a09646bc4ddb9bb609646f251c381320ef28e0d005237f06ac16351bd946a46ee1388ac0a3732c9c596849913b546de47488f1093221f28dad1b305d20bbc53551b394fe0b8456151ab8dda027a8cec5470b61465647e82d711f1353e14490749633353c58c90430b5242c2894cc1d14b1442e88589609f8b1a7434d81191f892c663438c1d163143e6121809a99ff05c467f4cf183c2034c1fa810096332c646784b1d84560b1a58cd12916320ba48ae4b19a1f22b0a4b7cb1d163225bc4bb4b1988ce119458c496f88c225ba8becf090b423c1a554d17d14e22aa418989baa317033c0304c178a02305a89acced064a2c0a897c513166543e687c912e9d1301240238e88a013104422c4d4f9a9e465a75fc1d70396074447e4d4f81721a1c60e8d4e94f32a0453d849314f1353e1f98c43179a0fec80491ab06ae46546a7869d0d1e1a6c1d6848f1d7e0764600859d019a059275fd0f3231617cc3478695233a116c89a85950aca0954198830919da336c21b4e959d7e096474a500981720fcc1fd9008a32b465c1f99194a36326c44db51ab8a0e41b28cac4a11a9e0fec34786870d2a465433891ad017246ac6218425086211644db8cf11b7641940a79128a35f148c1c151ad83c213228d5c0b9201146a63f68434988706ac62151a7819e0514030512f94fe0b84897897ca31713848c54d4f9a9e465a678d15d19e243e457e4d4f87f2353a897c95704e6247a894c95104e624626a7c0b91a9d43e617782e3125e09cc48850db8d1e1a1c2f486729a9f11e40f78d4f01fe1a5406983d101fa06ac22e90f906ba120a6a7c3fb03da11e434a90db2252353c06680fd0356117420f9009877a44d48044d4f88f21a547cc845d083e10346a7512987f607bc836919c936f44a489742938cb60a4a186c30d06320c6c4db51a5824e41d28d1c5151d114686370872aa33f0bbc1718928a33b1b3402f8232a29b2afc8a68af6a33711845185197817203fa1fdc0b907f5465634e868f0d361a1c498906d2317138c2ca4aa38bf22a8a559c15f02ba2aca8c2c319139946062809032a2fb45f44d4830f14cd45f618c830d1369436e27690da932f45f413983190636265a8bec319063627728b1c309066145361398a32a2931724817408f811e02340e142fd823a0bf414b513980b20e1a226c3ff0899106e20d848ca26b146c2928232a1ab06a486a50dd83564372896cf952299449e16e8a0ea2170f844ad50f9881e1172879c4eb09de1652383c707209543b616282c3028a083a870c5e9078943760dd810087f70fec07f50db89e21652859c387171142b60ec80d3016e0fcc080509188260e742445085807604da83ac2f7062e0574879506d8a361532241c58f0905419673185a11cc1078e0f190068f4711cc207814788b211540a383868ba70d742e984f48c8343e40ff87a2890b19040b18484a0ab037c0e1504387f616c281ec63d02be199481dc7070311407680e8478a04f107c22e501d881a2e2280cc5f10789405e0ae863f02710636093818ca01f119c35584be9ffb0fdc2d842c982920b221b8c127063e2a5424c879d0f361bfc8068159034a0dc20c6c31f03193fbe83284bc9fcf01541eb4fe38352123261ccc391699052e7d6814a9f97119c5614dbb9b7616846de4fc5823a070a7d2c40d08f13e6e21f84789cdb096461f8f9d0e5d396628c837a9c631ebc3888c3e9b8f03b44694dab82920b1a61fc519187d324608e8c909ab307841fc81009a9f1b7c1de4d4b9c621684717418d89322a54807818c9a771a9c3814d23870e03641304b1d964e25f42318b1c950b2a1445583e315151d5e28c804d0eae07e2687cac1153a) (ReplayFast.packedGroup 6 0x181c27a4fc5807242ea7ddc65d0ae9000e25484a500052c2625484a709462c245828fb18d72131258bc02f162e312a7d0c4a9094a022c2b0839a9f2b0ac427d4b2998aa2ca466f47b58f0e1ed2572c4a5094e2b9275fc4a9094e2b6272cc74906c1000e3a986c70ebe1d0c1ca80031fbd312e25484a51895376e5d18b7f08462e9a6d5cfdf208e356625284a70b76100a25bc4a5094e16ec66f84b70805337e25284a319bd333e25284a70b76333c8104cdf8cba126a667d047080533063b98782811b0234049871898ab12a4252855b07251dc603486e30ee1300e25484a71805312e04283949873411c5964c259f462cb260fc18309392cb625284a702161012594c74f0f192c9e2548b1f89462b720b0c04906e9021e7d58087047605843624b198d6a0d1a56bc55b07312b2e013806895931454023874323221c4488b44bd8d5a12f255ad08d09c2426a541c3e707ca2a0a559c33d0c0a1a82532c05f14c92ac62a2853f09e92a8e301863294cb14ac1c345cf8c16116a2e5c5cf0b961a82531c3f70b652986829851f2272017c7d94a499f2a1992520c3f70b6928f62e285c30d4128ee32590908e6716f408680890e66101a516c6010bfe13d2513cc631f760e5a510c6af0ce101be2ba90c9014101b6037800100d9285e29386a0941f24c42a649dd9426312a4edd0e504ce164c8d749b587de446a4d0c02301aa014c133499b86b60d5c1de4079887a01e421a499789d644e202cc38900b21c624cac32f0ced263e060819e931b1a3c34185b292ff151429f900a92fb15042a3900a8097012c0cb497b8d723ec2098c6b70b6904ae09880050255255628f854e929b01242d084f9044e30e24a5caeb035a3eca48bc359122d252658f8b29092e275a3e6c0290f9910663038418928f00ac4e149458c1e36aa49dc52b199d24d6327911c874b440c1d2492d80aa337a492c45d08f1245e29184f4922b07842654905802e007403d490380aa1b3240cc819120628d41358ac0920709bc13c8a2891eb06cc24648df9fbe232624d88ad8f221d1a44fc9fd14120bbc4864889a216258a42ec08b22d11c868d587208da3013436848238f5620762dd85e09033279c4fe8273140d204e27c85011e711fd63e4802b19811fce6128ff48ed31da48a347dda04e11e239bcabf0e6e2b023d3c5f715451cee22d89b68e6f0f8455c470788ce2afa381c41108f1048609084388d4718fc0ae857a8ccf1a3c0b68fc5061115ee81d86668aab02e46ac43cb822e17521e4ca950e760be21b7c36f132e0c7c4c7436f94c209f460f40c381861a1c7f6836e81871a3c061902b0e0e030c510916b2031030e38380c30f2e0dbe62a8a20866f232418f88a081871c1c2c38b190d0e208c061836f12f2219c481896b123628ec0e484a9066e26f4496897b12060c7c34786870af61a544a4815d0c7e0f2449d9005027206a40d587dd058a412c3f6848d12010f2631f86a30bf20a24340873705ed0dbe0618af903130ba453d40c390461c1c2c380c321c2259c0c4836f07c6256a1b7c5870b2e23fc35386870d1e15ec34a8a950f321d9c1b785d90e0640fc1e580c507920e341688347200a0c8c0d481ab128e24d416287ed09210f2e34389bd12890dbe54a86870fe61fd42bf89bd1249062635386870e0e161c58c8a7f0aaa253448340c390461c1c2c3885d0312222406183e3027b0ba453b40c38e0e161c09e82e903a2403c3cc87670d56128c2bd898d1342030c1e5836f0f4e0b744cc47a78d0e15ec34a8347200a0c8c0d5899b058a1e9c3f685f71712268a09ec2e903a2403c3cc87670e6a119c35586870e0e161c2cb868f0af61a5416e8347200a0c8c0d481ab10260cdc061881d0f3e0f2c1c6835306de206416282870fda0bdc5c4849114c629940af813c903320642bf8a4e911306240c6c2e91501062642e88230e0e161c58c8b010aaa29fc4e58127063e126435381d10d0e1a540c68703152a03943cd8371201a0d1c802845f08c6062419181ab15623fcc559485d90462c6452488d710ea1c1c0e884a30d0e161c58c86951f421e6467b82e9068e2244452830b0646032c80b889e90472c6450e8823145a2c6450e882312fa0ba450b482396321c1c2c38a1d0af6208c8da8e5912a1215602681fa90473afc53f8955132a2b5c51e86a709320b8456490ab031a2224072836f14b20dc422f846313622b2a383c6870e0e3fb4520470796321a3c3438695141e29041a3900506960c2c191832b038a06a40d582c5050e1fb442a8823122e46cc6ed86ab0e0e23d4074890512961c0c4bf4823904621744568275135227744da89d70bb218fc2339109092612344e948ad85d2263242ed0ef13b5208e42e88ad05d22a345458a67104620942bf8fa0915b09d41748a1b122a4694508485d94fe2c9c093885d156a46e4596485d84ea1ab41f38a270e06293242ac8df115a245c42a885910ba21b46ed85d90c7e126488448ad915a21f4174886e915b4664174889f115a22a48d2c2f70e763e828ccca7f117e23c48db91a49f431a8c2338fa0941f2c6448eccf72332283c8d982d11239283e16e8cf304ea0ba450751c984ea28528ccc917238e466455251c7859e29fa8dcd1b920e944b689682f8a38b06ac26450e19632218249ec2751465224e49e8892937f0c4c18a89be942f))) (q (q (ReplayFast.packedGroup 6 0xb44403880b220606a4803484f892e1264425882d1042440c16881a9200e213a8c8c5f3087545fe70b80e51b852ed61ad835d17690d662c9835906b603741ee517d846241e28bdc58707a945ae1ef83b4a2d338e4720847d1c79459e64c87ed023a01fa7e5c605058a06ac80345b589c213ac29f85b494d33f2c4a849b3863a26ca186c9b3061a29a289cc5a5079144b61fe83b68d9b4404366826688cf29ec2338928a23b09bc44b510b93fa09c44f34bbf977e0b1a87cca0704ea279a5dfc5270c1e2efa86fc17121f143164c48d3b13f142460e584951fdd41f635785ed0c65415602a907c92f707844bd408f811e4152844c6830ba940b6353849922594066271917ea01306b434386789f0b180c8044f418d2a1a1c31c4d41865229ca647cd410b4e323a6a0cf330b4a3d0260dcc1b1eed34fe1f38d3a9a5b1aec3f94d1f83c20402511c2cf144516667c2917c847309642ae8599001208e22edc5db1d5d342612c823899d70d9401790de9997096450c4c0789de301a656c4fd0a2a2ee2619c58901851d063a0812c851b1a14619423b85ea0a3411d496d87c625b2644c0d104cd04ae816812a8593183c16444dd89ba2912634c2450ca20c22603c2410fc10b5e023821d180d0a0e38e872705050a0610d85a10a2a13e45d682590e3a1c4c365872703ee14d416b82809893009c8854c4584ae273a611c3cd14c9304627584e50a992fa601a8053045e01ea385c10f0e15158612c856097670f341c349bf83fe099a0c5c15d062e062a38dc71b0be526ce8b3830d137e26ca5d6c259139d2e5e25790c496e715448384b6d89d613942a84b19881a450214fc5d1053d298e35e8a62955334ec53f46f183b64062169c5bb02160b4a0b7c16f082a122a09dc33502761bc2509c6bf068d24ae1958b18912729944d847f38c0a18e2386c54b0b6115262a1854909e9052e0a581c28d9313a4271854c8b6b16142d74561972e07e226fc3cd1821028e016818101450e2e00f8015026d074e3169088839f073c0e98866802300441c581970b4e1a6c34483df0b6a1f4434881b10372137c127825319120c1c1a4819b1551137e008838b0d361a241ef85b5038212ac0d884b10202453a1c5c4df071600441ef83be89bf34fc008838b195a14042d284df0e8e1efc1278fdd1891137e1c58cad0a021f24386438b80220f7c34d81c10d1212ac0d884b109be0ec4080838a89bf33ac69f9109199600441e183df0d361a2425885b30b4a2b7a1c5c5b3229d00466848011195a0e2c0cb84fd066600c47ef87470f7e1d34377874309be33ac3648bad049e312404585608d930044656838b032e13f419980311fbe1d0c3a686ef0e8e1efc26f892a8ac30044656838b066600c46228197004a13f41a781e90ac21b143878b732122332c6a0804d0095137e7d58011195a0e2c1998031032e13f483383af18922eb469f89cf22f209d47ee438f83d2020c362438b9a7e0e2c6758011195a162c5b6802b0a1214042ad87c90e9a1d1c37187bf071e2fa426f81f1007a0ef226fcbb3042a45ea1c7c5010b162db40158bb30a121a6c0e081bd0d1206c434b901b042a08b42b9903300d6099c16390050b2e038450982cf11250e2e0088cad0b162db40159067075e31245d68d3f010614041c7401187660eb45d68ceb1a7e0d4c042855b0022065c1c580270e190e2e8848ccb09be3504212842b0862347c6968be9188a0e2c3648c2289bf442466584ff21221b2461181e70a321b4426f8c450ea22fa421684271a5a347c2208ff48e1b162c5b646c9845a40c2008cd3f075a33ac2ad83b3175a02141a9852f004a13e41998c45005a00445b6917719961b246a090910da2308c11590308da3079c36846c9a2ee332c2978333188a1094215804b1a3e34b41c5c1e7009a11043f9401187662eb42978333005a311469f84f9004a0eb4675855b010a0d4c25784ad09622ecc88e8ccb0716079c1c183850d920044275801d0e261c3420e8ab71a3e0ad42e0829b18d144761d98bad0a5e0ccc0168d3f221703944a65109895e12c436050fda1be1f225d9c4af0962011c0248bb2a18311048b24c458216042462250918b7a16ec622cc6912ea347a1c8c5ed07212c266228238958f1afc2d749718932072c884496983564012266c5ef0bce13d2222c4cd088a25c2360c51f0705133636084a9094a2b6c1ef897112d206a4848840d099925a61ef84c712e113361ef8971099a1b0425484a7158e25a41778b08a123123434184c482e705cc848501986524302579c8ad09392b96363837292e32c9c360c3df15ca43f457284a515e625c4360895f05de2af24b8c4a3094a2bcc80c8970a093077c1a24af395e6409a75fc1e1098d2bce57286b9094a2bca572cae5204e41241ef839d081a3afa824cae520910ea632584f50752123a572c3df15ca11c42624ae5888e2b9287dc39d076943be2e285c70fcd43860ba8653060942ae3dd8fdca1373e8c625509182de008a825c3a30911412625384a315cd40fe35984c49d7f1224245868f21f511162388ae5207e0f7c22284711d7d192e325864f09e9411e2c38718a07f129c254903f073a2b6423884a9094640fc1ce8adca07f2b942389026a077140c587502b81a60f6a6d5c5031b55409e25284a315dd40661748a88a02f034c824500f8a3a) (ReplayFast.packedGroup 6 0x6c47f78689200a1a5c12482c7189a296431a854b095e12b483c903103e2005c03c4fef8492070434d82670d1206c4802858b11da07040d880b901f9019e0338fcd816e23b2124c22d0a423134344869720c618d4266824903e13f067e082e505be25427e0c90d05c227f2124c69b038206f42578697095a004c00b836d0422083c03c82c50cf2092458d4c4d8a0a31327ccc035026d3136272850718993e5e5be865d16f13e46290854e95db2bec57689669f0b12d44684de5a0de0eaa6a7c1990ce2019a673c06b10a604a2671c031025521fe2d08cb880cf12ac25687fb00ce125424989cc888312ac257887f0786339c67184b508822b9a43fc4ab095a12c456e8adb096a343243cc5e109b63e9a43bc87f10ee124c43c4aed88c62bb268bc6fd0f892e467e180311721068605c81a097cb2da40a78be49a27065c025885590aa2912686cce708fa346a626c43d189a10ca598c695218525062f6905e91f746742c285b28623250447d831111f908ee2de84ff0cbe15742f087cb1f56041411d42d38562053c16946cf8a06197436790208c0f181c0a184569513269c24b8a8894c71c14598469f8dca08da33dc3f70cf6298a02ec05d0d3d2dce5b981989a0f076405b8d0198da066206dc0db0045181e22a89b10c0e0a6a67fc001001604b2141c283139d33f6290851f00c2008a66ec5af19871a543438632998311c426481ab1fe52d5e197819e942f17242868c990532005c0ff81f08b6b00a45ab45238a46285a00cc0190b69328600c9104980f0064603454980321522266c01909990ea600c83a88c9700643254c838032403a0b9c01902e5268600c89a098db0064867497d803225f24bfc01912fd28b600c8a2c8fd700643f54c418032434260ac01919fd059e00c816689070064241478b80321e2a602c01922951b5600c86d497b7006489f47e980321fa20b2c01902c92ed600c9000974300648224b738032435a2fec0190bf9161600c85848fc300643f04b658032407a564c01920152ad600c8f96956300647cc49bf80323e42011c019004513d600c84f48c5300643148569099926f626d87d893671a4c5a2855e933701fc19847df8a021f7a186c341061925a6017836290ab087456448298c8e19c23d1c5ff0f45103e2078828901b1ae440641d788e63e120e7c1d7039d21461158ab4888b11145ed484f888a3282426c44516c9212e2228d0c909311146834847888a305241fc445188120ee2228ba0907311146894837888a337241ac44519f920ce2228d16905f1114661482d888a340206ac01901a90cd619a8c6c8d470c5c351482b83963fba1b8c1cb06e10a4e30482928f4713ac3d1482989d642ca413c4451905208e16182c10d0a06ac1a4481b8d0e434a40bc2610d0e06b4802480d88ee131233dc70d186519ae16182c10d0a25a2334c66b0cf619a2402c521045e416a315c44f21c91896312862b0d41200e05c80748ff72bec4e3849715dd18c634a86870c611806300852c8fdf00643268651156117be6f68f05030638ea2f3c0190bce17bc3f444f38d6e41c200cc0190ff500861fc91968033200c00c9137103620fa00cc84f100a200c27980210fde006416a882b03fe208a3f7c80d0fde205a368c51902161b423f7c805100613cc010829d0fde3f2c6f247ef900a200c2798021053a1fbc7e582e1107d208e14e8734901b20344154805900a206e170881a9043181416348118d4e12ea406c2cf10352016401883f0d7626f21a6c02b0699200e40188468a631aac298480390360ba43fd480185ca0bc453f47ff81a226fa3fec49503961a9c81e47f788de110408685c11982101a3f8d05106c51cfe39f90968e6b1814161470190461f020b4c169060119565a690a71fb9102e25384a5081513c635d9022861b26cc18644ed9f821222273c6bb068d0d7628087c886b73fa47ef43598a020d5e2b98fcd0f910d36602806a85ef1a3434186348557146442a415b8c661a34339401985ee056c155883f03be401c27984e70be60064010813706ae0d7421d42f782b6128441f42ab9a8220fa0e4c1db200d062e195902882b71fc441f815b0de20d64194902906ae0d6c060912c82b720fc4cd809d100a056c15582f703160d640e483fd06ae0d6c1da41c98392212419583138bda19da0c5d103215e0cfc27984f106ae0d7432b8655100600440c585890d7e41c40e486290af210ca17bc82704a240b20e4c4e709da1afc5b9418b83920bdc0c5880d04f620e217bd00d0f362a54408827b10990aae6a7899a82b713cc01084e706ae0d740ad902903c60cac842919082b719040e490af013a0d6488182f7062620cc41480c502b624ac41d415b89462a543cd87a5201a056c18588270fee20d40af813a82b72cc4155815a8627440c320831312561ffc417431382ba0d344008317152a0f2469d902503d215fa17bc641039242bc04e8837105a0c4c428880103161c0439a82f705122082189c02106b60d745da832b210a208442587fd024e0c4c8b4510386ae0d6c8b5502d86b60d748818489036a1a3c33c484f89ce00640f8482786b60d74881848903521a0c1a4480b862e40b20adc83502b6440a404c1ad2105201e54a8d3b0afd1ffe41382cf0ffd200e40184970932212a401c8090926201a400c641109e202440088030926)) (q (ReplayFast.packedGroup 6 0x25c202ec3f71019003e007805c8a47003c2914529801e2dca27dc00f0c5112e60078624811f003c047414b801e052a258c00f0af10a7e007829e895f003c2b744ad801e283a255c00f0b95118e0078a3c8883003c55943ff801e16721f4c00f12610dde00785d086cf003c8914349801e2ed208dc00f02350cce0078fe48517003c2944249801e2d9210fc00f1ffd070e00785b68383003c7d641bd801e1a820dcc00f038506de516863483630f0c024877107d1066e007805d070d065e00785650c51042616e82aa820b13ac272854e818f057c848408b9576118c4a8408990a604b203cc35303ce022c2b04067846640c2012c86710ca11844354011802643fa007c01100f21f440338079032e0ccc0a98025011225d4063843d1a6e2f94633836d056204242de8f950f96041414582b7001e08ac68840c7895601e434b8689004a18cc616402580ce009416782d5018e12ac2578479095606c425685ed200e012e5368a6f092629d2012c0c708561a5c0de8079009607cc1638197043e019c199814f0d361a2425584af036200945918479200e16bc43f8d0e804b01e40258197004a12bc25887430e8e1c443df82ab03f601140cd838516b5066e03c804b03e6065c34d84ab095e1a5c8bb84790a5a13342ab8bfb19a9031e03c80670d121a5c31c81bd009607cc16380c7059e04a61748a9e818f29fc34b81bd00f2012c0f982c72376019e0db80790d1212ac2578697018e019c5aa8129085644aa094c0790d1212ac25786970c7226dc5b4406780f21f441998067030606e40d8809d033223fa033c06700f21a2425584af0d2e04a48bb8425085618e44db8ba9198e0ecc1d884411a0504a603c83330fa2031c34481b103722e541298349033631e4156818506862672033c0790666031c0cb86890d2e18cc03384b91979019e03c87d10d221a240d881b91a9e01e434d869103821a240d88803076616b4338900504ce019a083c2b114fd031e03c861300f20d7c34484ab095e1a5c3e880c70096041a063c0790fa20d7c34484ab095e1a5c0f980c7020f18cc23c843c818f1a5c0de82c700f20ccc0cb84fd1fbe1d3437e80c702f2060c0c281070492315c1298b8e820f143434b81bd058e01e434d84ab095e06e425684b10b920a6c14c801d070a14b427a8245227a2402063c129020e042408580c71f1a3192124c0790666065c27e810905460d9a0dbc079066601e43448697024a09241bb83ff036e18ca1ffc12504920ddc4ba802900f2065c25584af08f226dc6338109054604b446c86fb19521f3c2128d370b7a13ea1bbc0790d1212ac25786970112344c652842b0c7226dc68d42498362018c0928079032e12ac0dc8697095a0ffc044804b0442092423e83770abe41f489989008abf01e40cb869b0d1212ac2578479136e10d41d68d350b5a340c2cf896286ef01e434484ab095e1a5c6898c9d085618e44db8d0c849301e402581f3095a08cc487408980f21a2425584af0d2e18cc23c843680f3162c03c8089085a09242af837716f1157e2ef8079011210ac216858b04921cc42dd8713095612bc23c86110b02157c3e786ed0e82053c5ec906707620eb45e28b811fd62f723a0c5df0b7601e425584af0b1611e43088b6120ce26cc5a347318e822fe2389c2490b1601e4044842d08563e5c1bb865d029e2fe21bbc14f17e1092603c808908561a2434886710bbe06c4216841f095606e425684b11202066405b83b30762259c124865d06ee1fe468a45df80f20224216858b083e10ac348868917c22d9c0a785df0ce2259a2efc0790112107c2158d290cba349a2c0c079011210ac34486910ce212b423e8af4849302241d883b300f210ac88484ab095a12c466c8d1919f611f41e187f9161a02dc24c89d082571d3c3b98580811301e4044842f025632f40de81b10d2e09241528c5d0d9e33b416385de8beb2a2424c8493134904ae095821520220222095c58b0255177e826910c825704ac124c08900f210bc3488689095612b43388a78825701e40448423049204ac15785df16ce2d3c36785bb04a609345a18b7916722d1c28c85f48bbf140c03c80890846092401587c90e861d343a487110dc61eac8c382cf05d20aac2ef86cf8a1208b480d45df983216ec2af8c2a825701e4044842f04922df4284901b005608b41b18c310e8614648a18711059e445a044c58b0112177c21d897500f212ac25786cf02562fe45e385bd054a33347ea412b92ea04ac15882a318e504ae4ba84ab095e12b43898107021210745a58c730b72053c2818fc302561d240bc87ab19a22402389c7310e261bcc3a1812d1f861d060a78b7c8e632d2c639814f17211c4e08287310b7a1c4c5c3473196fa053c3a047138a063f0c5c8874905ba4622044c1bd0d2e177c21d8975058a2f4465e8c5d056204242de8b3d01122d540a7812d0df61f3c3ed8cb8811304241588249100a302c28c804d056e02243988713042e07ea59ec58b0d9f1b3c018802b16791b3e5e8802916a9177e2ef8078849301e412485df8c5a31ac03c4249a212325c66c8503049210ec5ea89751f860ac462f87430e9204242de81050f56177c5c8424980f244242118cc50b7609245cd86cf19a92e6e884802f00562e6c5ad8231017201f2124c2af18fa094c1268b9b1876351c66a4079837a) (ReplayFast.packedGroup 6 0x2f447e08be114d509262f5824882430454090486390c627c4441827513c1218e431826d04f62862431c8ab04de22422b2c8690aca218a491c6bb0c0a470216dc2db124528f60d683dc867b0cf451e4bf99e0a38140c08e56877313a427183b880df198c0c3806e975f01545d7473d8e7a1f12525cbdb1349278e2b583bc8827104c429489b84ea278a16fc2df04de09ec44d42df91de09b4525426585be227a029d15500a6454c068826497e318243f54be587f601f25c1c72f1f3e2e0a1b4c4b306d11a5e35b869684770aa411d464f89c6301a31dc1cb1f6915be327856e85170fdc31d41d787ca422a0a1c14303ad07a60f9828a837300ac87e408783d2021a0b6c16d03710ee627783b884d709ac136827714512f86175892897b342640098ffa861b0c345ec4bdd956a0b125ecd15115892f564a8812713712f467e089ee881f103c23c470388f21c0c5c44b01864e46a24c1c2e112c91cee1269162860f117c39d4295a2ae0b2c170893883730a54183411d823a06e21fdc98307f5261e63190c91fc1260e2c5904291e723cc4c182e1130d05de892890500f611e4199892d1f4a05da4e5c99f1602272a5e3c25905052ee614b841905310a56122829506092e1e558845896c316145b04b0185a226ba554cb0113962aa4557431d933e29ac18e8a8095eb03ec07981b88e632e1c0de40198d6e006202dc1f3035e014c86a805a841f016c10740b18e6213d2053c0a70162008a568c68d1771273623c860f0fb90a2e0d7828a8ff7452476845bd8ff616f44e6849515e9255e5058a05093226222e5c17309150ffe0d9809b15690bb686e85ca82cb0ffc0b242df90020bb416f82e712ad0bb61768a7e948f421c23c49278286291a176c2f105da249a545c633085618e2169c02905a501860308172944711cc1c1489393fa0b2c4fa42c991260b22484c01b20a51c1e18889088b9f173c10940f592a61c1c56840ef81ea03ba4ebc9d7054a0ac471649d79cba0a8c76f491393ae2a2a43fc87f12260ba451149139226247a5b0c56d09e9291e20884569237246c2328a4681df03bc0e089be895b141433684ac86130c243268b6093a7141423185f28873118c255843882cb03340b2436986d2126424989d2978b0fe475f4bbd8c9a19442a44b8f867606f410fc21f171d2ee62b68c82976b1a345da497b87f225ea489c2d112252ed62b6860893af25dc09389d697530e8438c4b7395362dcc53d4b9d8d6e33722afc6bb0abd082e02d820a973707640cc4a3d8c1206f202bc0570421250600d8a3c872325041c84b978b120cfc35b8a2d03792e5622f91b08c0f3fe43034b8f8c9a13d251ec01314792df65be8b00970f2e5c30584f497032a044b382cf15412df654082e912cd2d9e5b388a296f300747ec4b7385a22be25b4c2d112712d9e43082e911a9217e0e8885e94831af45204b65a11e1a1c60e4b618ca213d2036c0e500d92a265448d6f02a636f246ed13118351826306860909e9009646e802496b7192c5aac173091d16462c8858d169f133431845678ace06f25a5c6a90d562bda3b4cc890ed1022e0458abe93a3089c4e84b4795220b3c4a84b4592fa19d253cca7914df055c5374733856e1cca229c94508f102561c28bc308a602540dc4b4396863c9430d8f169687186430f8f1a967b055c4b149258e06249259cca2d0c652bee1a28347156706b485f452d8a5a2b22549c35106a63bb24bac9751be92a260ab814f1cc529e66b181531b2929be0a78e3e845308a47914a6d987e45d438b4a3d803a2682507c68d0d0618ca366c05514ca1b3214ac29509e9274627e8bb8936713f45de49a583be04024bac6191bf125c65498ac2915f01544574931822a008a487c04f1fcd2236446917891b32b243384197832e133244bc64b0e0121fe53f91271221119e2338a7e90cf05cc2464865848a15b2429c64b091116b602885ad00ed203634286950b6520162a687c714b1200e01686fb0dda2e723fac7eb14b11b5e41082c70a3a1532340c2312061043e087868082131b5c084895a8fdf11f426884d30a7a3e8c20147d18e9e1dcc56b800d08091f2e406914e8ef72ac422b47718c06051a0dbc4cd036d1da603b801d19411d062c185b28e63400c1d54713a2f20e3c372426b912e2304135888a8dd700b437580a086ef0ddc14d47018ace0eaa37bc88b07c627fa379c8d715c60f8c57d46d18c96123a350c4ff0cba1c047dd469b89fe19747dd8b450bc51a5e19d87ef0379184e1a886128d23042c0c1802d02561bcc09746898ab614f2314c02d0ef518963f6909319b5184e2dd84ff010a00b42ad86d08bbf0f0c51345d194fa29dc1f08a7a8b970404543812317b516f624c8493138905c60b885b782da008a2d6c0b921b916760a782230fe916060138fce8af31da454a43b9a0ba0ee22b7c40d20950bee17d87ec84d30354134405b80b6015c0dc456587c2219a114ce451dea36642b286e30e9a1b6436382290052053c5228eeb0ade3c648608c271e2210947934565809208a42b2456f8856107c7938f111e3e0ac408585791bee060c2b786f30dee04ac3748efd075a3c2407480a08af310ac793841f1e2216ec78f83b11dfa11f40be87770ebe2e0c1278eaa8adf00b40c18fbe8acb053c014806a8ac300d40e1455f8c0a18ca2abc63f062e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe6841805704c5226644c89dc960b128c25384a916092ea681a833096db36c40728e0882db007c0b6824a9673365c10c8e7e8b6f0c045ba85b695a336e40728e0e93b703946e7499393b6264a48fcf151e1a37c477b86911c7d0a3e147891e8473086c11c4ab38182301a17fc56b05fd025602a809494471a5456849e98a3e288a256c66f0959276635d8b388f970f7c3e549d1805627424eac9e913b2277c24989d4947f0d1c8048344813706cc0dd809a941b31b40ce49f7826a04cc01149e993ee126424a8b248bdf17bc5fc49db81da03a46ad499784ea33da4c5c0d5174219e2104d11904121a543f546998d0a1a624b7c685238924d610382c69133226417488568e3324d453e40d781ae120c38c491f9f0e008a2f7cb6d0bdd1b5610086d49237131455984c68667228c8e48a7c832b06540c883329223035c1ed433b86760a5a248c1730921240e11f89fc88cb008c06b8ba8804b1194012827512dd21c682a89032202030a42ccb8106190b7e497885904ea24420c9c2df13d2283413a888e81bb42040c940d993b6036406e8384863f1f8485189fc862b0c5418f898b10e122fe6df82191d39064e4cb8a6509c2348a030c0610919063e0c9818e9037098440d826290b7216c45f88e888cb246c232919b123d119648d8465147d2db60c281871b9d2cae50590c5140922fe43e88f11a7622fa42dc2e910b529a60c181871c8527f606a826093ef29a4595498b84f6262a45ac21b044e360244dc929237629fa435c89b13ed0b4616888b490b7216c168886a932738140728dac9317264c136898a886735ac0728dd286df10f4219811720710c664ee836f063109e64fe8b6d11a609e44604be5801206e2188c135062127f644589fd04fa281a5daca7d14d609f44514b8180764214225811306012db613d82771581265e8408a650fc2265c13045918b22098a1e5c2630fc2098434a868f01aa04541e549858fda2c6c219496b863e25aa4bbcf8f1ff210d24b5c315130915964458a0707ce28121f2c56512d60f944bb49079302126448340db893223c206bc0d701b524d645183e714f5026e04d8ab08e631a1434686950e611a6634686950d321cc217fc09905fe092a248c64b0921105e49a841709e91f4e35587d3168f1aac310498393060ac41528e2a9307391c1518ed2913f3f5c1554673959219ca090c017053902c60588ffd024122461a5813c816304841fb83bf0162152c38344af92fa3fc2058c1210d7a25641fb83bf076a11c404984af0a8e150405f85b31f6e46bc05844af912212bc44f489182420fdc4484971a2e20952448c21502422db435e85b30a121612257c34b02410b3600c84ae8243048400c82cd0d6e12be8a286330b5e160c26640df803a037c0294295a2ae0a545a342cd82421adc1fd854b059a208430291c103763ecc13542cd8242152c1664121824204f64b8919f130629fa090caeb035a3ecc509832b06461afc7f6833904a604f44a291c10cd611e434a84af2292048209ec87f16e6272c5c0911f077e0f7c09e8579071a0ef209ecae1027a256a439cd5304b2355219bc25911210c6618c833710e50c7618d831c816316cc3a086df016201860d981b500c12c860728bc6950b00bc64f4a838aba327a485c609237d0ffe0dd83fe831f04cc0c7800f004505de4d0890b02ed29a624b8b20929f17a42f884f4817702ec05587ea84d709ac4a749598d7a0fdc262494fa216222a123c2470ad91c1e01e8ffa862304cc36a405980b21b02187c3110e0e2564187894e8df3299437c4a1988620ef237bc6f7140916560de83e90b2928262bf863a93eb11f45c149eb8c120b1a37cc94507061be429382c6934324344fa82dd1411238630482c28bc714247c845dd8a0e3e42172c5e309a6177216cc49711c10b3616c82cd05c925b61fd88a290030fcc81542e79272200417389289273302c50442e5921a0b3c4fa42cd85ca0b3449c494194260ff2173c80105ce259216cca5312520b644f7493f80a60a7207aca6901e9242e40082e7127d0c6e18d8ac5063e26e22efd1411505001e71c8e431c6e372c00385de86370c6c8c2452d94420f14296405180fa02e402849058aca0f9c4b647f38c961232294c69517690f26270907282ef29fc0bb8a7f13d60b7448543678fd60476342834682330a7487984ae80f7008c029c119023901460288053224a241429440518b16099450c807d01f603cc0298035224a241403d8f9900a20d9c1e4842f22c2330c57a89410322423412a84e304950f2602980351a2201f45f288190b223222029d03100a50bc635c87f280a7456c2c5805317ca01f489b881900a624146619125006e268216dca8114be0f244cf405380fa28641fc8c19143201f407d8053006e2a120bbc2f105b5014e60c847917ca01f401b8d11128a20648928a19006e241407d833f00a62684126823d0d2a067c0bb4c19a2b610f2605c9ef05d22432603c329033d2f862d08f3a97a30fcc1de8b4f9a860952380c6470e020ef2029c05317f92a1619c834b209230746a083230d0a05da49fc2cd127d2a0e3f38330943340c41df49f18d5e18ca294c3391f32076c2948a7293c3148464449a5a1e6118a2b3c5630acd163e2b1858f169d14a60c88528914b034c4d2488d8aba2232441ca85150622941f088a890d3) (q (ReplayFast.packedGroup 6 0x39c42d084fd1fbe22043a3855d0f7e38a42ba824d1c8e198c73545379ce2162c73785a709fa1a746eb832d161e22043a284d70d9614dc376c21500a11a762c58e6f0b4e13f4345c24f1c523f743dd8fab0e2208e4711867f84560142338cc2b0b611956705844f1c1d18d6490827110d9173e48488968b6f19fc3e9405783760b1402b438b95622f821b4d09901610c561b48948815b00ec00f80ad026d0b6624c82d88423304c2e74145828a0b02047c253042200ec08e808e8513432c817411d94e60e2c676811c811f094c1278211147e023a08ec11d17b9023e04782530422139c48e41698b6e05a400842118326093c04788ed21d20a520c9c2530c6a064c53990588327302c27286351f261384818901100a241e4047824f04a62e0400882110cee0c5459c819320b2206c43188870caa0a2473a8c3b1da22154766465590d622120c9c1931036224c4f943158cee2e0442c881b0326218c18a896a8c6b093c1298635181613846a08347147e33b434290ec8c6b023c13c41118d6e18d2047c0c104a6284c32a9039011e0444089d11114b1044681c811104a6284c3679145231d023e81c8113022200441298a13049e187435b805d1f72079404788950d9e13ca149c2930539195608a80c12071187619c833f0c3a02e4476461d8d3a1a2c2d7861d00763fea30ec69d0d1616cc1d98c2a84bf08fc12f869503da1faa2f5c0c1077d036606c911a80f745cc04c807a83b705c482740ab8652076c09a89f7015628322acc63f0d4e124c524909e86071f9418144f78e6211521e5c3ff0a520b1a1c4c0b904a90d5e10c9180857708b47c8425d8a3e096e2829192845f154c83180b083f70ac45c84143828611920fcc22f00a105fe7e8838882f718144f8415b82b6094c1268ee71bd63aa42ae817b1b26009c07291790dca1bbc7d587c5175a273c5fd8e7904ae19c4772417b82b63b9c1268ea90aba094c6f5858b1dca0a045fd8e790f7621447d58c4482b73b4c0bd8deb007a093c7738ea90686056c772858b0a121c1c1168e7904b207e40bf8ee30cee198c51741f989ce28fc335887e82ff364c1a183cb1c660ab48b6415b82fe056c76b417f82f637ac77385a10a5e05fc1d985b082ff05fc76983431dce3b8c33b866315a905fe509834509ce0d1c0d58685058a33ca0adcee70b423b4c1a1815b07f64124560415b82f637ac773824f1d5215740bf8ed902b63b9c2d084f906ae364a0bfc2250b4213e432a417b82f617ac6c9817f045639e410a80e91dbe162c772851503f23b5c1d68ee71db613e42d08537214e3f820fcc02f0c3a32b20bfc58b1dca40c48468ee71dae13dc017817f1fbe1d1436590550b422d3476c417f8b160894772417b8bd6364c2c58ee5044a17ac6c9858b1dca3b4c6388c6f12e2261411588b51cf21c94395872d0a2a1c4437687b90f8a07e40fd825b04ba0ae415d8ee709f216845fd80a10a6a15640bd817e930b17ac0288d9292e317ac6c98ed30012000404f86e70e4e22d62c58ee506860a1430ec5a11dcd05fe0bf861d034d17ae0138ee701ca22d476b85010bd63b944b88e790d9e167471949719dce22d476b822301ca305a45ac0e51da640c445a8ee5045a39e44b886dd0dd202840c38ee292e3011c11180e5004e1f340328e3302ae10b477048b581ca16840378ee28ce308b45ec464981ce3fac7d48aca8c8b00ac2f5c5a109f2274426b88808bcb22d45ff432d806200bc6eb415b80aa3f62099c32d02660cbc4c28a590d5e056c196898520b229642f2832f0c8a17ac32480c112e20ef22f5c32d130a19c452c45e58bca17ac19787e901823e224c2c32d065e19dc2f890cb0bda099432d80bb040e2b2433a80c1065e432c33b864516ae3e2c09a842f058a0a3c4c240bb81763e2c16346b18c0a02ec7c588208ce31abc58a464581822d5c2188994826726542828645065e04cc35785430c872b2433a41338a0a190c2a68645065e03045ab8f891f1604cc09a8431046233f48e182548c8b0cbc060899520f2067a321c6b1065e03044ca819f168a41e203ec3fb20c601f405845498ce2283c32286430a91315e1f78d42915b22b47ef4a0f941e19c2626c6f9171108de11b90c916a130ee6c88d8b0cbe364a124cff92282439a0f9cefd0cba3bfa0d7d10114c106460f981af0491052e0e0819102950b0e16185c909e916562b3859498630fec6874b95972a2962584c51916112ece28f8bb2985b103466084c90d1a3f8a615c22d046202c22bbc6630aed309e61391a31e8d27961be845a814b02944f24b399672089c10d8d7497171a14844416598862f340ec816517150fd621683bc8207078406983f502052c2612c804d1611309e28985191d2d148e2918388983715743a54c198c5a154a169c4ff05a52f8634c845c94eb2f8479c49fb8476363a4f2cdc504323a8a3a5c4ff0e95121e0158fdf202a019208fcb2b13dd025e08f8097090e37924cdd1411335254e50d8a8d04e629d2105c339179a3fdc105449f8bfa310a1bbc183093d073e0e783769187073c4a981cd118522ce2fc88b281b7036c474488793f6279413a8886981700f40f84953839e0ddc4a944bf8d4e12fa45fc8bf044e086c6bd4c07803e10445c346079362181a42fc1ff22010d8627e836086ef075442f433b86760dda0c8c191026d) (ReplayFast.packedGroup 6 0x25ec8a680b314d60cc45ea87fd157a050c0d283ed152a1e743cd877f0f5a199433e81751632266c55d808b08990fb684a873682871a9488a882b0e0a16943f18668816725ec4dc830b07f60fac53585d712f602e41fd8ac10d4a25444dc81c717aa4454415900d07be1cdc3cd80b301fe12ec2c58071011618c40a143eb82ba057c5538abd212642541c687370af22ae21f1c6f913610f56852826a82cf059c5e6427384d60fec13982e122b909ce48c827312c509ae135813c87a718ec2bf8aa684d723b413583c7a186160c2a5801916621adc2668632878729ec53b85d107c625b214dc9ef142a09b44514291852213d4103829a86b31a645168478869b45048b885ca865b03443f442ff88b2115c293838685770fec2e883fb11120b841748737226e112215cc961237a2182110cfd9046508764698a3504da281a09fd1010a56446a037d0371e8215b2030c47b1ce201bc73780610d1501be037858b1ae204fc10a82190bc6388a09fc58b1ae201847258e710a0204fc6eb80e507d904fe09f80611c9639c42808fdf0e8e1efc12782531c52391c2ae85771cd504fe0308e4b005611ea087ce7100c2392c037832d1ae204fc0878e22827f0cb46b8821900c2392c738832d1ae2011c09f8501206603941278dd682ab011c2808a45044214543a1834d09ba1c4416e8ab6827f38a409f8e2300c2392c1968d71005639c4280821904b229b472680dd02aa375c04189cf01ca1c820aace71065a35c40308e4b0c8a39bc03785090a02388c10c8a6d1c9a147c2a6862f1ce235c40308e4b0c8a39bc2808e23043229b4726851f0a1201bc1298e470ce6139c7e680b9063104fe1968d711ce20184725806f021f191473781098a120aea073c3cd178501861ac80430a6e018473883ad1ca6156c1a983590766375c042858b1ae2009c7358bf717e6043c726804901ce042411684d51c4603945138c63078e1b9437387110e9e1b1436d82ab15ae14f403282b7057212040aa870a821f0d642c58d7100c20ecc6eb8027075a394c738850700de147c2a7854d045a388c02380e5144e318c1e086e713d21b6c732815700c904260308e71075a394c2ad835306b20ecc6eb80850b1635c40138e6b17ee2fcc02480e7045a388c0f3851901ca261c63185a30b361b94388874f0d8a1c3c1558ad70a7a04fc2fd82b708fe120408740e780863fec1ac406186b239740308e710b1635c42d283ea80c339741ac858b1ae2141c0378bf500c218bc313821d0212393428f89e90a9e0bfc1d883d31bae12c473880e7045a2ef471191010b4a45c43a242ff877639740308e5305fe388c1ac85070c5e189c0848e4d13d20f0428f8e711cd6107c239855b1cbe016423e918309061d943b085b90e461de4204800d049e342471442ff86b2141c317862702123934037851f045a153a084c21d06b201bc0848e53078639c4735841f1cbe460c3ae875108020bfa10ec3590b1635c4283806f042a087425a410986b2162c6b883b11bae039c024806f17ea2b2c32486d91c521b1c388810905ff388c11685dc821324cc1558c3f07820adc12b815b05fe1652030ce5d06b2162c6b8850700de154c2a6906d0d92085428f85211c9a388c02481090762375c0738acb0c921b6471486c70e22026449982ab187e0f0415b82570756056c17f8043083e0182084ce4d1cba394c1ea840107861d640848ae0896b3e44711435986b211ee1968d7087d739940378b3c86b30d646eb847b01da0faa23dce6f06b2375c73885a1017201bc46943eb876639721acce6f1ce2168427c80e5004e0274031806f130e394c1d680ff11a501be2cb832d1ae239c41ac8dd7004e03940378e6f0b6213e43228e4b075a261c729406f9ce20d646eb832d1ae203940378e4b0a020fac1f6cbe520650fae19682231ae101be73587311cba0cb46b883591bae0394738859700de391c1f58feb0e550fae1968d71008639c437483591bae03942cb806f0a6e391c398898d1fe20eec72e83fb0dce1c9c142834107d60fb425a8e65083e3fec2ef88a70e1a0b8c47143ed8e6239741ac832d1ae2375c07285970dce1db41f643eb9ce2165c37787c50aea1b9c3b6832d1ae20d646eb80e508f6124c1f583c114ca350c7118745978e38a2398c6e900860cb46b883591bae0394738859707e239ac532806f1c46391c29b8bc70e57093471446e9865a35c4726804900860d646eb80e5004e1ba472e83ad0a6e2d2472947079f52318a374c32d1ae23934024804306b2375c07280271ce2165c735853700d21b743b786e90f7e0fb459a84990ae914de10a8ffa86b30cb46b883590766397407683fb1cd614dc20f8e6512b23e1229bc359076626347f88e6b065a35c472e80ed0a6e394c73883fb1cbe122423e88e50cc6094c72343599ce214dc729855b065a35c42cb83591c951a2e3228e4a8a6f39c41968d710b2e0ec47258501005622042ae824f1c510cb6738832d1c9614dc6eb868b049a391c34e858b1cde168427c82150456388c1a18ba50f721ecc39687bf050a3f840748e53075a397234ec50f21191a2e6eb858b1cde168427c8e291fba1eec7d589cf175a095c4288e228a6f162c73785a109f21a2a196c58b1cde13f429b8e5d1ce2168434e832d01ee093c7148fdd0f763eac388823900ea388a34ec58b1cde))) (q (ReplayFast.packedGroup 6 0x159a075cc41040a0912043ced506160d0c1508671008229c408e84e719e501ae83c830b04621e048588c8f1d060d0c0358ed5056e0a8452b882314e101ae3c080410a1a172458182451f1d001e0358e35010e390c3408d6301d638ec0768e450b4a088c0038e41029a10ac5378860829b018433b865d11de223c3868a13143903ae0358e35010e390c3408d631c8a0ecc6e583ad1c8203940138e390ab609cc63180610dca10943a7853d1c79021e0438e3b00d638d407583b31b9503ae0758d631c8a13e40358e35004e0eb41f08e3881d739142d084f900d638d400383ad00ea0ecc71c8e1d1b96156c7f08085043614543dd87bd0e9e1b2c1cc853522d2109420f82c900c1021e0438e1d043614bc1ef85b11c8a168427c806b1c6a143c0218ba50f5e1ee43d98fab0e221cb43df8239160e389471c80990ad62fc4003824f1b9603a463a8284810f14bc1ef85b11c8a168400380eb1b8e358a035c06b1ac6021c075c00700e9038e7d587110471021e0358d631c3a021c72180e31c6e00dc02a800700ed038e28a8e450b42086c0ce82591c4a093c4d98dca815313d4125864d02d9021e035858b1ac501ae722806b0c8a390a035ce450a021f243a686ef00d6372c07280a90b0101ae72285010f921d34371802b0e861d1c3df81970372387410c804700d603ac0718bc9179605347208087049e3892043c7110a020d3c2ae8b511fba342c04386a50cb2166c28b81a6837339141278e251fba165c08441979c8a14043e487470f7e093c7128fdd0b2e125c03dc04706ad001e0038e351c8a065c721807b0c8a358a03dc1971c8639142d0807b00c2001c71a850107f600dc028821503de08ac8248e1d0c32343c28a82b50a6a1ebc3d98fab0e221efc11c81f7034a389412b8e39048a45c20cbc58b1ac639140038e350a02038405c8dcb037202a60048223230101ee03d9049027901ee1fd8e4509e20cfc0f683891c8616840cb8d630f0201c468786050fd61cd4410801f0152033464c81ab04aa01ec86f4389867e13c42868623045a150c14a808b0c9e0b0a19fc50d1c8a001c71a850101c2302c8468dcb1ac6065c721862d14de2f943ef41979c8a001c3228e34800f001c721819700863fea0cbc339000e390c2c58d630a0e0fec0708e45045a0e2405c91972092372c62183ad004e1b5c71c827314b201842a18196800f02e42008d631c8a0cfc71d859f0a5e0fec070850f0dda12d4115825521ba41246878bbf13d615ac00344b59c8a0cfc71d859f07f6281a200c33f00c6465a19fce4509f20cfc71b8513096a358c25e8dcb049e100471244bd867e38dc25a8d631892391225ac33f1c6e391427c83fb00a20eb410a822b1c7241242d08e1d0ab6343c2b982b5113d0cfe1fd8e4507e6412437c833e892f042470e44818b1603fa23fd08f01150676718819c863f08f418f40598b0e01648bd4245848a090c5f84303847a0c040da8302840308044fe4237830608da23dc61116c50cfe2d08d0e86730cfc19c808a838f071c4e74167816a059c5cd444d889a370220acc33158d01b60368fa90b0106060c08414889b039470a4449830637020c9c193016a33b220dc0b9011d10566ea8e45030e39a2209c0e501da381a204c5ab0b52274a200c5a11fba429c59943ed8ab602147d390c901450fae0768b6c83030fac0c281811c290fae6fb81831e3d0f862d080e5130d0d260c0834887ab200c3e143499c2a197c70b432f87ee0efa18dc02d130d0c4e32f84ff10f10b5e16b84db0e950b5e27f85e120d60d92164c6171c7d09ce2ad8c630dde1f143ec8e4084d70f8462c41f589fe261a0e7c68f08361b7a0e3cf9d03e903be30e80ee834b14047f0419d89fa2d320c7c02b05ad05d600b8c06816713ac05941638c3a0d220afc6b31051056630589e4827311c461640cb918612cc0e740c78076063a059c4e50825016628f8058811700841358c4f02790086139808b158a0084189813c811709ac139808b154e02cc0ec904c816709cc535808b154e195c135895107f645340e88021158226e418d8bd50932031c0598abc818f1264356815f0c7a031c2d2857a816743846768e40811709ac139895107f645340e88ac10d5a29ac04583df0b4a1cdc80b89b917aa1264351408b84e629ac135802107f6206469d89b903b202d40b3819c804309ac1398a2907f6206418580b3016a059c197832514d642b455c80cb004245345cd81d912a22b145358aa7215a0fec05a816700421cdc88781d1157212a4092813d026a2f6c60080630272117c04583a50f462af414e816322760b243d2813b152104e60e8863f097e1e743cc82950dfe18140ac81a50271008605a85550042421c0dd80cf019a01cc5cd8c4f0d0a24c456182c5126d02ce185827312a226e40598ac5064e29ac553815d02ea4454806879b04d609cc4a881c707f62b0405c90a5229a12f41ef85a50b4e03fc2c58f7c82eb09cc4dc826b07f602cc56283d5229a125455e8647027a050e2f68a20816709cc4dc826b07f620640598499092e453455e85550042421c06780cd00e61a0c4df841510cd02ce059813d08ee09cc13583fb061626e40598a6b08be25440e38a29229a20443cd900d07d64452059c27312a202cc56182e914d502ce139826b07f62b04352865712a226e41858a291032) (q (ReplayFast.packedGroup 6 0x1f3c3498c3d0626107c67282e519de1a045af81510c3611b2172c61714a20b9463082b305f631fa189c30302be0eb4185842717ad0c2e181809700f60c2c6708d590eee1e4466f8ce886170eb40afc07b012e0c2c1818c9b012e01ec25484a71956197466f87930f821a4c61a831318ae057c1ce840d16150c4e813839d081a2c12185cca3096e32aa181c07b012e12a41cb87610f26337c65584a9072e1d843c98cdf0ef2356427f8d1d084e2f9c01683ed190e12a41cb874f0f761d94391855b049a289c2b98c4704ea1cba164c4a9094e22da04bc097196e0eb467a8085012e32dc03d84a9094a0e543b087790f263564692842717de0b2469e4097805e025c699807b094e128c4e187490f0e0a7a180c40d15b5025e03d85030602334c1818d25001e2c5c67a400f889e0f341c28b05012e130c007430380f635643bc874920750c061808d4500f640ec3a186c702c2162c5bb4301805e0a3c03d42f5894e128c30b846920a20d82179c74305af14441ba42c9894a128c60f42b5894a128c464903a854f109c222429f8c3611a2148c34306410a3e4e182839fd2300a03dcd4d051e20cc1488cf9079a12a4251807b16f62ebc2c58d4915ba16845208ade80f720cc147829119f20eb465d82831776039403d8c23185d0a0e148828319f10a46419855b052232ec1d98bbb18aa02143b2874f0dde1eec2c08bfb16f61a046a4429198aa06943a785a10e8635241ae858b16f5086628f854d0c4e18bc65986d7079a2ecc0ed83830b9e004c27a844f0432175418f8bb8834b31543b181a4851f335c1478b7b053e1b1c3a182a70d0232ec148836517750a9e1478b7b053e1b1c3d782a7185e14646a482a989f2005c8b742a7851e19fc5bd429f894e3fd46018c2f03f23522148c28f16f620cc25484a701ee023c03082910e861b1c1ba8ff5180601146178d49045a1daa148c03120410a3e25484a700920dd4363874306ba0a445dd828f10650a4625484a700920dd436387430ea61d7c4198027072e33e4810829082c312a4253816085230eb465d428f876632ea144c75b18a90a0e1d7883284e730cc2d9426f801e414a136c0551221097e297801684872d941269048843f087c2f68243043e143c852818b0d66097c26481ad04da061c81887e911d909b610f8c05018640c212fc42b043d090e10f86b307ee10ac262423b89fe207210fc18b0d6619dc126821f011508e66b784491abd087e1e2903104c607bc10188d8843b0ce42044195867206520a5c3390295086e19c84f684330ce42ca420f8672148a0b2c33902c9081619c820e818f0ce406341fd867224fa0fbc33909f5014e19c805283b70ce42b341c7867226920e1c33915e9070619c84ac837b0ce421c4095867202520dcc3390ac1066e19c819a801f0ce400741a7867212e20cec3390961065e19c829e83270ce425541878672118a0bfc3390a7105c619c83e882370ce408d416d8672070a0b4c3390381053619c81bc823b3fcc20688f482333fec818801306d1037e19c8119003e037a08acba1211d03be346821e81d7005400f80a08147005405140a5a1d207fc12f8c888147007c48140a18daa328204ec38f0d3d021e10a821d04f6447200bc21500a203ac043802f01de005c10d809d014a1684541824d1ae5027600b80eb010e2ce405285a106ca1d1c3df85750cc622fa00bc0ef010e03ac08e8d7f167235f4017809d042a0d943a1874d0e221bf437781150bca41e48ac8d6d20c2005c05180a100120034136827b025e2a1415384d71b1e07f415a8f8c822b0d943a387bf0e921eac3a686ef0e861c440178215062604547ed8fa7055235b413d826f09ae363c80d809f09ca00247c982b503f904760778d7d010e03ac05283650e863eac5d6824d1b0d03be0758087044e086407280ee822b0acc32f82d681df00bc75183650e9a1bbc8bc80a11ce6093459c8187117d021e04380eb842a03ac113821920623a1a075c21501d6086c8188d7681d708548188d9e810f085404380ef167203ac1128d5d1ada41e405285e5049e064c4fd8d8681df03bc10d82531aa503be1298d5c81d7021c10a80eb1aba00f405291590bca093c32f8c1b1b0d03ae04384fd04362c8c6a987470f7e093c052853b1ae5021e10a8ddf044e086401e82531cfe3a8c8ac824f0bca39cc32f823b0aba39dc0c9874b1c4101ae121802280830104077824f049a37ec7748087068601ac6478d9d01fe431c0728e8301d63b5415082b71142047444e40eba0f2010428685c9160603ac7c740efa0f2085475780ef010e3ba41298dfb1e6a04546ce901301ca2f1c1418e8304ae1b3c799894d1e52017c2958c1302fe172458182f31119045611887811e660a0474140ef9d5e41e410a80ef1dd2094c6fd8f35191e431c1188e831b3a011c12c81c7056a0adc7c78ed481df165c757907900820c2c1a181151daa0bd415080ef029a28fc1818a5c829b05a452e8a1109ce41244cb40ef808204748748a5d13ba2dd41808a8701de435208ad079008214342e48f8f022a262c0a6865b0c0a0a220a6c1151f1e17245819079008214340b881db216e452414886b119d9021e83c80410a1a0c2c04383430b922c0c7c78115023a3cc40758eaf131632bc2148f2d0ce20ce45158acd04b23a0c23e82bd040e081479584f5051e) (ReplayFast.packedGroup 6 0x2fac5f7836505061d0a0bcc0ab00d200bc25284a302f10bee0cc815901920f342388cb485eb04e45f38069015601d42108d1d165a1de43a483651a790a0e363816105922cec4ae8bc083bb01a427e80ab005e0a0c7ef40c981560324625874f0e8625a403440c9827201a405584a5094633a45eb8183093a1e4c0644159894a128c5778159095206641f88b1e82b305640cc84a909460fcc56e415980d20d7c0cc83fd073a0ef2086cfa30219047608e8158827301d450c819900ea12942518429085e077409c82f5079a115422b868d0366123457742f5833201d4214842f03ba2c9c09cc4a9094a0bd41e68adb023b04e4342811c85eb11544b7845683bb07740acc1990952129c0ac41dd894a129c2518b05073a2c4a0ccc06906be0efa0bcc183093a1e4c645411d8d060472034c1790952129c251806902d72b9c0acc3ef15b101a603482f5179e02ac0ac82fb1955056617a81790952128c0ac816b15ba0f341de416b82f201a4188415982f201a425484a502b207740cc816b0605056603486f500ea12a425284a315de2b74877816b0a1a0ea4274815908422f8217ac17900d201d425484a5094e128c28582f5075a0c4c5778add15ce43bc0b583a9090606641be8a3c86270bd4188c1dd033205ac185c4a9094a0c0e1f78ada85eb02ac1d680750a16129425384a305ea2f9c5eb842b084a312c5f18bdf0ec21de43c38793080611a424d85b90c290bd61d68075084a0bd40c18d1d19d2426c596417980d202ac427844502f2212417dc18305eb12a425284a31382271c22389c4851f10ac03a4179909205e422282f50f1a0a3a17ac0750ee62cb416bc425106901a603a82d7015601d4034843120f202ac65b84a909460ef41e68add0cf60fe456f88cb0b42039465884df16a501a603a80690862325216bc431109d0a3e25284a3093901a6034828e84330b240b08c0903f22d4a034c075043201a48be8b5280d301d4013804902c21d6437180e51a0a01a2147c219051e32dc6588c030d8e1ebc2898cb100ea1e04154428f843232c460186c70f5e144c5a98b33196d08662188074831f300c0b08b70815701d410c8b7f015610c45c940ab81560b5c5d1828f04322dfc25284a7094633b45c68b5d0efa1dd43718785031e11a430f8bb081570bd45cc821916fe20ec0bc82fb06c600ac59b8055175e0c44055808a85f72eac25284a315e50bd617a86c70e861d543bc821916fe01d425284a708522e8c201840509a600147ef42f584322dfc164816118062e1459b8be917610b962678ae50f05063e147821916fe01d42c590c7166e063c5c2410d8b820434205428f851e2e9a16bc21916fe0ace2148074851f01d410c842f16fd08665db8219172600c403a84a7094640843a187490ee61e1c5968ba308422e9c235807504322e4c01890210e861dcc5968ba30842054c5d3421980ea10945d18b2d0eee1d7c10c8b9f18aa2eda10cc3ad1075057e25284a30062140446f409785062c8a03dc7f108d501d604b82191756025c10c8bb700ea057c03d8b29075a2e7a10cc0750766057a0fdcc55193501d60fd807500560bec0af83af043234f414f8ce8843301ec2818fdf0e921e4c3a1874f094a128c10c849b19ea19847d08c8d04a231420fdc15f012e07ec03d407582be025c03d807503f72e4c65b8cab165204961d78c9a80eb01d409281fb051e023c5f3428f9a7a057c018829f056507ee03a807b03f600c410c8b7700f600c410c8125051e35140fc8c2900660b5c669830b05910b5e09290ba851f00cc03d803104320a3c85d8cd283f701d409281fb011e2fba0fdc07b0a06337c3c98e5880eb01ec092815f012e2edc5d58b37096e337c17d878d00621b1c3a78c55173e01d45c282c91bb62e6417a84df1761049609281fb05ae0b9405c8097176e01ec25b8ddb012e01ec59b858b05ea2ec2172c15f012e2eac07b8b6a83f704940af809700c607ec5c98bcf01f203c401d8c0102d907ee0fd802b02be01ec17d829f04320ace1d78ce88433140c17241fb80f62fbc0fd8d3302ae0aca0fdc1fb084634920fdc07b005636aa092c0e100f60c0c0a781250a06088c0fd800b090d0496181814f00f60ac41fd8cb7024a32c42d0892e824b0c0c070807b196e13fc655815f0cba049465383fb0212142460487cd0db21b7436387bf05923ebc64a821919350c2e7f48fc28607057c16b803105f603dc5bb829f075e2d7a17dc07b0a06025c5db8bab05cb22b466f4125824a117c21e42d782be025c5c980f716a50ad6015803116750ace25384a320ae251a153c4a9094e128c23587830f0e1b1c3a482d6853f463462a415f80f620e427f8097107621240af884f096e337c41a878d0f261d3c3a48c551fbe3f0c41b802b088a024c426808f022e26fc028415f812e20ec424883900f60ec45948836812f025c03d883902be20d4424865d056a213c153865d09460ddc3c987c10d2620fc14f82b3049a209a14fc65d09460ddc3c987c10f2a1f3c4de87da82bf12dc424409780f6025c27f815f005e333c7ef87490f26337c68e815f00f6025c01784ff1fbe1d243c98cdf0f0e1d0c3638b1719d2129c25182e5053e34aa172c00f19920a3c0b082c91a722dac0fc8c2082bf025c03d84a709460c0c0af830b075a33a432e8cdf0f1e1e4c3ca87850f82)))) (q (q (ReplayFast.packedGroup 6 0xc62e487b10dbe142c2414001800204ea015c0010669003e337866d029900364988bdc80131abc2a440058202034c15d4003800600142c58c2b0a1208ba002c51f0b5216ac2cb8507085a0ecc340907f042a3ee482986c114ca298400980450036007421f844f08a210ac0a68b8f11b242e4002800d001e0024042855b0b021b943778fab0f8a00ac34989cf04b23a4a015c7d91d79003e2cb800f1c1a37646f1865d04b228e2007c47d0fa21eec7dd8de11bce09645c1400d801a355443989f51aad00360048db71ad2360c27f865d005a08da004c55b08fa1fbc3e88fd2800b1144227843f08be1fac0cb800d000a370c6c68d7b1ad600246d9400d887e374c32a8e171bba37a4004c2b10e6500160028ebb16423a42002c02701ca00144c3810b09fe0182002c02706a603944c3871309fe3b1a001c51f0b563ee45e18a6500060ecc05840038b5216ac7dc86c108a205342279053003601145308a650a3e2f0c0018597077a141c216842b20fe2e3c564821521722df4002865d021e3d5c7008eb5005a0d540858183013900166d18dff1d162c847594003875a137c61180b0800301d400485050002147c001802b085618b4427854d01560032001c003000a34ac00180051a66000c002882d0a02003c1d78ce518aa156c3a787bb0aee094c642400d801216ac000851f00ea141400784a9094a128c1d783f71f72214c586400586be002400080750a0a147c316854d1856074a000c001001e20bc1d98c9519a6094c0028c7b17a601a4664400980620024007825300560a3c63b884f001a32ac0c282ad049e30d465b855d09f2168433185710e7a0a42018c03b001e094c0018031105a34bc642800517c601ec69540318076018c04b8031001e094c00084a7015a017c5f38cc9044e00cc68e844f0c5608cc50040ad904e212403d8444812f10bc03a407b89fa01ea02fc03b006213f400782530002001402f8bd318f601ee0a782ad030a338a02fc03b00c612a425284a300f6037402f80170466280c502844713fd01ee127800e80bf01d4286800f04a600f425284a30c5614ac872805f1846084c2488fd115de172426084750c8617ca018c031001d01a6331815e8077003c01d8031909600141d78beb19de00c414f8d448077000401d806916b221345a0800518460ad45af829f16ed01a601d867f001e211c61483af00d2303a01dc00f049e00ea034c5a1034900ee007803b107e31441d785a1034a30f201dc00f094a096401d8839075e2e0c67a403b89fa038c2d090aa806730e4522402b8006003c41683b3194d00360078005005500260078cb10766212a001c003001200c425384a302a601ea004c001001e0024007800d109e00cc5558b528067003c12980330116093c06e403380060544251902912c10036001800f0766003c42484a90762047441c8837184a460a001c00f00060034034402b87662f3a006c003001e02b403a800d0862213c007803b00ea10a42258ca318b6043409c400d801a031c007400d8002003c004cc95076620ba001c0030566000c22280090056129425384a3001a2b9a015c00f01ee12a425284a702060c0456c400d881a2bba004c0091676003400184a9094a0c040008bd3088a0f345eb8bef05120d72006c4450952129c251816a801300045e988af001d000e000800f00062f4c00688af00062cec15a800917bd00360018bdf088a003c07b82b5167600260ab84a7094611ac25284a70f061e1c3b987490192100a002c00f0076023c07c80f1016a05b2001c41b001d00060008005031e1b1c3a180090006212c522884c800700040028003031d00160008005001e12a42538033001a00ac690884b17d6045c04b8375008a3f1c0114097800200ac001884a805700340028075005620d421484448057300c001c009001e0ebc001400d80120004015800d012e34ba006c0090952129c251815308d60b941534009800204944278cb102aa300a000c12502b2000409c875d0ea20032000c00f02b20ebc00080038d8e1d0c00487530ebe12a4252800309a20e4a004cb2f19e900060078159075e12a425284a702c20b241ba8373001200042678fdf0e861d3c1ca8b5f03f2303a0acc8390b160494427884d0a0230340b0402b800a02ac015800f02b20ebc6704159800a02ac0928ca31a4a12a4253850118aa000c3a782f282ab1d4c3af8139801e0ebc0fd8cb68157108403a402b824a213c055884d005604e2055c005106a049442780ab0d8e1d0c2c5842310962c8c22240ab80ea0b2460180aa8273058436387431fbe140441c4125800a047603a800f07660b5a005c22d20c5001600587770ebe1dd43a88005001e12a400683b3107221241d89183106d003660182191961002e002800f00ea12a425284a7165a1014201800d0016136c26c837b0ea61d7c1cd811d08620494427411d801e01a65e783b30889001625484a5094e04742028403000a01a208ec4a9094e1dd43bc87510e920dcc1ba84cf0a2103262698fde8157211c4ae884a80d3002c269835b06e9003e0ac800f023a06641858158801f02ac03484a509460bd40bc8139030612743c687930ee61d24596836501920664669800f1a4904e60ac8199019204e40348bd3079a308c17d8bc117de2cec0aa8beb08e21b020bcc0ab00d204e403a81dd02f2) (q (ReplayFast.packedGroup 6 0x1e603a8059085a08c42a3854b0a8201e421583b1095e107c429809700fa36b204bc5410a8e0ec442984af0a96165c03e8e571ec23db47a88029021613fc158814f0ab615cc68b812c80fb0ec41fd807f04e61fe435f80c104a60c741e1916905623c8203cc23100b2264c2a3854b07f6107c11680790d7a43c42658741121622e203cc80d132601e423c83fb1712117445c81ab15d501e61fd86f919ed01d602c842d046201d403e8e69089a107c03c407d80b210ac7c0407980ea0164118854b00fe08b423c843f1c2a37047b88e9f004e0d542dd810b008e101c389877d1d8a1bf4588824d1e3d01d602c842d0462152c10a859708560ecc1d88f6b083e3e046e08e691eb63dc40768273005206c42dd810b0d7a3d2c23c8a65087e3a7c203877d0dc61f3202cc54b00b20ecc064807900b2107c2eb84af01820ec41d9898d091216f202cc41f00f202b402c80db082601f42cb80b500b201f403c80db0776025c4c6880d0bae12bc2a3854b0a8201d4064c6bd04e501d60a7847900ea313406487e7091a45041d181a909ea2bac2ea9195061e0bf40c18dee8193032448040db80f201f402c85d7095e151c2a58541075a0fdc1f8841f10a6053c23c8901189a03263788a5880fb107c03c85d7095e0164056842d0a8e152c2a0859700fa0ecc1d8885301da09cc72a8e5b1c9e1afc32e86a108fa2b3c1718b2480fb01e402c80ad085a01f41d685410a8e214c2eb84af085a03946ea8dd12082373203ec0ed13b501e621680790856018203cc059005202b4118854b042a10ac20f807d01920ecc11680e51c3638347008de1029e000c08580471bfa146403c8de701b606141268df881b7011c085802919cd032611880ad00b210ac20f807d077615042a3885301da3d8c7a9847d0182094c5b78f0a80fb0ec41d683ea80b3152c118842d085603241d983b1083e036c4c68489095e040432e807d1ad2359c6b28059037d04064c684890462152c1fd8db71b62369c139847d0d7e1af43fc83d9004101f62a58231085a10ac06483b30762107c06d865d095e165c05a8da905621a6c02cc22d0a960fec13986bf0d7a1bcc02c83d9128a01f440a40db931a12241fd8d6f1b9236bc6d28db504e616ec23e86bd02fa1fe43bb83c10ebe21741278d88819310ac056842d046203246b78dc91abe03a46d783ad1b4a107c6da80d385621a42064c42b015a10b411885970192034c20f8db71ad23eec0c182b107a9034e21680d300c203a47dd8d670f760eb43a786891ac9034e0c1802d0216036c15880d301f304ac3728b3e81b7042c01681830d2204bc37d87cf01a6197411d40d39b4e03a41d68db0819310b46a88d61083e355c05ac2b10d4102b6215854b046210b420f80d300fe151c2a083fb019202b416c81010762214a056c3fb0a82152c2a3841f095e08c421680d300fe032406d80ad1b6a35bc6e480b5021617643758d5e815b03e44c680c90462107c06984af0a8e152c2a0865d0cc6366c05a8273015a1afc2ef4101847219746b0818300c102b607c880d07f615042a58547083e12bc216807f0192036c05688770dea040424988a9045a0b1c168410187f6233a07cc0c907f615042a58547083e01fc1d68853119e124c46840c987f6032206fc0ad10ed034e069842b095e08b420f842d0a8e152c2a080df0cf603e440680f10d7e447c50987c711f6470423c83230f16106414b40f987f610ac257841f085a151c2a5854107660eb40018853015a21dc0cf86f5049a1f74511847881e30fec50e40df87f6037c078867b115103c624c849310de03c445340df87f6037c33d82e301b7036c474887d0926238c078c64b0fcd037e10a83fb0b2e037c2ec88c70f2e1bc48db40df80c23a9c14291a10f99022604487cc81a70fec21580c9895e235a063c3bb012f0e8404b40b587f60ecc1d8827310a61af405680c110ed02b616c88e5092a23aa055c0e51c15025e7db86bf101a152c11680430fe900d601a9113032a04da03fc6bd07ee09ca03ec63505de23c41388a4c80eb25e44c089070926105c4b9405f87e2411a022c23108561414316807c807729fc4d38461134500ce0e180f301f630540fe40318cda050c03a8045001e0af415f803b00621724648866f0cda017c01983fb235a07044db8327053a007410788010172019c12681c3057601ea02fc031064e2c6c58040458b9214345d080c3006241e48188b00807700c47de83270fd900c6129842b00ea0ef401886050c5a41f2018c66f006201d42e48a470c1e14cc2f8800f03b6245a018c50d0066094c1df83bd0cde19b42e48075007600c42208ba10b0a0ff4261832701bd00c62e4825300660ef4648842100fe0114018801f064e3262022c5c904a600cc1de866d0cde01d401d8045077e0cf4193809707fa130c02f4097853a1be4197870280eb0c9c4d5405f8c9e037a019c5c9064e0a6402f800f00ea142c12680330a5101ee7b28e8d1d6e3d9c1408e0280eb1724193829900be003c15e850b0cde19b419e80750266193c06f832b00f5017e03a85c9064e0a7400f916700bd01ee10f81e480eb1724193850b0cde19b42c2800f053218342c284410b5e01a62a888fb075a09345b0405f8a16094c24186df0776087c1fe40458cde19b40f482bd03b6253a01dc483073e0cf2019c39f0c11) (ReplayFast.packedGroup 6 0x2a1c2468b4e80f30eec1fc805d8036107c216842b004200e415d807900a20eb403885cb00b901e60038f0b1bda17bc7848f011e0a197427f82b10c51017600d842d033e0fec0708007085619dc20f868101660c5402e85a11e4a3c3c6fa80d31df501767938f111bee034c77e401b8d02006c31b9037086210942f6800700f20ecc0cf83ad0912017407083fb189e02340a9890101673c7c78e8df3020a3be2046cf171e323c542d0831480bb01e4340801b0c6e0eb41d98431000e109404682f116f23e3402e891f05463b3a02ec681003601e431b850b075a023435c8639145a01bc221805d0862001c0a9824110ad02360108681003601e41fe9145192501e6010868100363ec403c82bb229e0a34649407980361a0431b8fb10862001c2f68425206e00e47818f0502a601e402a8fc510ce023448040799e061a0400d86370862001c0a98f07084a3c0478486111dde1e04289846f0f6a0aa200dc0210d0202cc2188b430cfe006c028821522260fec0468ced01da3b3c78b8f191cf601e415b85a10df22a92076c01b0166444c8248bc507f610c43408b430cee03b478f8f1d01ea16845f640ed8072444c0468bc5136e27540b983a4803700e434080b308622d0c33f8055084e006c3bd869d042a01e4038801d207229cc4db895920f61a1c65088ec80f33c5c78c8f151e36309c2d080788167008405986f901da412452c40b381660ecc1d680070d0203b40708bc520922e5478b8f191be23bdc082c4f90b420c6a076c0b3004204f48148940814302848a288988167001c34080ed1e0602cc0a9896481db19fc01086810b6204448788bc5123623b2059c1051e0500ee1eb858f07b5008601d811700720eb41f9802100ed00ee08b83c10d2a1a1c1e883cf15260dac1d9848307de16e405990db0d0219fc545803b01da16f478f8df31de23be473e84f90a26156c1cb81e7217903b67c59069215100ee2dc8a931e4637d477d8f1d1de639fc2ad839703ce1464026875d0da61d44384837b09fe10fc792842b086203b478b819f14d200ea08bc117076200e448780b900ed045e287803907760e8433f839f17e21a042d8859919e6139c6874113978a1ea2088c2bb229d043e7a08600808b011460c402180aa0082086c16f09d9041630f8f06820702c44aa41018a3e02aa078c96514fe04f4167834b153e25144db40ed81da0ab415187fa81db001c15091491c5d036e15782ad00c1032682484e715f62472063c90507c9030627484e3015502f64f080aa817705c405540b78d06132a05ac1d91a0102be8d38141093d02ae2a880030a99015e2c486b709e6000c29f8545036e02ac30284410d2e04442b49083112a285c02b40ab89e6151429f80030b122fe40fb82f704822e5a02fc25b0006074a00cc6bb042a02ac00c805f002e16bc838820d0b0613342af405f81560854028811901561aec80281ad00be420a056d0f1229d02ae10a86bb183a40141a381ad049a02ac082850902121f8404340ab802e021c33c8cc30a4a163426640a7983a0d2c1fe40a183da08ac3fa4097812e1bc409e40978d6e0b3404b86f10006099204bc6b71fda000c434408d83b24334053819f026a2832044c0030b6101fe4bf819c80f313fc29a87b30f7e3eea03ac0b907f601d4284906c80eb162c621868707f63074084806990420a5202cc0b702c900fe3468603041d00a6293838102ea008a010c04f07b9000e2a580030a82008401f8c2b0086109c4ac89b700520eb402c402980060084116854b0a8e00fc61583fb00d206bc2a0842712b226dc04783bb005216ac22c8a23049a0d1c045406992b226dc213804308aa1dec10d868d0d2a0e9c1234059901a016201fc07500d2000c010822d0a8e152c6158681008600fc126807880fb193c5f8403f87f6296450e803f079501e6021825500f23e2c03e8a59017609142e6407d8582296203ccced022604da03ac6bf0a96000c0348021045a0fec61586810de240144a58ced03560b0403c8cf680d300841fd808e804330ac010822d06da152c034880d1866151c2a080af0fd62012010c021000630ac34080690b7e152c13986bf01e10086615836d0a9601a413986bf101a01fc6198003136e05d4050802080d330ac2a385410a9630cc2d5800300d210dc0c983ad06da0fc403a86f913621894116814522222d6c20e407580ea16ac03483ad0d020ecc001854b07f601f45688cf680fb15042a388d90a9601fc52c86f1200a06a436885bc80f3296443f8347049a35e203ac5470a820fec2a58c330b56000c0348437032613d446c868106da0ecc1ef807f136e15bc20880a1045a2514233807500420d1c191885b0b7a45fc158843280eb067c194802080d316ac2a58c33030e151c2a0821d12fa01a433a405f849a0d1a02cc147170e0e840a384590376411a01fc3ad0b7d00c601880bc805306cc0d581bb00be066a001cc2b00060fc4406911f0b0e152c014803f011a08b43fa402980060fc4063400380b208c42a5859700ea01e41d983ad0006107c2168215045a10ac03e80291ba610cc7288061004e07d2014c029011245fc70b8ea11eba1c1c3e640898052025c6ff8f551d16039408582b1029e022204bc4ff00523f843e186fb0dc20ac40a78cff025a019408580aa80fb35ac6ad8da31b8636cc6bd86131b41))) (q (q (ReplayFast.packedGroup 6 0x40bc2e385c510ce14342e19149203223841e4802901ee03ec071809b085e02d4073838b010216f4286805101aa01148a4901911c200a410a80f70b16027479f8f4b1efa3b140268e9e813b0fec07080eb013a384a075cceb1d623a141408f3c81cf039c1de409b88aa1164073809a81c711e40a5871a81ab014407985e70151031e7348e271c3e03b473340bf840e043a054d1370115011602885e90be203cc3f484a1011500a606380290a160fcc212842b008a086c3b89018808b01440798045014a179c1218a58808b142c063805100e603dc03880fb086234040358425075a172c1f9842b178a175c1fd80bf0be626dc0e386c3064619fc12683cb10fe3a5448089d505ba0112035c05100e60eb403880f701e64124003830d04aa01ac60a90d921be02a2063c02900a210ac2c583c90456043a05fc051226e01cc07b807101f634041d680f30662305486f81c3156a02ee89b82948053014403983f3196a10ac0388387005203dc07d84311a020eb407990df079244dc05bc33101c5024604885bc8127205c131401b8d761ad400d407780ee267447b82d5133101de03b88fd059623e203bc2e1059e26b2030c685237d017e67b8cf307ce2dca022c2e900c1005646d888305d2031a007c42108560114001825d0c5a141402f80c1182241b42908077001e26d404983bf076a00541d587e9036a06b405b848c8127024c282862d00ee130405d80450006097400789b500be14848368c11084210ac07587e90fc206d40dd823d20ee10bc4d58701024602fc06a40938a0a18b40228003001e017c28e906d21d5003e049862d008a000c0078898812701dc02280030c5a062c00d40778a5e117c316800f008a000c12e842b00be1414836851d0a4210bc03b8093020a2bdc56e88d104ea03d451941058bae0414465910101162acc43a81cb020e2d1c3e987d707be1e8487d8531119d041e2fc85f7116214cc46641058bae07540828adf01ea022c55989c9020e17e42fb8a9d0a662ba2083cb470fa61f5c1ef87a121f614c4578410583aa175c13a83e70fa617e42fb810501ea43ac54c4105946214cc50f409395c22bf446a80f5146d01de210804500060974316800f018210ac22f85050bae14bc1e083fd077e0ed41c68093075640740828afd11aa01dc57c41058782453c1fe8b4b020e04140ea85b70f3d041e5a58af711a2041c4dd81d6820f041c3d3410582161f4c08281cb0bd621ea085c8b3020f02fc1c541058d5618843e987d703461cfa05ec1bb17c211e2022c0450c5a1414215822e801f003c1fd8c18801f02e41fd825d0b1618b4282919700be41b400780bd07e6310c2908255085610841de81ed23160d346a141019b3a053c72440f99e56176c74140f584064402071c30d000d030e2838100806341240ef803105d9020e061891080ef15f4356879e806b2de401a406194b603d452a4011806e19fc00890491f920d9c064401192560d2c6a0858b0cfe00dc1a0802d04a60934191808301c6330c89b86bb124601dc5bc833b0022056c03081eb05461c642d0891314ce26a44558a8d104a42d2071c02d0682162c33f805104a6093404183230696005c01b85a101c633cc4a28479136e3b0a07ac9990aae293a071c5a101c63f245bc8cf3052619aa071c5a106960d0407080ef050a1c940718e9b08f225146794083802e3a9470c8ec904b22eb4041855d0e3a2c243938f4d04fe01540708fd881e303b4761409d8b4233ca03ed0e9047e01f2016c0510b1619fc75380f1005a3d3c02a822101ea21c409e809d19120d2c12684791d96251412c887e81eb330c89b802f9912022a016c0171d4e3e0c28a802d1e860134765824d049e386c017847b013b04f41a5841508a60322026c04d0a2a342c12c87110eae1ebc21f915f0c22224423c402d809a0d4420f8f73085a0184085802d0762093c7af8e6d1d9500b60308f811c36060c016809d1d960934793819f055a267a078cf7b0cfe162c46e863701e103be1fd8cbe81db15745fd80e30f75003e316805f0792147428d800e81af194443240d38d0603ba00fc0130401005600a801e8167417c29640af83be082a050c6af141d02461ef914f073a02441b583b481230e740b78a3b01ae0db405f83b6803f007c0488268800300043d2403995fe235c13a8a388043272c5b9889b004200e203cc3f31a85007603c801d04d901e623280b516f101760578820807f1abc872803f03222a8a027c16902c626fc07e403992860ba4557400587be02e400240219a762df200dcc1120ed001e02e801b083e001c814834709ce1ea423c86851259001e00d842d000e107c2158681009e00842cb85b1007225d403c861905623c8c78786a11e3901e60168f211e26060c08580f9075a3bfa01cc681003610ac216804f00422e742d8819f000e19dc20f80391e423c4c6fc810b005a060c4ef80f9075a07ca01cc01b085a1a04010842b173a041c00340218036013c33f850f04aa017401086810072423403c80a107763f242b58bf081431a0401c8c370f523f2410480a080f301e461b8a5880f31664687404f803610ac216805d0d020ecc2d885990762107c33f824f00f2098402787a880f3001c4ee8983056204347908e811e263bfc756847d04b2290a02ec0b900ba0fe403c80210036017420f89150d06) (ReplayFast.packedGroup 6 0x367407288c505c2215a00fc00913ba005615782ad1e6e01047244013802224ec00b801e8023004400a80131e6616c46478a07044e097c4288d9c8027002400880150026021c0124013802a014405880150022426400980151ff5009687c888a802b022401280150022007400a80110012139c1a38345123a1a140d58b1c803b21441188253049a3a0c79a8f331bf60a04757401580220054001802d001e002416f801d020100b600a80031b3a00440048f2f02ae3612012c0110115003e004800f1e6e0ac4724801d811e0efa00ac01101163ccc6ce82151e52002479a8c49225e37ec3d787b704a6023c36386e109ce40a472491651f360072008c009002200b46fd80251b3a088c00a4025802200dc0188ffb004900c610b867f1d0500b6004824f04a600f40478ee9147e39241a182ad13da08947fd8f32804b16c400fcc8f140d004688d82571e5208540f681ef003e08b41188e83014601f46ce8047187e1c5c38a86e10e3e1ca4008824f13fa09843f0826301f206d40e74011801237ec80980e50022019200fc01f049e094c0448c8f1dd228fc1a18ac0803f3ca412b8f330a2608546fd801f04563a0c61f87110f5e0aa479a401f9e663ca46ce8c491e6900767948d9d009216d4797401581ca222a008c27f05aa0b8444e4009a32e0fec028822b0b163a0c6478009049e094c7578bfd1dd2412412c8343145500262c58c8f1e6601441158e8303de3cd46fd90dd05023abc1dc824d13d641246184007802a19fc00f80430b5a208402880250d02330c3b48131085a00240038253002235040b38325003a2de44ee82970f96275a008c50f002a010c018842d003e00943408cc3026219fc2d6882100a20024003825307761da423b802d13b244dc008832307462de401a82970066275c06f83150bea09d450d402d803e19fc02185ad00d1001e003898f09ce0c7200fc6810b6200b433f8031003e2ff4045401f80a200b401887a916f2007c045402d802a19fc216841f008643c401680b921ba2a1c8248a4b06f211e40918323128a2ee201ac0910e320ac421680c680673a3c7b58f6901da3ae2016c01521e219fc018809308f2251448e40158d02009431b8033002a2f1405c82bb114a04f200ac04300a2022401980150d02009431b80311f8a3f645bc801f16f2014433f803500763a6c7bc80f1005900d6047803504a900ee01d8f771cc23b0474b85a50562332a01dc61901064482019c6810cfe00540188f651d6e3a340768f66802b0144018803b16f23f6400f8033002a23b201dc0510cfe005434080250c6e01c408989b7128a2962019c6810b61005634085b1006643c434080250c6e010c2d689b7060e115c303892708ce1a1434a8427183a244400a89d6806743c434080250c6e010c02a8fc50b5a26dc1bc80b905fe10445254031849a0094340850f006218dc33f824f008616c41dd856b01322fc40648a58806319fc12680070d0216c412780250a1e010c20f842d0776067c33b856b01322fc40189049061a0c7c8a08d4319e230c406d8077068632044a9804b069100c62878025049e0934216819f0cee010c1dd856b0b5a107c33f80070d0216c47e28be1006243c4273847880630c3418f8318804b00c4012813c806300943c08431085617b434080310b22022a018c24f049a067c18e8006804b1a04215850f125610c4212878100660c8c0148253008600947e29137006100a68a48d2d13550096340850f086210940148781006616c4129824d1a8224ac215866b004a184489b810f200e06a40d687f3007602b403d85bd018e3d147b08edd02a61fda012c50f0f02010c2188425005200cc126809304a624ac21586812032086c01885b100be16c4012807a806724ac50984e7068e0f2480c868505860322014c42b21e23ec426284c70faa40fc34181a9229202dc39d8304804703cc011867f04c2022c022845f0052162c07b8051004618dc1fc89b707e600cc23380ef04aa01cc07980fb07f63504191801102da2ee415882a51a95011601480450b1603cc0118cc30cf202a2019c6f900a201c44d88fd10292103c0194045827a0fcc1fc802307be018c2508b651a82014c0228add1382256c571837114ed014e50a8919146628e41b88990808b0fe42508d4107be03ec1a28323009a0114027c3fb12c60ba453e404d95522be2022c3f9008a06244b0404581f60d141918d4109420f7c0228967128624a469d88fe808b307434280fb068a0c8c6a080510942008c03980f707be063413582dd0f321d9c8a3838d008a272c5478d3b14a501161ff8b1c8047008c02880fb01e6046c4df823f011603ec0264023805203cc07d8023008a35040274045804600a407980fb008a04cc027c1b9086d011601180290b1618dc02883f9011602941fd86c32251008e01180f700a201c403983ad07ea02d41b580fb01e60fcc02280290b1619fc02780b31986099c300824d00d5013e07d80f300a201cc1f9804507f211e45c48a59009b09341a240458d9a0252011c023049a4124045402380a200a40f783f900e201cc07980fb048208fc1968023009e014c08d8b8b008a175434a83590379011660e802900a2162c346868f0ffe18cc52c40298cfe0354022802900a201c403980f7205e171c2e2886717a20fe4079805100e60934038804501aa)) (q (ReplayFast.packedGroup 6 0xbe4403873901d2298a004c341176a0b84004400d83da07bc0ff807c800700040458589000616bc87b80010116000c2798a58800300041e3800100061052000c0150696005c008800d0002007200bc011001a00040f18024802b00440008015002e078c53d4011800219040084015a1ea42bc00a4017800229ec0068001002e29dc4518a7d14be29fc0108a53018a062c0e6857d0d52267c540815d0c7e00aa006c0011b0a258432081e3003624a2000c001003e0034320801b003e0034320800102520b3c00fc001066624a4011864114a5000600f892909ce401c0e281c9002e12cc8a7800d12560c8c53b88a314be267c3208a81018a057452980011529007e27381c912560c8c00f896310c2250c47f8d3f12cd007e00686410392007c16789ae803f003432084e7064624ac00b84b3229e0b3c5508d3b151d005e006885f002e007c0f18a7b12c200961678a9a803f005c006885f003e226a011c2dd14fd007e00f801a8043441c5b9401f952e007654d82dd15f1006e5b48964802f0034840823521c6217c259801b002e0ae400e824d09cd006e25987191136072449582da802f003442f8017059e22c200bc00d10be438c00b84b307ce006c00ec92b1a82008200dc00d10be438c00b81c912560b3c55089af1a7e2a3a00bc2cf15390036006892b00710036006801186960052006c6a71b0a07441998d410022049c1748499002e139c191800d103e34ec83a86a3050e16947e58a9c802f2b4c5b3401595ee24f4468401190ea272413a8990801b2ab445d8275144900264a8896304fa2182003c0b9001603fc005800d000e0022006c35f01720efc005c00d0036002c0f785ff065a0052005c0b900160ef405c802302ca00440f7800c8023007400f809900f20044006c00d10d1004627580170022008c05c8bcd18860034196893504960924329873b21c1007e00e84eb022a005200ec0110172008c5e68017001a13d400e85c70fe601e45d48254803b004405c84f500462f3400b800d0016400c03c825506620c242e98ced0875004605c800b077a02e4277801d0ca2008c5e68c6921b244d400b83f907f600340ed86c30ac6002c1f983a30022069c21a897707c6336a008c43d002210ea00ec0b90046005c006801d04aa0594198401d8172002c4f14017802e17b400dc00d0279005e00b824d0ced005e1e2908f002b022c006d04903be008c05c80fd019e03346218017226e005400583f907be038460e84a10d0a3504191801b060e047c026804f03da2f6c0108925058a00346dd8a750052419446e88130b39006e6a084a103be008c6218bcd02fe005c00a83f907be2994119811e802f005400b821503be008c8248c1d0d0a094c6218bcd1fee02bc162820509c213ac191812103e1005689b83fb0aa614241fd9049183a02ac00d851f04a60fe460e86850046310c0ef80fd1a8207b45ed892500160dba009c593214100462398cda801f1e24242400b8766003c1d683f5001e0ecc1f983f900460fec00580a7226e004c62186850fba2994033400b852a0fec01183f30df2003c1fc83b31886273402e8109085605ec308841f001600441fd8015044a168450380a5011500567bf8dbf1cce0b4c7b74011801e107c1d683b300462f3424580590021004e1d98023179a003c20f850f07e60fe40ef9137034209bc06080bc80230fe42de400f801e02ec0078a590046016400783f907be412425083230041003e00785070766008c1fd810918861b5a007c00f0c0a0fcc1f186f920fa40c432d80bf0c6e10c42eb8f41206e008c89b83ad07f20fec0218d07099a2d5406b806f061a0cc411a808d14f22bb44b0895f0ab2250a007c3f307c60ecc1d6802307f604f40ef80a709422f3462180fd0d0a1a0c06680cf058a123c66d80432292003421b400b801e04f4009800f00160ecc1f9802307f6077c0538ff7188603f434280cf0022116c37c8211046605da008c3b300462f341d683f307f6029c341848f0942004c008800f07f226dc2de8f748027003c0058d3107660fcc1fc802307f611e420f8c4d1886296405386850fba299411989a08023008c02c400f8046003c005863708622a2481b8d3107660eb41fc8bcd091e2e6c00883911201004670a8dc100223d6a007c00f001610ac050400f8016003c2158cc2801f10b400583b307e6008c89b800f0766008c5e68b9b1a620fe44798239121a255c0a78e68801f10b489b823314ca10ac5e68b9b001e08a40c0834301b62672007c24d08fd002e0058075226e0fec084802e8017008c1d98c431a620eb41fc80e10016003c061851d0fba0c1c7a48dbd1eb238447448e99004e021404f86e50dce1c4436d82ab00ca0b748e34011810a01b2005c5070015003e28380aa8013004400480dd049e0efa004c0110026162c28480091276040a004c0130b1636741118f35045a3a0c0238009001e00547978ee902ae094c1268dfb20263abc0728bad18a60192004c013045a3a0c001858b1b3a00244ee802d04a609346fd8eaf01ca0cda009c5b1077e093c00880dd191e004c00f8009004a00746ce80e51bf6094c0478ee90202005416f401d8012214400e802d89ce0d1c1a28061123900961a58d411256002445588ef10f6239c00a8d3b1dd20c8c45e401f8026323c00489dd003e3ba41298dfb003a) (ReplayFast.packedGroup 4 0x400580032092022c068800501fe347c33f9101000d001605c800080070004001808b01a2155400080030116002c84e80050662001c2c9813f2102446c06c825106fe120409e803f2201001e15d8006800b001c06883fb2142004c11e8bfd0222002c0f08d1f0cce016c2fe400380020d2c0ef8005000d000600680010006002435f86f114260d2c49583230536003c00c82e6801f2cac1ef8fb70ded0036000800914262bac12688088013000400182650002022c35b90710116000402b845f001a032c2c480030a7e15140ce807f0c96034c00480971f8216f400b80150d4e12ec008879906aa20c40078840802f230444582eb10c100565028277157d004600080030b2e004413b880f131228244fc4011907a0f4c4dc400d80020a2c04540098002000c5058ac504ee235a000c001052a000413c800d0115000600480010022222c13a89e7127242bc0e489ef069624ac2b28b2a8023002413d8087215e22ec1a5892b1a82234446b8875002208d489c880a8023350443a892b11ae0d2c46890af117642048a78d3b114500260048843108a2b040008a07010e42bc5568011210224ac57f834b1a822bdc8a78807139100460048ac10002281c04390af155a234c11a884510860d2c4958d4115ee2bfc4e4831702ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25778 : (runProg 6 (evenMask 217) (s25778,get4 s25778 0) p25778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h36 h76 h82 h86 h88 h90 h100 h102 h106 h110 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4136 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z949,(R (R Z5271 u36 36) u100 100),Z949,Z949⟩,⟨Z2096,Z6244,Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z7015,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z194,Z4769,Z194,Z194⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2304,Z6506,Z2304,Z2304⟩,⟨(R u63 Z3247 63),Z7352,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4916 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1494,(R (R Z5788 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2547 49),Z6635,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7712,Z3451,Z3451⟩⟩,⟨⟨Z688,(R Z5056 u76 76),Z688,Z688⟩,⟨Z1811,Z6032,Z1811,Z1811⟩,⟨(R u63 Z2826 63),Z6778,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3722,(R (R Z7851 u110 110) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z5440,Z980,Z980⟩,⟨(R u106 Z2165 106),(R Z6279 u110 110),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3092,Z7065,Z3092,Z3092⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4815 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u28 Z1289 28),(R (R Z5616 u36 36) u100 100),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2401,Z6543,Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R Z7394 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4965 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1526 u22 22),Z5864,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2624 113),Z6663,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R Z7729 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R Z723 u110 110),(R Z5107 u90 90),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 Z1901 102),Z6075,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2872 24),(R Z6852 u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4571 u36 36) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 Z1053 86),Z5497,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2191,Z6323,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z7124 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4849 u36 36) u100 100),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1388 u92 92),(R (R Z5714 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2497,Z6574,Z2497,Z2497⟩,⟨(R u127 Z3300 127),Z7480,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4991 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,Z5967,Z1606,Z1606⟩,⟨Z2680,(R Z6700 u110 110),Z2680,Z2680⟩,⟨Z3620,(R Z7766 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5149 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6107,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z6879 u110 110) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩⟩,⟨⟨⟨Z139,(R (R (R Z4741 u36 36) u76 76) u100 100),Z139,Z139⟩,⟨(R Z1176 u88 88),(R Z5524 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,Z6419,Z2248,Z2248⟩,⟨Z3196,Z7164,Z3196,Z3196⟩⟩,⟨⟨Z353,Z4894,Z353,Z353⟩,⟨(R u28 Z1406 28),(R (R Z5766 u36 36) u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u113 Z2525 113),Z6607,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z7626,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6000,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),Z6730,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,(R Z7819 u110 110),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z793 79),(R Z5208 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2038,Z6148,Z2038,Z2038⟩,⟨(R Z2990 u42 42),Z6931,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4176,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z960,(R (R Z5275 u36 36) u100 100),Z960,Z960⟩,⟨(R Z2108 u42 42),Z6255,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3057 127),Z7021,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4773,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1236,(R Z5577 u90 90),Z1236,Z1236⟩,⟨(R Z2342 u110 110),(R Z6520 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3251 127),Z7365,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4920 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,Z5826,Z1499,Z1499⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6640 u110 110),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3460,(R Z7716 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z694,(R (R Z5063 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1815 u100 100),Z6042,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6791 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z990 28),(R (R Z5454 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u106 Z2172 106),(R Z6287 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3108,Z7081,Z3108,Z3108⟩⟩,⟨⟨(R u86 Z276 86),(R Z4822 u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1295,Z5660,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6552,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7422,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u86 Z1540 86),Z5870,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,Z7734,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z742 79),(R Z5112 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z6084,Z1911,Z1911⟩,⟨Z2891,Z6863,Z2891,Z2891⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4588 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,Z5506,Z1064,Z1064⟩,⟨Z2204,(R Z6336 u110 110),Z2204,Z2204⟩,⟨(R u127 Z3154 127),Z7130,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4858,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,Z5730,Z1393,Z1393⟩,⟨(R Z2503 u110 110),(R Z6587 u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3319,Z7487,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z557 79),(R Z4998 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1656 u88 88),Z5978,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2688,Z6707,Z2688,Z2688⟩,⟨Z3637,(R Z7789 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5154 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,Z6125,Z2001,Z2001⟩,⟨(R u113 Z2947 113),(R Z6883 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4748 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,(R Z5531 u90 90),Z1181,Z1181⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6436 u110 110),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3202,(R (R Z7168 u110 110) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u24 Z369 24),Z4899,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u28 Z1410 28),(R (R Z5776 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u113 Z2530 113),(R Z6615 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7690,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z647 79),(R Z5030 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6012,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2744 113),Z6742,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R Z7827 u110 110),Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5221,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6156 u110 110),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u106 Z2997 106),(R Z6967 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u81 81),(R Z5419 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u106 Z2113 106),Z6264,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,(R Z7029 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z226 65),(R Z4799 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,(R (R Z5598 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z7384 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4952 u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z5835,Z1504,Z1504⟩,⟨Z2594,(R Z6646 u118 118),Z2594,Z2594⟩,⟨Z3498,(R Z7721 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z703,(R (R Z5092 u36 36) u100 100),Z703,Z703⟩,⟨Z1886,Z6062,Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R Z6816 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4475 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1012 82),(R (R Z5467 u36 36) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u106 Z2182 106),Z6292,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3118,(R Z7105 u118 118),Z3118,Z3118⟩⟩,⟨⟨Z284,(R (R Z4828 u36 36) u100 100),Z284,Z284⟩,⟨(R u28 Z1304 28),Z5696,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6559,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7449 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4977 u76 76) u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1549 u90 90),Z5890,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2652,Z6680,Z2652,Z2652⟩,⟨Z3555,(R Z7750 u110 110),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z746 79),Z5126,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1957 102),Z6091,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6868,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4720,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1110 86),(R Z5510 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2223,(R Z6343 u118 118),Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R Z7148 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4864 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 Z1398 28),Z5748,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u49 Z2510 49),(R Z6594 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z7585,Z3325,Z3325⟩⟩,⟨⟨Z580,(R (R (R Z5002 u36 36) u76 76) u100 100),Z580,Z580⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5990,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),Z6713,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3644,(R Z7799 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z765 15),Z5167,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2009,Z6132,Z2009,Z2009⟩,⟨(R u113 Z2956 113),Z6895,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨Z173,Z4756,Z173,Z173⟩,⟨(R u24 Z1190 24),(R Z5539 u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2269 106),Z6447,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7172 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z383,Z4903,Z383,Z383⟩,⟨(R u28 Z1414 28),(R (R Z5780 u36 36) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2535 113),Z6620,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3403,(R Z7701 u110 110),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z658 79),(R Z5047 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z6019,Z1783,Z1783⟩,⟨(R Z2775 u22 22),Z6747,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3696,(R (R Z7838 u110 110) u118 118),Z3696,Z3696⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5232 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z2059 102),(R Z6164 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u106 Z3008 106),Z6987,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4369 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z976 24),(R Z5428 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2125,Z6272,Z2125,Z2125⟩,⟨(R u28 Z3086 28),Z7035,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u65 Z239 65),Z4811,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5609 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2364,Z6538,Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z7390 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1512,Z5857,Z1512,Z1512⟩,⟨(R u49 Z2610 49),Z6652,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R Z7725 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R Z719 u110 110),(R Z5102 u90 90),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1896 u38 38),Z6067,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,(R Z6837 u118 118),Z2860,Z2860⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4504,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u22 22),(R (R Z5472 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2186 106),Z6314,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3122 u92 92),Z7120,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4836,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u28 Z1349 28),(R (R Z5709 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2467,(R Z6564 u118 118),Z2467,Z2467⟩,⟨(R u127 Z3296 127),(R Z7470 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z512,(R (R (R Z4981 u36 36) u76 76) u100 100),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5956,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6691 u110 110),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3595,Z7760,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5138 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6096 u118 118),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2912,(R Z6874 u110 110),Z2912,Z2912⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4737 u76 76) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),(R Z5519 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨Z3185,Z7155,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z343 79),Z4880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1402 28),(R (R Z5762 u36 36) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u49 Z2515 49),Z6600,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z7604,Z3351,Z3351⟩⟩,⟨⟨Z587,(R Z5011 u76 76),Z587,Z587⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5995,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z6726,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3651,(R Z7810 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z786 79),Z5188,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2027,Z6140,Z2027,Z2027⟩,⟨Z2978,Z6926,Z2978,Z2978⟩,Z3866⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4764,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1200 24),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6496,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R (R Z3229 u110 110) u118 118),Z7331,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z394,(R Z4908 u76 76),Z394,Z394⟩,⟨Z1471,(R (R Z5784 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2542 49),Z6627,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z7708 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z671,(R Z5052 u76 76),Z671,Z671⟩,⟨(R Z1789 u36 36),(R Z6024 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6774,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3703,Z7847,Z3703,Z3703⟩⟩,⟨⟨Z940,(R (R Z5248 u36 36) u100 100),Z940,Z940⟩,⟨(R u102 Z2071 102),Z6168,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3025 63),Z6991,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4081 u36 36) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4140,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R (R Z5272 u36 36) u100 100),Z950,Z950⟩,⟨(R Z2104 u42 42),Z6250,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3050 127),Z7017,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4770 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5562 u90 90),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2317,Z6507,Z2317,Z2317⟩,⟨(R u127 Z3248 127),Z7355,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4917 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1495,Z5823,Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6636,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩,⟨⟨Z689,(R Z5059 u90 90),Z689,Z689⟩,⟨(R Z1812 u100 100),Z6038,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),Z6787,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3725,(R Z7852 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4409 u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u28 (R u24 Z987 24) 28),Z5441,(R u28 (R u24 Z987 24) 28),(R u28 (R u24 Z987 24) 28)⟩,⟨(R u106 Z2166 106),(R Z6280 u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3099,Z7067,Z3099,Z3099⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u28 Z1291 28),Z5639,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6547,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7395 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z455,(R (R Z4966 u76 76) u90 90),Z455,Z455⟩,⟨(R u86 Z1528 86),Z5867,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2632 113),Z6664,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z7730 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z728 15),(R Z5109 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1905 102),Z6079,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2874 24),(R Z6859 u110 110),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3763⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4577 u36 36) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 Z1057 86),Z5500,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2197,Z6328,Z2197,Z2197⟩,⟨(R u127 Z3151 127),Z7125,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4855,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u92 92),(R (R Z5715 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2498,Z6575,Z2498,Z2498⟩,⟨Z3316,Z7482,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u28 (R u24 Z1617 24) 28),Z5968,(R u28 (R u24 Z1617 24) 28),(R u28 (R u24 Z1617 24) 28)⟩,⟨Z2682,(R Z6702 u118 118),Z2682,Z2682⟩,⟨Z3632,(R Z7768 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5151 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,Z6108,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z6880 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R Z4743 u76 76),Z141,Z141⟩,⟨(R Z1177 u88 88),(R Z5526 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2249,Z6422,Z2249,Z2249⟩,⟨Z3197,(R Z7165 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u24 Z359 24),Z4896,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u28 Z1407 28),(R (R Z5767 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 Z2526 113),Z6608,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R Z7629 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6002,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2738 113),Z6737,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,Z7822,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z794 79),Z5209,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2039,Z6151,Z2039,Z2039⟩,⟨(R Z2991 u42 42),Z6940,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4184,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u81 81),(R (R Z5276 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2109,Z6256,Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z7023 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4774 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R Z5581 u90 90),Z1259,Z1259⟩,⟨(R Z2343 u110 110),Z6524,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7373 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4923 u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z5827,Z1500,Z1500⟩,⟨(R u113 Z2575 113),Z6642,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,Z7717,Z3462,Z3462⟩⟩,⟨⟨Z695,Z5070,Z695,Z695⟩,⟨Z1817,Z6044,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6807,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4432 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z999 82),Z5461,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u106 Z2176 106),(R Z6288 u118 118),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3109,Z7096,Z3109,Z3109⟩⟩,⟨⟨(R u86 Z281 86),(R Z4823 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1298,Z5662,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6555 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7442 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4974 u76 76) u90 90),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u86 Z1541 86),Z5871,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2636 113),(R Z6675 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3550,Z7741,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z743 79),(R Z5114 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R Z6087 u110 110),Z1923,Z1923⟩,⟨Z2902,Z6864,Z2902,Z2902⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4696,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1075 u81 81),Z5507,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2210,Z6338,Z2210,Z2210⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4860 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1395 28),Z5741,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2504 u110 110),(R Z6588 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3320,(R Z7488 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z562 u76 76),(R Z4999 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5980,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2691,Z6708,Z2691,Z2691⟩,⟨Z3639,(R (R Z7792 u110 110) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5155 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2002,Z6127,Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6890,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4749 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1187 24),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6440,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3203,(R Z7169 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u24 Z370 24),Z4900,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u28 Z1411 28),(R (R Z5777 u36 36) u100 100),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2531 113),(R Z6616 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,(R Z7695 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z648 79),(R Z5032 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6015 u110 110),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2745 113),(R Z6744 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,(R (R Z7828 u110 110) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2054 u38 38),Z6159,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3002,Z6970,Z3002,Z3002⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4313 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),(R Z5420 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u106 Z2115 106),Z6266,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3073,(R Z7031 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z227 65),Z4800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1277,Z5605,Z1277,Z1277⟩,⟨Z2351,Z6534,Z2351,Z2351⟩,⟨(R u127 Z3256 127),Z7387,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4953 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,Z5853,Z1506,Z1506⟩,⟨(R u49 Z2597 49),(R Z6647 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7722,Z3500,Z3500⟩⟩,⟨⟨Z708,Z5099,Z708,Z708⟩,⟨(R Z1892 u38 38),Z6063,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),Z6817,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4484,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5469 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6310,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3119 u92 92),Z7106,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u86 Z285 86),Z4832,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1307,Z5700,Z1307,Z1307⟩,⟨Z2454,Z6560,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7464 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4978 u76 76) u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5930,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6683 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3560,Z7751,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z747 79),Z5127,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1963 102),Z6092,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6870 u110 110),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4731,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2224,(R Z6344 u118 118),Z2224,Z2224⟩,⟨(R u127 Z3166 127),Z7151,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4865 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1399 28),Z5750,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u49 Z2511 49),(R Z6595 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z581 28),(R Z5008 u76 76),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5991,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u100 100),Z6715,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3645,Z7802,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z766 15),Z5184,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,Z6135,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z6897 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩⟩,⟨⟨⟨Z179,Z4757,Z179,Z179⟩,⟨(R u24 Z1191 24),(R Z5540 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2271 106),Z6448,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3225 u118 118),Z7304,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z386,(R Z4904 u76 76),Z386,Z386⟩,⟨Z1447,(R (R Z5781 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6622 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7702,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R Z5049 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),Z6020,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6764,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3697,(R Z7842 u118 118),Z3697,Z3697⟩⟩,⟨⟨Z917,(R Z5234 u90 90),Z917,Z917⟩,⟨(R u102 Z2060 102),Z6165,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3013 u90 90),(R Z6988 u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4065 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z977 24),(R Z5430 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2128,Z6274,Z2128,Z2128⟩,⟨(R u28 Z3087 28),(R Z7036 u118 118),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z244,Z4812,Z244,Z244⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5613 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6539,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3260 127),Z7391,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4962 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1513,Z5859,Z1513,Z1513⟩,⟨(R u113 Z2621 113),Z6656,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7726,Z3517,Z3517⟩⟩,⟨⟨(R Z720 u110 110),(R Z5103 u90 90),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨(R u24 Z2863 24),Z6838,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),Z5484,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6316,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3123 u92 92),Z7121,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4839 u36 36) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u28 Z1350 28),(R (R Z5711 u36 36) u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2477,Z6567,Z2477,Z2477⟩,⟨(R u127 Z3297 127),(R Z7475 u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4987 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5959,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6692 u110 110),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3596,(R Z7761 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z751 79),Z5145,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6099,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u49 Z2920 49),Z6875,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4738 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1135 24),(R Z5520 u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2240,Z6411,Z2240,Z2240⟩,⟨Z3191,(R Z7156 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z344 79),Z4881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1403 28),(R (R Z5763 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u49 Z2518 49),Z6602,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7611,Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R (R Z5013 u36 36) u76 76) u100 100),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5996,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6727 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R (R Z7813 u110 110) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z787 79),Z5190,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2028,Z6143,Z2028,Z2028⟩,⟨(R Z2986 u42 42),Z6927,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4765,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1201 24),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2295,Z6499,Z2295,Z2295⟩,⟨(R u63 Z3232 63),Z7348,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z397,(R Z4909 u76 76),Z397,Z397⟩,⟨Z1478,(R (R Z5785 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,Z7709,Z3418,Z3418⟩⟩,⟨⟨Z679,(R Z5053 u76 76),Z679,Z679⟩,⟨Z1791,Z6027,Z1791,Z1791⟩,⟨Z2806,(R Z6775 u110 110),Z2806,Z2806⟩,⟨Z3704,(R Z7848 u118 118),Z3704,Z3704⟩⟩,⟨⟨Z941,Z5255,Z941,Z941⟩,⟨(R u102 Z2072 102),Z6234,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3031 63),Z6994,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4152 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,(R (R Z5273 u36 36) u100 100),Z951,Z951⟩,⟨(R Z2105 u42 42),Z6252,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3051 127),(R Z7018 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4771,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5563 u90 90),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2318,Z6515,Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z7358 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4918 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1496,Z5824,Z1496,Z1496⟩,⟨(R u113 Z2569 113),(R Z6638 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R Z7714 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z690,Z5061,Z690,Z690⟩,⟨(R Z1813 u100 100),Z6039,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),Z6788,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3726⟩⟩,⟨⟨⟨Z35,(R Z4411 u90 90),Z35,Z35⟩,⟨(R u28 (R u24 Z988 24) 28),(R (R Z5444 u36 36) u100 100),(R u28 (R u24 Z988 24) 28),(R u28 (R u24 Z988 24) 28)⟩,⟨(R u106 Z2170 106),Z6282,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3100,Z7071,Z3100,Z3100⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4818 u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u28 Z1292 28),Z5650,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6548,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z7396,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R (R Z4967 u76 76) u90 90),Z459,Z459⟩,⟨(R u86 Z1534 86),Z5868,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2633 113),(R Z6667 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3545,Z7731,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z731 15),(R Z5110 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),Z6080,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2875 24),(R Z6861 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3764⟩⟩,⟨⟨⟨Z88,(R (R Z4579 u36 36) u100 100),Z88,Z88⟩,⟨(R u86 Z1058 86),Z5502,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2198,Z6332,Z2198,Z2198⟩,⟨(R u127 Z3152 127),(R Z7126 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4856,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),(R (R Z5716 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2501 u110 110),Z6580,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3317,(R (R Z7484 u110 110) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),(R Z4994 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5970,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2684,(R Z6703 u118 118),Z2684,Z2684⟩,⟨Z3633,(R Z7778 u110 110),Z3633,Z3633⟩⟩,⟨⟨Z758,(R (R Z5152 u36 36) u100 100),Z758,Z758⟩,⟨Z1989,Z6112,Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R Z6881 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩,⟨⟨⟨Z162,(R Z4745 u76 76),Z162,Z162⟩,⟨(R Z1179 u88 88),(R Z5527 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2252,Z6428,Z2252,Z2252⟩,⟨Z3200,Z7166,Z3200,Z3200⟩⟩,⟨⟨(R u24 Z365 24),Z4897,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u28 Z1408 28),(R (R Z5774 u36 36) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u113 Z2527 113),Z6611,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z7631,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6003,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),Z6740,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7824,Z3670,Z3670⟩⟩,⟨⟨(R Z810 u76 76),Z5210,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2040,Z6152,Z2040,Z2040⟩,⟨Z2992,Z6941,Z2992,Z2992⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4208,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z965 u81 81),Z5311,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u106 Z2110 106),Z6260,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3062 127),Z7026,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4781,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,(R Z5585 u90 90),Z1260,Z1260⟩,⟨(R Z2344 u110 110),(R Z6527 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3253 127),Z7378,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1501,Z5828,Z1501,Z1501⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6643,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3465,Z7718,Z3465,Z3465⟩⟩,⟨⟨Z697,(R Z5088 u90 90),Z697,Z697⟩,⟨Z1871,Z6051,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6814 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1000 82),Z5462,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u106 Z2177 106),Z6290,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3111,Z7100,Z3111,Z3111⟩⟩,⟨⟨(R u102 Z282 102),(R Z4825 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u28 Z1300 28),(R (R Z5669 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6556 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z7443,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4975 u76 76) u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1542,Z5872,Z1542,Z1542⟩,⟨Z2645,(R Z6676 u110 110),Z2645,Z2645⟩,⟨Z3551,Z7748,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z744 79),Z5116,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1951 102),(R Z6088 u110 110),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2906 u118 118),(R Z6865 u110 110),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5508,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2212,Z6340,Z2212,Z2212⟩,⟨(R u127 Z3163 127),Z7144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4862 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1396 28),Z5744,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2505,Z6590,Z2505,Z2505⟩,⟨Z3322,Z7578,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z573 28),(R Z5000 u76 76),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨(R Z2694 u100 100),(R Z6711 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3641,Z7795,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5156 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2004,Z6128,Z2004,Z2004⟩,⟨(R u113 Z2953 113),Z6893,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4750 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1188 24),(R Z5537 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2265 u42 42),(R Z6444 u118 118),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3210,(R Z7170 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u24 Z372 24),Z4901,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u28 Z1412 28),(R (R Z5778 u36 36) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u113 Z2532 113),Z6618,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z7697,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z656 79),(R Z5033 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6016 u110 110),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2750 u118 118),Z6745,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3690,(R Z7829 u110 110),Z3690,Z3690⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5224 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6160,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u106 Z3003 106),Z6985,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4315 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R (R Z5421 u36 36) u90 90) u100 100),Z970,Z970⟩,⟨(R u106 Z2116 106),Z6267,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3082,(R (R Z7032 u110 110) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z237 65),Z4802,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z5606,Z1280,Z1280⟩,⟨Z2352,Z6535,Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z7388 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4954 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,Z5854,Z1507,Z1507⟩,⟨(R u49 Z2598 49),(R Z6648 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,(R Z7723 u110 110),Z3501,Z3501⟩⟩,⟨⟨Z709,Z5100,Z709,Z709⟩,⟨(R Z1893 u38 38),Z6064,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z6834,Z2855,Z2855⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5470 u36 36) u100 100),Z1023,Z1023⟩,⟨(R (R u106 Z2184 106) u110 110),Z6311,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3120 u92 92),Z7118,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u86 Z287 86),Z4834,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1341,Z5705,Z1341,Z1341⟩,⟨Z2465,(R Z6562 u118 118),Z2465,Z2465⟩,⟨(R u127 Z3294 127),Z7467,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4979 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5954,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2669,(R Z6684 u118 118),Z2669,Z2669⟩,⟨Z3589,(R Z7752 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),Z5135,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6094 u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R Z2910 u88 88),(R Z6872 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4733 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5517 u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2236,Z6348,Z2236,Z2236⟩,⟨Z3175,Z7152,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4866 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1400 28),Z5751,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u49 Z2513 49),(R Z6596 u118 118),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3327,Z7590,Z3327,Z3327⟩⟩,⟨⟨(R u28 Z582 28),(R Z5009 u76 76),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u100 100),Z6716,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3647,(R Z7804 u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z767 15),Z5185,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2024,Z6136,Z2024,Z2024⟩,⟨Z2961,(R Z6899 u118 118),Z2961,Z2961⟩,Z3861⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4758 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1192 24),(R Z5541 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2274,Z6494,Z2274,Z2274⟩,⟨(R (R Z3227 u110 110) u118 118),Z7321,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z390,(R Z4906 u76 76),Z390,Z390⟩,⟨Z1452,(R (R Z5782 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6623 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3413,(R Z7703 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z660 79),(R Z5050 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1787 u36 36),(R Z6022 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6768,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3699,(R (R Z7844 u110 110) u118 118),Z3699,Z3699⟩⟩,⟨⟨Z938,(R (R Z5237 u36 36) u100 100),Z938,Z938⟩,⟨Z2065,Z6166,Z2065,Z2065⟩,⟨(R u63 Z3019 63),Z6989,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4067 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4389 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z978 28),Z5432,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2135,Z6276,Z2135,Z2135⟩,⟨(R u28 Z3089 28),Z7057,(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨Z247,(R Z4813 u90 90),Z247,Z247⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5614 u36 36) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6540,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3261 127),(R Z7392 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4963 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,Z5860,Z1516,Z1516⟩,⟨(R u113 Z2622 113),(R Z6659 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,(R Z7727 u110 110),Z3519,Z3519⟩⟩,⟨⟨(R Z721 u110 110),(R Z5104 u90 90),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u102 Z1899 102),Z6070,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2870,Z6841,Z2870,Z2870⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4513 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 Z1051 86),Z5486,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6319,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3127 63),Z7122,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4846,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1382,(R (R Z5712 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2478,Z6568,Z2478,Z2478⟩,⟨(R u127 Z3298 127),Z7478,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4988 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5960,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2673 u36 36),(R (R Z6695 u110 110) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3604,(R Z7763 u110 110),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z753 79),Z5146,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6100,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6876 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4739 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1136 24),(R Z5521 u90 90),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2241,Z6412,Z2241,Z2241⟩,⟨Z3194,Z7157,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),Z4890,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1404 28),(R (R Z5764 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u49 Z2521 49),Z6603,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3353,(R Z7614 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5998,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6728,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,(R Z7814 u110 110),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z788 79),Z5191,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,Z6144,Z2029,Z2029⟩,⟨(R Z2988 u42 42),(R Z6928 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4766,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1202 24),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2300,Z6500,Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z7349 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4910 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1479,(R (R Z5786 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u49 Z2544 49),Z6631,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z7710 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z684,(R Z5054 u76 76),Z684,Z684⟩,⟨Z1808,Z6028,Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6776,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3706,(R (R Z7849 u110 110) u118 118),Z3706,Z3706⟩⟩,⟨⟨Z943,(R (R Z5258 u36 36) u100 100),Z943,Z943⟩,⟨(R Z2081 u100 100),Z6236,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3036 63),Z7008,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4172,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,(R (R Z5274 u36 36) u100 100),Z952,Z952⟩,⟨(R Z2107 u42 42),Z6254,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3056 127),(R Z7020 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4772,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R Z5573 u90 90),Z1235,Z1235⟩,⟨Z2339,(R Z6519 u110 110),Z2339,Z2339⟩,⟨(R u127 Z3250 127),Z7359,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R Z4919 u76 76),Z406,Z406⟩,⟨Z1497,Z5825,Z1497,Z1497⟩,⟨(R u113 Z2570 113),(R Z6639 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,Z7715,Z3458,Z3458⟩⟩,⟨⟨Z691,Z5062,Z691,Z691⟩,⟨(R Z1814 u100 100),Z6040,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),Z6790,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4420 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z989 24),Z5452,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u106 Z2171 106),(R Z6286 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3105,(R Z7078 u110 110),Z3105,Z3105⟩⟩,⟨⟨Z275,(R Z4821 u90 90),Z275,Z275⟩,⟨Z1294,(R (R Z5653 u36 36) u100 100),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6551,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7397 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z471,(R (R Z4968 u76 76) u90 90),Z471,Z471⟩,⟨(R u86 Z1535 86),Z5869,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2634 113),(R Z6668 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3546,(R Z7732 u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z741 15),(R Z5111 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1907 102),Z6083,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u24 Z2878 24),Z6862,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4584 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1059 86),Z5504,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2203,(R Z6335 u110 110),Z2203,Z2203⟩,⟨(R u127 Z3153 127),Z7127,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4857,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1392 u92 92),Z5726,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2502 u110 110),Z6584,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3318,(R Z7485 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),(R Z4997 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5972,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2686,(R Z6704 u118 118),Z2686,Z2686⟩,⟨Z3635,Z7788,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5153 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,Z6120,Z1990,Z1990⟩,⟨(R u113 Z2946 113),Z6882,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4747 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),(R Z5529 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2261,Z6432,Z2261,Z2261⟩,⟨Z3201,(R Z7167 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z366,Z4898,Z366,Z366⟩,⟨(R u28 Z1409 28),(R (R Z5775 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u113 Z2528 113),Z6612,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3373,(R Z7632 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6008,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2743 113),Z6741,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R Z7825 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5212 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2050,(R Z6155 u110 110),Z2050,Z2050⟩,⟨(R u106 Z2994 106),Z6945,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4213 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u81 81),(R Z5418 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u106 Z2112 106),Z6263,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3063 127),(R Z7027 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4783,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,(R (R Z5588 u36 36) u100 100),Z1273,Z1273⟩,⟨(R Z2345 u110 110),(R Z6528 u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3254 127),(R Z7379 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z429,(R Z4932 u76 76),Z429,Z429⟩,⟨Z1503,Z5833,Z1503,Z1503⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6644,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3467,Z7720,Z3467,Z3467⟩⟩,⟨⟨Z702,Z5091,Z702,Z702⟩,⟨Z1885,Z6052,Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z6815,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,Z5463,Z1006,Z1006⟩,⟨(R u106 Z2178 106),Z6291,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3114,Z7104,Z3114,Z3114⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4827,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u28 Z1301 28),(R (R Z5670 u36 36) u100 100),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6558,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7446,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4976 u76 76) u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u86 Z1546 86),Z5882,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2647,Z6679,Z2647,Z2647⟩,⟨Z3553,Z7749,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5117 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1954 102),Z6090,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6867 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5509 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2217,(R Z6342 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3164 127),Z7145,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4863 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 Z1397 28),Z5746,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u49 Z2509 49),Z6592,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z7583,Z3324,Z3324⟩⟩,⟨⟨(R u28 Z579 28),(R Z5001 u76 76),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5988,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u100 100),(R Z6712 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3642,(R Z7796 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),Z5166,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2006,Z6131,Z2006,Z2006⟩,⟨(R u113 Z2955 113),Z6894,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3848⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4754 u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1189 24),(R Z5538 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6445,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3216,Z7171,Z3216,Z3216⟩⟩,⟨⟨Z380,Z4902,Z380,Z380⟩,⟨(R u28 Z1413 28),(R (R Z5779 u36 36) u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u113 Z2534 113),Z6619,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7698,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z657 79),(R Z5044 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R Z6746 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3691,(R Z7837 u110 110),Z3691,Z3691⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z2058 102),(R Z6163 u118 118),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u106 Z3005 106),Z6986,(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4332 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 (R u24 Z975 24) 28),(R Z5427 u90 90),(R u28 (R u24 Z975 24) 28),(R u28 (R u24 Z975 24) 28)⟩,⟨Z2121,Z6268,Z2121,Z2121⟩,⟨Z3085,(R Z7033 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4803 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5607,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z7389,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4955 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z5855,Z1510,Z1510⟩,⟨(R u49 Z2609 49),Z6651,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,Z7724,Z3505,Z3505⟩⟩,⟨⟨Z714,Z5101,Z714,Z714⟩,⟨(R Z1894 u38 38),Z6066,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,Z6836,Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4500,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1045 u22 22),(R (R Z5471 u36 36) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6312,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3121 u92 92),Z7119,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u102 Z288 102),Z4835,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u28 Z1343 28),Z5706,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2466,(R Z6563 u118 118),Z2466,Z2466⟩,⟨(R u127 Z3295 127),Z7469,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4980 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5955,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u36 36),Z6688,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3591,Z7753,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),Z5137,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6095 u118 118),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6873,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4736 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z5518 u90 90),Z1129,Z1129⟩,⟨Z2237,Z6408,Z2237,Z2237⟩,⟨Z3177,(R Z7154 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4867 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1401 28),Z5752,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u49 Z2514 49),Z6599,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z7596,Z3328,Z3328⟩⟩,⟨⟨(R u28 Z585 28),(R Z5010 u76 76),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5994,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6725,Z2700,Z2700⟩,⟨Z3649,Z7807,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z768 15),Z5187,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2025,Z6139,Z2025,Z2025⟩,⟨Z2965,Z6900,Z2965,Z2965⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4763,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1199 24),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2280 106),Z6495,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3228 u110 110) u118 118),Z7329,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z392,(R (R Z4907 u76 76) u90 90),Z392,Z392⟩,⟨Z1470,(R (R Z5783 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2541,(R Z6624 u118 118),Z2541,Z2541⟩,⟨Z3415,Z7707,Z3415,Z3415⟩⟩,⟨⟨Z669,(R Z5051 u76 76),Z669,Z669⟩,⟨(R Z1788 u36 36),(R Z6023 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6769,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3701,(R Z7846 u118 118),Z3701,Z3701⟩⟩,⟨⟨Z939,Z5244,Z939,Z939⟩,⟨(R u102 Z2070 102),Z6167,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3024 63),(R Z6990 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4391 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z979 28),(R (R Z5433 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u106 Z2164 106),(R Z6278 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u28 Z3091 28),(R Z7064 u110 110),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4814 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),(R (R Z5615 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6542,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3262 127),(R (R Z7393 u110 110) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4964 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1519,Z5863,Z1519,Z1519⟩,⟨(R u113 Z2623 113),(R Z6660 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R (R Z7728 u110 110) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1900 102),Z6071,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2871,Z6845,Z2871,Z2871⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4516 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),Z5495,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2189,Z6322,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7123,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4847,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1383,(R (R Z5713 u36 36) u100 100),Z1383,Z1383⟩,⟨Z2479,Z6570,Z2479,Z2479⟩,⟨(R u127 Z3299 127),(R Z7479 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4989 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5966,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R (R Z6696 u110 110) u118 118),Z2678,Z2678⟩,⟨Z3613,(R (R Z7764 u110 110) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),Z5147,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6106,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u49 Z2929 49),(R Z6878 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4740 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1168,Z1168⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩,⟨⟨Z349,Z4892,Z349,Z349⟩,⟨(R u28 Z1405 28),(R (R Z5765 u36 36) u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u49 Z2524 49),Z6604,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,Z7617,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,Z5999,Z1712,Z1712⟩,⟨(R u49 Z2712 49),(R Z6729 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3665,(R Z7817 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z792 79),Z5192,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2030,Z6147,Z2030,Z2030⟩,⟨(R Z2989 u42 42),Z6929,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4767,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2303,Z6503,Z2303,Z2303⟩,⟨(R u63 Z3241 63),Z7350,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1491,(R (R Z5787 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z6632,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7711,Z3434,Z3434⟩⟩,⟨⟨Z685,(R Z5055 u76 76),Z685,Z685⟩,⟨Z1809,Z6031,Z1809,Z1809⟩,⟨(R u63 Z2824 63),(R Z6777 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3719,(R Z7850 u110 110),Z3719,Z3719⟩⟩,⟨⟨Z948,(R (R Z5269 u36 36) u100 100),Z948,Z948⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z7012 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4120 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25778 ok25778)
