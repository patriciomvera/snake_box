import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s24087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008919579315667022) (lf 57349) (lf 57349)) (node (lf 96218878664843) (lf 882810540257738772) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158341) (lf 7674647256766074994708) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 7748542346939895201862) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400971) (lf 837761894499958824) (lf 1400971) (lf 1400971)) (node (lf 64325255864371) (lf 105015708942384) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555816989) (lf 9002839860469435924516) (lf 53332555816989) (lf 53332555816989)) (lf 2056439)) (node (node (lf 14429905047) (lf 8264979110216524578862) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 1098986074036666436) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 936842186350526506) (lf 1990851) (lf 1990851)) (lf 3309875)) (node (node (lf 1368227) (lf 131955220676686) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 936823494652854280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 990889781804892210) (lf 16175194347) (lf 16175194347)) (lf 3375481))) (node (node (node (lf 1335443) (lf 95667980976156) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 1004400584444756004) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804037) (lf 9002893894868871446548) (lf 14832804037) (lf 14832804037)) (node (lf 2105593) (lf 9003002015344788996178) (lf 2105593) (lf 2105593))) (node (node (lf 1433743) (lf 8265069178910537269288) (lf 1433743) (lf 1433743)) (node (lf 64324987297813) (lf 882810542271004722) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890978005) (lf 7453376408669798318116) (lf 123709890978005) (lf 123709890978005)) (lf 17249050873)) (node (node (lf 10537361547) (lf 954865381221548084) (lf 10537361547) (lf 10537361547)) (node (lf 1135011022429847708) (lf 1098989372571549770) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15369543845) (lf 8117504234619358806058) (lf 15369543845) (lf 15369543845)) (lf 3342661)) (node (node (lf 30239724216359) (lf 136354475212896) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 7674692286165279014920) (lf 1695823) (lf 1695823)) (node (lf 17248952529) (lf 891813888537444408) (lf 17248952529) (lf 17248952529)) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 90167201751076) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650887) (lf 8117315080136474017828) (lf 16577650887) (lf 16577650887)) (lf 9298289549712696230074)) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1004411580903374904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 828753594659766310) (lf 794719) (lf 794719)) (lf 3178773)) (node (node (lf 10478164998020239958036) (lf 981902372551442484) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1663171) (lf 7748299118475156291592) (lf 1663171) (lf 1663171)) (node (lf 16175128745) (lf 909834881834975280) (lf 16175128745) (lf 16175128745)) (lf 3424599)) (node (node (lf 8486322021408760414342) (lf 122604673695752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965263) (lf 9002920909869565952008) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 7674737350748855124028) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 11543085091))) (node (node (node (lf 7305658333200028598407) (lf 8264916056523206393896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284424723) (lf 945860936248999974) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 990882084149395492) (lf 121510733439179) (lf 121510733439179)) (lf 139104664395965)) (node (node (lf 10537312403) (lf 8265069181109560524844) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 105015977803836) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248821457) (lf 882796793678037030) (lf 17248821457) (lf 17248821457)) (lf 3326245)) (node (node (lf 1269911) (lf 123157785346106) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 6789149491433807593480) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 1098993765584617520) (lf 16040943819) (lf 16040943819)) (lf 3424615)) (node (node (lf 11342766217) (lf 105012488142856) (lf 11342766217) (lf 11342766217)) (node (lf 120410953392339) (lf 738671709997269012) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 891820485607211076) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1597512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135023667417153620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 909832138022010900) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 7231952420594004721684) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 936857581392625734) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624369291) (lf 116559507521576) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 108864469516336) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 7674692301558441803812) (lf 6241869853) (lf 6241869853)) (lf 2023663)) (node (node (lf 1237129) (lf 117659421818926) (lf 1237129) (lf 1237129)) (node (lf 33538661785629) (lf 1004413780866187334) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 7453313361573549899818) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 29140078370853) (lf 119860995244116) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576127045770) (lf 6789203534629336137736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 7674692312553558081592) (lf 16040943823) (lf 16040943823)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1008892084880834588) (lf 1409359877) (lf 1409359877)) (node (lf 59927477755949) (lf 1004406082002976804) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295802005) (lf 936830093601931284) (lf 14295802005) (lf 14295802005)) (lf 8389615707)) (node (node (lf 13892706439) (lf 8855419032465845207080) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 1004417078058942514) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733455517) (lf 9002902910864219226148) (lf 121510733455517) (lf 121510733455517)) (lf 17249018081)) (node (node (lf 14698111123) (lf 589876) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 990907379560972370) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 882803388063301680) (lf 6912794663) (lf 6912794663)) (lf 3391821)) (node (node (lf 56628540203047) (lf 138555109113976) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 7453367386077380771848) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 909828287046959160) (lf 7852679251) (lf 7852679251)) (lf 981874339434151964))) (node (node (node (lf 2617319431) (lf 8855364982673246896156) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 1098983323445657636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761493) (lf 6936741473815424745508) (lf 1761493) (lf 1761493)) (lf 70926889558125)) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 945860937456959544) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 6936804525309719674918) (lf 1843423) (lf 1843423)) (lf 3326229)) (node (node (lf 14832345243) (lf 7822257256844736544822) (lf 14832345243) (lf 14832345243)) (node (lf 97926681115941660810297348) (lf 738665108900970504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711983273) (lf 107759387836464) (lf 16711983273) (lf 16711983273)) (lf 3490139)) (node (node (lf 31338833174565) (lf 860290892048072712) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223433) (lf 8117513223126915891208) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867061) (lf 8117477222917199183932) (lf 68727597867061) (lf 68727597867061)) (lf 11678277678))) (node (node (node (lf 9740205152082650513412) (lf 95668786282536) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102816619585683) (lf 1099000915765919782) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139035) (lf 6936777502612443775012) (lf 138003542139035) (lf 138003542139035)) (lf 1153060609606779068)) (node (node (lf 14295408773) (lf 9298113870836938735660) (lf 14295408773) (lf 14295408773)) (node (lf 138001394393243) (lf 891820484734795844) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 891803992932794406) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 1237135) (lf 13825065032) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8117315064743311228936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 6936804531906789441586) (lf 15772246187) (lf 15772246187)) (lf 3285391)) (node (node (lf 12416524425) (lf 1004392886789505044) (lf 12416524425) (lf 12416524425)) (node (lf 120410953375891) (lf 9002758786880050085908) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 909834884116725828) (lf 2023543) (lf 2023543)) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 1008926176385433690) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 990896931314827284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509764628) (lf 9002839851673342902292) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693423836756607032) (lf 9003002008747719229510) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1286277) (lf 131952670539816) (lf 1286277) (lf 1286277)) (node (lf 33538930286613) (lf 122609505796144) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767837) (lf 9002857874867945439268) (lf 53332555767837) (lf 53332555767837)) (lf 1958079)) (node (node (lf 1515669) (lf 136351119769646) (lf 1515669) (lf 1515669)) (node (lf 11658900734477227950124) (lf 108864469827654) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7852564549) (lf 846770195682263082) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 88255274414891845003001860) (lf 138552693194836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241738821) (lf 7231952413996934955016) (lf 6241738821) (lf 6241738821)) (node (lf 16040714415) (lf 7453367412465659838520) (lf 16040714415) (lf 16040714415)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 10469572636) (lf 4630683653) (lf 4630683653)) (node (lf 12684992683) (lf 1004411579561197604) (lf 12684992683) (lf 12684992683)) (node (lf 134704470204565) (lf 990873289130475540) (lf 134704470204565) (lf 134704470204565)) (lf 16980599019)) (node (node (lf 14026924169) (lf 819749693805723692) (lf 14026924169) (lf 14026924169)) (node (lf 101717107957911) (lf 105015306715186) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 9002920925262728740900) (lf 139103322218653) (lf 139103322218653)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 14630469684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 1099000918718709842) (lf 1564855) (lf 1564855)) (node (lf 1892551) (lf 891813885987192880) (lf 1892551) (lf 1892551)) (lf 3457359)) (node (node (lf 100617059377319) (lf 105013293342740) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125297862) (lf 882780301003620360) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 9002947957855609290808) (lf 16846332147) (lf 16846332147)) (lf 1116999920441557020))) (node (node (node (lf 10134560903) (lf 9298140883638609985564) (lf 10134560903) (lf 10134560903)) (node (lf 62125695672361) (lf 1004400584578973734) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950549) (lf 7674611236765148987428) (lf 16711950549) (lf 16711950549)) (lf 68727329235005)) (node (node (lf 7748434236364146507923) (lf 131952938975276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291048) (lf 1098983324787834936) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1843297) (lf 828753598149492774) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 14832607389) (lf 117659958689846) (lf 14832607389) (lf 14832607389)) (node (lf 1026937276495052932) (lf 7231862342004387381256) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131956832239784) (lf 108858899480624) (lf 131956832239784) (lf 131956832239784)) (lf 3440993)) (node (node (lf 31338833174537) (lf 882780300131205128) (lf 31338833174537) (lf 31338833174537)) (node (lf 132506252353743) (lf 738671705970737172) (lf 132506252353743) (lf 132506252353743)) (node (lf 112434528969722038816768052) (lf 9002947960054632546364) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 116559171977268))) (node (node (node (lf 11342520455) (lf 11274715176) (lf 11342520455) (lf 11342520455)) (node (lf 837769598262853778) (lf 860290894329774122) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 801730900873592868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007735)) (node (node (lf 1237139) (lf 954858784151732270) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 1004417079266902084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 8117504232420335550502) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 1826959) (lf 15033172040) (lf 1826959) (lf 1826959)) (node (lf 44535120437257) (lf 7231889363602151653384) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 9002839868166017318962) (lf 68727060930605) (lf 68727060930605)) (lf 3457393)) (node (node (lf 32438613270539) (lf 105013292957716) (lf 32438613270539) (lf 32438613270539)) (node (lf 8043744303020015894674) (lf 846758097833033748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 936856481880997956) (lf 7986667575) (lf 7986667575)) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 8264898035527627112476) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 860278799299035172) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 7305793440084505690132) (lf 14295916693) (lf 14295916693)) (node (lf 16712130745) (lf 990902975944425546) (lf 16712130745) (lf 16712130745))) (node (node (lf 1171471) (lf 981877083783888936) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 860288695843356722) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369941) (lf 7748515306650433257508) (lf 8389369941) (lf 8389369941)) (lf 8658067553)) (node (node (lf 3959660571) (lf 12214255668) (lf 3959660571) (lf 3959660571)) (node (lf 139100905906333) (lf 1004418179181199434) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876165) (lf 7453376411968333201450) (lf 1876165) (lf 1876165)) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315628101) (lf 828737105475076104) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132323242064) (lf 882806689282687032) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 119857237147676) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349415) (lf 1004417077119418404) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248573974) (lf 6789149506826970382372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846315707)) (node (node (lf 3422724115) (lf 954857684640104492) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1004406083345154104) (lf 100617327796375) (lf 100617327796375)) (node (lf 9298167940976811344028) (lf 945846088949710884) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3211529)) (node (node (lf 10478164982626875818004) (lf 16912449588) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 614467) (lf 6051198663690790535176) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 909830483788398640) (lf 16577781959) (lf 16577781959)) (lf 3424597)) (node (node (lf 100617059360903) (lf 1004392885984198664) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 7674755336560062316552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 7453367414664683094076) (lf 16577880243) (lf 16577880243)) (lf 92369916067880))) (node (node (node (lf 13355835527) (lf 774711499716657192) (lf 13355835527) (lf 13355835527)) (node (lf 1369155862660497448) (lf 882810541465698342) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 136354475983060) (lf 846766893926055972) (lf 136354475983060) (lf 136354475983060)) (lf 139105067245757)) (node (node (lf 10182981059645553156114) (lf 954857684640268332) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 136351858475176) (lf 909832140706365500) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 7453367402570055188518) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195173)) (node (node (lf 270351) (lf 138550679928886) (lf 270351) (lf 270351)) (node (lf 43435608825863) (lf 8117306057544056471560) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925227) (lf 1098989367538040880) (lf 1925227) (lf 1925227)) (lf 3539297)) (node (node (lf 31339370061833) (lf 1004413776705437704) (lf 31339370061833) (lf 31339370061833)) (node (lf 131956429430990) (lf 7231862348601457147924) (lf 131956429430990) (lf 131956429430990)) (node (lf 139104933028053) (lf 7453376426261984362564) (lf 139104933028053) (lf 139104933028053)) (lf 1008913531129298998))) (node (node (node (lf 1384585) (lf 1008898681950601256) (lf 1384585) (lf 1384585)) (node (lf 8929061901273685835922) (lf 990896932791222314) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 7305739405685070168100) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 12282159251) (lf 100067235512366) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 107759387836479) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 828755793683021866) (lf 1892515) (lf 1892515)) (lf 3244337)) (node (node (lf 319523) (lf 116562057658446) (lf 319523) (lf 319523)) (node (lf 6107553867) (lf 828737101985349640) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 7674728338052042227762) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 90068884532267570048622626) (lf 860288693830090772) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1744981) (lf 1098959680723877908) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 990899677409542212) (lf 16577880279) (lf 16577880279)) (lf 116559171977288))))) (node (node (node (node (node (lf 155653) (lf 981901277938794580) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 1004410478975811604) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734814781461) (lf 801722104780570644) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 8117477228414757322822) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1663115) (lf 8264979106917989695528) (lf 1663115) (lf 1663115)) (node (lf 33538661834789) (lf 105015977410608) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869909) (lf 7231970443788607258660) (lf 6241869909) (lf 6241869909)) (lf 2056431)) (node (node (lf 12416376981) (lf 11677532206) (lf 12416376981) (lf 12416376981)) (node (lf 33539064438813) (lf 1099000917779185732) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 93465736511530) (lf 1990819) (lf 1990819)) (lf 3326259)) (node (node (lf 1400995) (lf 136353267253326) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 990866690986606600) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1098976173398786098) (lf 16175194343) (lf 16175194343)) (lf 3424633))) (node (node (node (lf 1597587) (lf 10469408796) (lf 1597587) (lf 1597587)) (node (lf 59927477723179) (lf 860288694903832612) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482325) (lf 7674737328758622568468) (lf 16443482325) (lf 16443482325)) (lf 17249018041)) (node (node (lf 1695887) (lf 8855364989270316662824) (lf 1695887) (lf 1695887)) (node (lf 93091568025198314593337364) (lf 909832140035276850) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218715) (lf 7674737337554715590692) (lf 139103322218715) (lf 139103322218715)) (lf 17249050865)) (node (node (lf 12550643867) (lf 963872580610506804) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429847708) (lf 1004418179583852624) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 936842188229836842) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 30239321546759) (lf 138553498501216) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535523139655) (lf 8117414143935113560072) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541456) (lf 9002902921859335503928) (lf 140753663541456) (lf 140753663541456)) (lf 927848736091652124))) (node (node (node (lf 13221666949) (lf 927827290380369948) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 105014367191076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430036119) (lf 747687705345048612) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 12013707411) (lf 7822257251347178405932) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 909832140437930040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 936839987327270950) (lf 778331) (lf 778331)) (lf 3195157)) (node (node (lf 10537361557) (lf 1008926169741606964) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 9002677715489687502856) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 936856480001851440) (lf 16711999657) (lf 16711999657)) (lf 3359067)) (node (node (lf 8486322024707295297670) (lf 860285394489851912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 8117504215927661133832) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 8117459208518689669180) (lf 2007157) (lf 2007157)) (lf 11544059948))) (node (node (node (lf 1188972292462395396) (lf 783718697629237288) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 63225878470707) (lf 990896932522786854) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 90167201628196) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975708)) (node (node (lf 14295408787) (lf 8265096202707324796972) (lf 14295408787) (lf 14295408787)) (node (lf 103916399648923) (lf 1098983325056270396) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564942032) (lf 9002893904764476096550) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162407)) (node (node (lf 1269903) (lf 131953878499386) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 7231871349203642138632) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 120953527566384) (lf 16040943787) (lf 16040943787)) (lf 3244397)) (node (node (lf 101716168319113) (lf 1098983321566609416) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410819158163) (lf 9002749779680795328532) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 9002902928456405270596) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 13825761358)))) (node (node (node (node (lf 1106053) (lf 981902379597906006) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 1004417076045676564) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 7674674278363839266836) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 9002947965552190685254) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624500363) (lf 117659019165736) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 122608834625584) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 7748479277853414228004) (lf 68725718605853) (lf 68725718605853)) (lf 2023647)) (node (node (lf 1515671) (lf 119858445107246) (lf 1515671) (lf 1515671)) (node (lf 68723570810925) (lf 1004418178912763974) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 7674674290458467172394) (lf 7852630117) (lf 7852630117)) (lf 3211577)) (node (node (lf 88253503491431971867082756) (lf 123159530176596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1053962173196812426) (lf 7231925392399170682888) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 846777892263657528) (lf 16040943791) (lf 16040943791)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1134992876326256668) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 882810541331480612) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416725) (lf 9002947938064399990804) (lf 16443416725) (lf 16443416725)) (lf 8389615675)) (node (node (lf 13892968591) (lf 783720896652492844) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 945860937054306354) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766813) (lf 7748542328248197529636) (lf 139103053766813) (lf 139103053766813)) (lf 17248952545)) (node (node (lf 12550627467) (lf 13825065012) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 115461539594322) (lf 516151) (lf 516151)) (node (lf 13208400242012120989734) (lf 1098976173398310960) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359055)) (node (node (lf 88858040197222780681601030) (lf 1008919572671742024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967755) (lf 7674728314962298044424) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 9002920936257845018680) (lf 7852679219) (lf 7852679219)) (lf 981891931620196380))) (node (node (node (lf 4764803079) (lf 8043735265026314502172) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 1099000915631702052) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 7231889378995314442276) (lf 16711950551) (lf 16711950551)) (lf 70926889558077)) (node (node (lf 12013756563) (lf 117659287601196) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1004418177973239864) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 7231952430489609371686) (lf 1827035) (lf 1827035)) (lf 3375389)) (node (node (lf 12684861589) (lf 12214403126) (lf 12684861589) (lf 12684861589)) (node (lf 125358554259650) (lf 6567779555349635563528) (lf 125358554259650) (lf 125358554259650)) (node (lf 16712081577) (lf 1098986069003108400) (lf 16712081577) (lf 16712081577)) (lf 3318163)) (node (node (lf 22542605918217) (lf 1004406080123928584) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 9002956938666584981512) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 909830486070214716) (lf 66528305913909) (lf 66528305913909)) (lf 13087653934))) (node (node (node (lf 1188989886728839174) (lf 783718698971414568) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 133603213631667) (lf 105014769352746) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 7231925407792333471780) (lf 120410684874907) (lf 120410684874907)) (lf 1139548161054572732)) (node (node (lf 954848892909928580) (lf 819750793317351470) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 909834889686761540) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 7674755353052736733222) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 1564823) (lf 14227767368) (lf 1564823) (lf 1564823)) (node (lf 44535120453701) (lf 747672312182259720) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498567338) (lf 7305739413381651562546) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375473)) (node (node (lf 828755251310133384) (lf 860278798225293332) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605092909203) (lf 7231889370199221420052) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 9002920942854914785348) (lf 8121147507) (lf 8121147507)) (lf 14362894422)))) (node (node (node (node (lf 1138823) (lf 1117015865977405536) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 105013293449236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832804051) (lf 7674692292762348781588) (lf 14832804051) (lf 14832804051)) (node (lf 16712130805) (lf 1098987168515063878) (lf 16712130805) (lf 16712130805))) (node (node (lf 1417349) (lf 136350717116456) (lf 1417349) (lf 1417349)) (node (lf 64325524332597) (lf 12818677808) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389402717) (lf 7305793448880598712356) (lf 8389402717) (lf 8389402717)) (lf 9445859000902036996286)) (node (node (lf 1515657) (lf 138550143057966) (lf 1515657) (lf 1515657)) (node (lf 11658900734476825231388) (lf 108858899685446) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852564517) (lf 7305793452179133595690) (lf 7852564517) (lf 7852564517)) (lf 3440955)) (node (node (lf 88255274414894044026257412) (lf 119861129461846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315480645) (lf 7453313342881852227592) (lf 7315480645) (lf 7315480645)) (node (lf 8855513644349823500462) (lf 7674728341350577111096) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 113260167282716) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 909832139095752740) (lf 12684992677) (lf 12684992677)) (node (lf 9003002017000365523092) (lf 9003001981259928535060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599003)) (node (node (lf 1712265) (lf 11543150636) (lf 1712265) (lf 1712265)) (node (lf 135802102669491) (lf 1098983324385181746) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053717661) (lf 8117504231320823922724) (lf 139103053717661) (lf 139103053717661)) (lf 3293443)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 122610311331932) (lf 1564847) (lf 1564847)) (node (lf 1892519) (lf 936849882931986480) (lf 1892519) (lf 1892519)) (lf 3490127)) (node (node (lf 96218610196615) (lf 860268901815189512) (lf 96218610196615) (lf 96218610196615)) (node (lf 8191291231262545068174) (lf 9002893888271801679880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 9002956965054864048184) (lf 16443662547) (lf 16443662547)) (lf 819747502097350696))) (node (node (node (lf 11208302727) (lf 6420241649148895789096) (lf 11208302727) (lf 11208302727)) (node (lf 1369121227842879528) (lf 860288695038050342) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1843413) (lf 765702103854563364) (lf 1843413) (lf 1843413)) (lf 114852675792889672658288700)) (node (node (lf 1220629) (lf 136350985551916) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 1099000916973879352) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695248) (lf 7674692302657953431590) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3522845)) (node (node (lf 990895282651873428) (lf 119858981978166) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 7305649318299359805448) (lf 1630279) (lf 1630279)) (node (lf 136354878750888) (lf 1098987168514752560) (lf 136354878750888) (lf 136354878750888)) (lf 3473761)) (node (node (lf 31339370061861) (lf 1004410478170505224) (lf 31339370061861) (lf 31339370061861)) (node (lf 15101206735) (lf 6567779561946705330196) (lf 15101206735) (lf 15101206735)) (node (lf 112434676543674628493180980) (lf 945859283089244220) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 116561319460916))) (node (node (node (lf 11342520455) (lf 92363808997416) (lf 11342520455) (lf 11342520455)) (node (lf 1089973376620322978) (lf 882810541734133802) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 9002812838871671652388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 974959)) (node (node (lf 1237127) (lf 1008901980485484590) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029098) (lf 945863686705791044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 936839989206581286) (lf 1925351) (lf 1925351)) (lf 3359023)) (node (node (lf 999903581216882830) (lf 16107044936) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1477224663142154308) (lf 7453250292487068925960) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7584194605) (lf 7674692309255023198258) (lf 7584194605) (lf 7584194605)) (lf 3482023)) (node (node (lf 58827831877675) (lf 122605479002132) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929188018558074372242) (lf 882786895388868628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 9002947964452679057476) (lf 16712130803) (lf 16712130803)) (lf 16107724912)))) (node (node (node (node (lf 1204363) (lf 8855193845887406506012) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 860280998322323492) (lf 33538393350187) (lf 33538393350187)) (node (lf 134705007206611) (lf 7674728321559367811092) (lf 134705007206611) (lf 134705007206611)) (node (lf 17249018101) (lf 990906274479308880) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301985295) (lf 1008898681950765096) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 1004403883919212594) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241820701) (lf 8117450188125295378468) (lf 6241820701) (lf 6241820701)) (lf 8658034801)) (node (node (lf 6107144219) (lf 954863182198259764) (lf 6107144219) (lf 6107144219)) (node (lf 103916332482716) (lf 1004423676739420234) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876133) (lf 7674737340853250474026) (lf 1876133) (lf 1876133)) (lf 3547567)) (node (node (lf 1026913085091496068) (lf 123159932829786) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1495245659191197764) (lf 9002839845076273135624) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 111225898279995991998988336) (lf 9002893914660080746552) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408255))) (node (node (node (lf 1220741) (lf 123155772080156) (lf 1220741) (lf 1220741)) (node (lf 91277957943849737030778894) (lf 945860936114782244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134471) (lf 6936723459416915230756) (lf 14430134471) (lf 14430134471)) (lf 16846250203)) (node (node (lf 5570207763) (lf 963864884029063212) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 882810542673657912) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 9002956954059747770404) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227913)) (node (node (lf 85837127663781805736280084) (lf 131948912115764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 6567707497755597504520) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 936852081955274800) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 6715398561535624495238) (lf 860278797419986952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 7748542312855034740744) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 7674728343549600366652) (lf 16846315731) (lf 16846315731)) (lf 927833893154439208))) (node (node (node (lf 11208417415) (lf 7600833269868454576168) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862660481064) (lf 909832139229970470) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1794139) (lf 882795691481890852) (lf 1794139) (lf 1794139)) (lf 139105067049149)) (node (node (lf 10182981059645083369476) (lf 1008900880974020652) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 936853738470637628) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 7674728331454972461094) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227941)) (node (node (lf 221207) (lf 12482838586) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 738665112927502344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 990906273405468720) (lf 7315742795) (lf 7315742795)) (lf 3162467)) (node (node (lf 92919941079177) (lf 945860934235734024) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 7305649324896429572116) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 7674737355146901635140) (lf 139104664461525) (lf 139104664461525)) (lf 12483584058))) (node (node (node (lf 1138699) (lf 100066832859176) (lf 1138699) (lf 1138699)) (node (lf 33538930286643) (lf 105014769844266) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555817045) (lf 7453313358275015016484) (lf 53332555817045) (lf 53332555817045)) (lf 2105583)) (node (node (lf 14429642899) (lf 7822239238048180518958) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 107764958199876) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 846770192460939306) (lf 1990891) (lf 1990891)) (lf 3326257)) (node (node (lf 352291) (lf 117661569302606) (lf 352291) (lf 352291)) (node (lf 7181295691) (lf 882780298319101960) (lf 7181295691) (lf 7181295691)) (node (lf 7584211023) (lf 9002893911361545863218) (lf 7584211023) (lf 7584211023)) (lf 3309941)) (node (node (lf 90068884478223274941366282) (lf 1004403881905946644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 6936777493816350752788) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 9003002007648207601732) (lf 16577880247) (lf 16577880247)) (lf 123158389325896))))) (node (node (node (node (node (lf 90119) (lf 1008922875703066708) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 891817739512496148) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 9002812830075578630164) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 909835983628353606) (lf 2039929) (lf 2039929))) (node (node (lf 11476787339) (lf 11274879016) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 107764957872176) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398294557) (lf 7305757420083579682852) (lf 51133398294557) (lf 51133398294557)) (lf 2056415)) (node (node (lf 1237141) (lf 113261375242286) (lf 1237141) (lf 1237141)) (node (lf 68723570860077) (lf 909835981346619455) (lf 68723570860077) (lf 68723570860077)) (node (lf 1597603) (lf 6936804527508742930474) (lf 1597603) (lf 1597603)) (lf 3424565)) (node (node (lf 1466531) (lf 138552290541646) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 74774038839304) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 7231970454783723536440) (lf 16175194319) (lf 16175194319)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 927827290380206108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1004403882979688484) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832803989) (lf 9002902902068126203924) (lf 14832803989) (lf 14832803989)) (lf 2039993)) (node (node (lf 11745222795) (lf 8265105207707556298792) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 1004413779524010034) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 7748524313849688014884) (lf 123709890977949) (lf 123709890977949)) (lf 17249050849)) (node (node (lf 14698127515) (lf 1008908577555300404) (lf 14698127515) (lf 14698127515)) (node (lf 138551150084252) (lf 1098992671106433104) (lf 138551150084252) (lf 138551150084252)) (node (lf 7449927719) (lf 1098971775352274986) (lf 7449927719) (lf 7449927719)) (lf 3375433)) (node (node (lf 56628540153895) (lf 136355548954736) (lf 56628540153895) (lf 56628540153895)) (node (lf 100949364644900102929465358) (lf 846751503984590856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 7674755362948341383224) (lf 1990771) (lf 1990771)) (lf 954852741669879836))) (node (node (node (lf 13221798021) (lf 1008892084880998428) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 90167202013220) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 765702099828031524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732084845)) (node (node (lf 14161191059) (lf 11543314476) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 936853738202202168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 990883183661023270) (lf 778327) (lf 778327)) (lf 3277077)) (node (node (lf 103914386186389) (lf 1135030259721961524) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 6125057697579801018376) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 945863679390810160) (lf 16712081637) (lf 16712081637)) (lf 3391835)) (node (node (lf 1384489) (lf 860288693024784392) (lf 1384489) (lf 1384489)) (node (lf 62127843434569) (lf 936823496532164616) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306159669) (lf 891816087560699964) (lf 66528306159669) (lf 66528306159669)) (lf 11543273516))) (node (node (node (lf 1188989884648439812) (lf 6715398561528040243240) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 92487031301390908245950482) (lf 105014501408806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 1098968476816900132) (lf 121510733439131) (lf 121510733439131)) (lf 1153060609606975676)) (node (node (lf 10537312389) (lf 8855392013067104190508) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 1099000917242314812) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 7453376409769309945894) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 1564827) (lf 136351925076026) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 7453232278088559411208) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 1098999263142838320) (lf 16846250187) (lf 16846250187)) (lf 3309933)) (node (node (lf 12416524453) (lf 1099000913752653832) (lf 12416524453) (lf 12416524453)) (node (lf 133604958691475) (lf 7231871355800711905300) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135041812513980628) (lf 7674755369545411149892) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 13826023502)))) (node (node (node (node (lf 1204357) (lf 1008923977362178134) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 945860935041040404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135043605) (lf 7748461254658811691028) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583224) (lf 8117513257211776352326) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286283) (lf 119858042454056) (lf 1286283) (lf 1286283)) (node (lf 64324987412501) (lf 122609103093808) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 8117414159328276348964) (lf 6510321749) (lf 6510321749)) (lf 2023615)) (node (node (lf 12416360585) (lf 123156980039726) (lf 12416360585) (lf 12416360585)) (node (lf 68723570810909) (lf 990900782491205702) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 828755797172748330) (lf 7315693637) (lf 7315693637)) (lf 3309881)) (node (node (lf 88255274414894044227608610) (lf 131955623329876) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5436432453) (lf 9002812823478508863496) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 9002857885863061717048) (lf 16040911055) (lf 16040911055)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 1004410480049553444) (lf 103915460059301) (lf 103915460059301)) (node (lf 134705007206597) (lf 8117513229723985657876) (lf 134705007206597) (lf 134705007206597)) (lf 8255135803)) (node (node (lf 1171593) (lf 95669054717996) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123407855638) (lf 1004418177570586674) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218709) (lf 8117477209723059650596) (lf 139103322218709) (lf 139103322218709)) (lf 1157563659344281824)) (node (node (lf 14698111115) (lf 14227767348) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 122609640243282) (lf 516143) (lf 516143)) (node (lf 1958119) (lf 846777889042399280) (lf 1958119) (lf 1958119)) (lf 3408207)) (node (node (lf 88859811084653856798556166) (lf 1117024657037197384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 7748515291257270468616) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 8117504242315940200504) (lf 7718199347) (lf 7718199347)) (lf 1008895937198424092))) (node (node (node (lf 4765048839) (lf 9298113862040845713436) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688749) (lf 860280998456541222) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843415) (lf 7305676355290286866468) (lf 1843415) (lf 1843415)) (lf 68727329366109)) (node (node (lf 14161240211) (lf 119858310889516) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 990896933730746424) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 7305739406784581795878) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 14832345237) (lf 113261912113206) (lf 14832345237) (lf 14832345237)) (node (lf 116561454579844) (lf 6789140484234552836104) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549855972) (lf 936857579513495600) (lf 136355549855972) (lf 136355549855972)) (lf 3375457)) (node (node (lf 31339370061863) (lf 882780298319224840) (lf 31339370061863) (lf 31339370061863)) (node (lf 7584096337) (lf 9003001974662858768392) (lf 7584096337) (lf 7584096337)) (node (lf 68727329169461) (lf 8117504244514963456060) (lf 68727329169461) (lf 68727329169461)) (lf 1335348))) (node (node (node (lf 1188989886728839172) (lf 8264925063722461151272) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 133602945163411) (lf 860285396771553322) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855771) (lf 7305712384087305895972) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609204125884)) (node (node (lf 1237015) (lf 837765192095268910) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 1004413780731969604) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 8117477210822571278374) (lf 1990885) (lf 1990885)) (lf 3195179)) (node (node (lf 1826967) (lf 14362001480) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 765686706665242632) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194667) (lf 7674674294856513683506) (lf 7584194667) (lf 7584194667)) (lf 3408241)) (node (node (lf 1400875) (lf 1004393986301149204) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 765693307761541140) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 7748569367438147846212) (lf 8121147479) (lf 8121147479)) (lf 14631329882)))) (node (node (node (node (lf 1204359) (lf 1135043458626453624) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1098983322371915796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916741) (lf 846758101054357524) (lf 14295916741) (lf 14295916741)) (node (lf 16712130805) (lf 8117504252211544850506) (lf 16712130805) (lf 16712130805))) (node (node (lf 1417373) (lf 138549740404776) (lf 1417373) (lf 1417373)) (node (lf 31339638464533) (lf 134153237332016) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321693) (lf 7453367401470543560740) (lf 6510321693) (lf 6510321693)) (lf 8658067577)) (node (node (lf 101165137297544) (lf 9150593962542034059310) (lf 101165137297544) (lf 101165137297544)) (node (lf 139100906021037) (lf 1099000917913403462) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778560549) (lf 7674728333653995716650) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315628107) (lf 7674674271766769500168) (lf 7315628107) (lf 7315628107)) (node (lf 1974385) (lf 7748515317645549535288) (lf 1974385) (lf 1974385)) (lf 3539325))) (node (node (node (lf 1122437) (lf 116558702215196) (lf 1122437) (lf 1122437)) (node (lf 103365704237220) (lf 1004413778584485924) (lf 103365704237220) (lf 103365704237220)) (node (lf 1761367) (lf 1098959680724369428) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 13959807112) (lf 94562832252972) (lf 13959807112) (lf 13959807112)) (node (lf 101717107859607) (lf 1099000916571226162) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520916) (lf 936838889694953508) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3350935)) (node (node (lf 51131384569877) (lf 16107044916) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 1098999268176199772) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 101162317971504) (lf 16040911047) (lf 16040911047)) (lf 3162451)) (node (node (lf 127005338443943) (lf 1004384089891045384) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 7453376393276635529224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 990893080339775544) (lf 16443662515) (lf 16443662515)) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 6715389554328785485864) (lf 13355786375) (lf 13355786375)) (node (lf 11216124826914795126824) (lf 860290894061338662) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2040021) (lf 801730896981262372) (lf 2040021) (lf 2040021)) (lf 114852675792889672121417788)) (node (node (lf 46732801187861) (lf 138550008840236) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 882810542942093372) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600452128) (lf 846767996659007526) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359007)) (node (node (lf 270363) (lf 123157516910646) (lf 270363) (lf 270363)) (node (lf 47834058006599) (lf 7453223270889304653832) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549855912) (lf 936859778536783920) (lf 136355549855912) (lf 136355549855912)) (lf 3490145)) (node (node (lf 26940786647049) (lf 909801896486101000) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948559) (lf 6789140490831622602772) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 990895279363031100) (lf 139104664576213) (lf 139104664576213)) (lf 138551552344116))) (node (node (node (lf 1122437) (lf 927833887449972776) (lf 1122437) (lf 1122437)) (node (lf 1089971177395601554) (lf 909832139498405930) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 6936804524210208047140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138689183988937637950)) (node (node (lf 1499287) (lf 1135002771930906670) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029082) (lf 1004418178778546244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 9002947947960004640806) (lf 1990887) (lf 1990887)) (lf 3178801)) (node (node (lf 6509830173) (lf 16643981384) (lf 6509830173) (lf 6509830173)) (node (lf 1477224663142137864) (lf 7674611221371986198536) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8389500973) (lf 9002857882564526833714) (lf 8389500973) (lf 8389500973)) (lf 3506545)) (node (node (lf 32438747488267) (lf 860285395295158292) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206032956583854226) (lf 945837291111579668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 8117513256112264724548) (lf 16712130791) (lf 16712130791)) (lf 16644595832)))) (node (node (node (node (lf 1335435) (lf 94568469331996) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 105014366699556) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330785941) (lf 7748515297854340235284) (lf 121510330785941) (lf 121510330785941)) (node (lf 2040053) (lf 9003002014245277368400) (lf 2040053) (lf 2040053))) (node (node (lf 1171595) (lf 1080956277062434856) (lf 1171595) (lf 1171595)) (node (lf 64325524299813) (lf 860290894866645042) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718556701) (lf 882795694166409252) (lf 68725718556701) (lf 68725718556701)) (lf 8658034785)) (node (node (lf 6107389979) (lf 12482723892) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198956) (lf 111063493083210) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443547845) (lf 891806191956049962) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 1026915284114751620) (lf 138553095848026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254456089575498) (lf 7231970428395444469768) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 13577380161132323012656) (lf 7453376419664914595896) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3473791))) (node (node (node (lf 1351813) (lf 131951865233436) (lf 1351813) (lf 1351813)) (node (lf 96218744414351) (lf 1004418176631062564) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 7231871364596804927524) (lf 16577650899) (lf 16577650899)) (lf 16846250171)) (node (node (lf 5570453523) (lf 100067101294636) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1004410481391730744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763703452) (lf 990882085223497764) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293449)) (node (node (lf 10478164998020239958042) (lf 963883575726948404) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1614019) (lf 7231790284410349322248) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 103361341259824) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 8486322024707362447522) (lf 860280996443275272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436465225) (lf 8117477194329896861704) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 8117450201319434911804) (lf 16846315699) (lf 16846315699)) (lf 963862690173468712))) (node (node (node (lf 13355901063) (lf 7822194198753371848744) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 936853736994242598) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 891802890870849572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224719037)) (node (node (lf 83418980840616371454885892) (lf 1116987273641525292) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 945860937725395004) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305041) (lf 7748515307749944885286) (lf 15101305041) (lf 15101305041)) (lf 3260709)) (node (node (lf 221199) (lf 113262180548666) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 9002749773083725561864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 114356457701424) (lf 7315742763) (lf 7315742763)) (lf 3309923)) (node (node (lf 11342766245) (lf 1004418174752014344) (lf 11342766245) (lf 11342766245)) (node (lf 50033618231379) (lf 7674584206371291693076) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 7748524331441874059332) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13087752250))) (node (node (node (lf 5033517067) (lf 8264961092519480180776) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 1098983323848310826) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321755) (lf 7674674287159932289060) (lf 6510321755) (lf 6510321755)) (lf 2105567)) (node (node (lf 12282159239) (lf 8264961095818015064110) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504365) (lf 107759388057668) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 882798990016774186) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 417827) (lf 119860592590926) (lf 417827) (lf 417827)) (node (lf 5302214667) (lf 891787497708060680) (lf 5302214667) (lf 5302214667)) (node (lf 7584210991) (lf 9002902918560800620594) (lf 7584210991) (lf 7584210991)) (lf 3342709)) (node (node (lf 90068884532266470469812234) (lf 860290892853379092) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045651) (lf 7231925398996240449556) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 1098986069003436100) (lf 16577781975) (lf 16577781975)) (lf 963883583041880142))))) (node (node (node (node (node (lf 155655) (lf 1117009268907638868) (lf 155655) (lf 155655)) (node (lf 129205167038635) (lf 1004411578487455764) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045637) (lf 6936804515414115024916) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393785) (lf 9002920943954426413126) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11476885643) (lf 113260972589096) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 122608700391472) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 7453331372673524531236) (lf 8389369947) (lf 8389369947)) (lf 2056383)) (node (node (lf 12416376969) (lf 116559910174766) (lf 12416376969) (lf 12416376969)) (node (lf 68723570860061) (lf 909835982755938374) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 7231952432688632627242) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1098953083654111240) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 7453331383668640809016) (lf 16175194287) (lf 16175194287)) (lf 3506553))) (node (node (node (lf 1089541) (lf 981870486713958428) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 860290893927120932) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416773) (lf 8117504222524730900500) (lf 16443416773) (lf 16443416773)) (lf 8389615731)) (node (node (lf 11745222791) (lf 8265123222106065813544) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 936853737799548978) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 891802893421166628) (lf 139103053766869) (lf 139103053766869)) (lf 17249018097)) (node (node (lf 12550627475) (lf 1135009369000722484) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1099000918584492112) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 846774590507466800) (lf 7986798631) (lf 7986798631)) (lf 3162443)) (node (node (lf 30239724199943) (lf 138554572243056) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 7305793433487435923464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255348851) (lf 8117477220718175928376) (lf 8255348851) (lf 8255348851)) (lf 963877533110681628))) (node (node (node (lf 1105927) (lf 1080949679992668188) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 122606553235492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101255893) (lf 6789167521225479897124) (lf 15101255893) (lf 15101255893)) (lf 68727732084797)) (node (node (lf 12013723795) (lf 113261241024556) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1004417078461595704) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 91266713255974) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 12684861595) (lf 102266795671606) (lf 12684861595) (lf 12684861595)) (node (lf 5704851525) (lf 6272631650169745866760) (lf 5704851525) (lf 5704851525)) (node (lf 16175112361) (lf 990899676335603760) (lf 16175112361) (lf 16175112361)) (lf 3473755)) (node (node (lf 26940786663461) (lf 1004403881100640264) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 9002947931467330224136) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 7674755365147364638780) (lf 68727597867093) (lf 68727597867093)) (lf 13087637548))) (node (node (node (lf 9740205152082650513412) (lf 6862972514117985091624) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92487031319405306755432466) (lf 1098983323579875366) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 6789203550022498926628) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345000124)) (node (node (lf 14295474325) (lf 9150539918246993887276) (lf 14295474325) (lf 14295474325)) (node (lf 138001394393259) (lf 891820483057057855) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 7674737338654227218470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 1826971) (lf 138550948364346) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 7674593206973476683784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 134148204101680) (lf 16846250155) (lf 16846250155)) (lf 3342701)) (node (node (lf 11342749833) (lf 860277698713649172) (lf 11342749833) (lf 11342749833)) (node (lf 133605361377491) (lf 7748380189865518874644) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748884) (lf 8117477227315245695044) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 1008926174237950042) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810658) (lf 1004418175557320724) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308438262509879364) (lf 828743702544842772) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693423836756623416) (lf 990900776921169990) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1417355) (lf 123156577386536) (lf 1417355) (lf 1417355)) (node (lf 33538930286629) (lf 114362027737136) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057749) (lf 846766897147379748) (lf 68725987057749) (lf 68725987057749)) (lf 1958111)) (node (node (lf 1220745) (lf 131953073193006) (lf 1220745) (lf 1220745)) (node (lf 68723570745373) (lf 108858899480639) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 7674692304856976687146) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 136353669906516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315529803) (lf 6936804508817045258248) (lf 7315529803) (lf 7315529803)) (node (lf 16040911023) (lf 7305793459875714990136) (lf 16040911023) (lf 16040911023)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 102265050841116) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 891817740586237988) (lf 11611234469) (lf 11611234469)) (node (lf 134705007206549) (lf 9002956945263654748180) (lf 134705007206549) (lf 134705007206549)) (lf 16980599027)) (node (node (lf 1712271) (lf 7822203208151649861676) (lf 1712271) (lf 1712271)) (node (lf 93696104730989123407757334) (lf 990896933328093234) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890928797) (lf 909817291930681380) (lf 123709890928797) (lf 123709890928797)) (lf 3162371)) (node (node (lf 14698373275) (lf 14362001460) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1098993770618060882) (lf 1564859) (lf 1564859)) (node (lf 2023655) (lf 882806686598234160) (lf 2023655) (lf 2023655)) (lf 3440975)) (node (node (lf 88859811120682653817520134) (lf 1135039055815114824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967751) (lf 8117450172732132589576) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 936849884811231288) (lf 16577896691) (lf 16577896691)) (lf 1008913529384468508))) (node (node (node (lf 9597689991) (lf 8265123215508996046876) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688745) (lf 860285396503117862) (lf 62125695688745) (lf 62125695688745)) (node (lf 2040023) (lf 7453250307880231714852) (lf 2040023) (lf 2040023)) (lf 68727329366077)) (node (node (lf 14161436819) (lf 123156845821996) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 105015709368376) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827023) (lf 7674674288259443916838) (lf 1827023) (lf 1827023)) (lf 3440925)) (node (node (lf 121508719730837) (lf 116560447045686) (lf 121508719730837) (lf 121508719730837)) (node (lf 125357547602052) (lf 6936714436824497684488) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664420122792) (lf 990900775847247920) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3408225)) (node (node (lf 26940786663433) (lf 882810539452432392) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 6272631656766815633428) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389332) (lf 936852083834486844) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1597492))) (node (node (node (lf 1122439) (lf 819747494782468136) (lf 1122439) (lf 1122439)) (node (lf 133603213598867) (lf 860288695306485802) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 7674647265562168016932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056887)) (node (node (lf 5838921751) (lf 11677368366) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 936856487451033668) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 909818391442309158) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 1564815) (lf 14630469704) (lf 1564815) (lf 1564815)) (node (lf 44535120453641) (lf 6936741458422261956616) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389533805) (lf 828760195219259442) (lf 8389533805) (lf 8389533805)) (lf 3441009)) (node (node (lf 32438747504683) (lf 860280997248581652) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056162730178) (lf 801722100888240148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 8117504248913009967172) (lf 8121147447) (lf 8121147447)) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1099000914557960212) (lf 1417261) (lf 1417261)) (node (lf 16443416787) (lf 9002857866071852417044) (lf 16443416787) (lf 16443416787)) (node (lf 2040055) (lf 936859780415881290) (lf 2040055) (lf 2040055))) (node (node (lf 94568470102148) (lf 927833887450136616) (lf 94568470102148) (lf 94568470102148)) (node (lf 64325255864357) (lf 134155384815664) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057693) (lf 7674728330355460833316) (lf 68725987057693) (lf 68725987057693)) (lf 8658067569)) (node (node (lf 1269787) (lf 9298167915131978907694) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1004417079669555274) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 882798992701292586) (lf 2007269) (lf 2007269)) (lf 3277117)) (node (node (lf 1026915284316102818) (lf 136353804124246) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315529797) (lf 8117396129536604045320) (lf 7315529797) (lf 7315529797)) (node (lf 62129722499121) (lf 8117450199120411656248) (lf 62129722499121) (lf 62129722499121)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 936853736860024868) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 747687701318516772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846315739)) (node (node (lf 1204243) (lf 927836086473228332) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 860290895269298232) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008927827197329564) (lf 9002947946860493013028) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178761)) (node (node (lf 10478020867438799962132) (lf 16643981364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 581699) (lf 134153237332076) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 882808885621522480) (lf 16040911015) (lf 16040911015)) (lf 3293523)) (node (node (lf 100616656707719) (lf 860277697908342792) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125265038) (lf 891787500258377736) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 7305793462074738245692) (lf 16577880275) (lf 16577880275)) (lf 13087604776))) (node (node (node (lf 11208351879) (lf 94569274638376) (lf 11208351879) (lf 11208351879)) (node (lf 11216124826914795126824) (lf 1004406082137194534) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2040033) (lf 828752495148138532) (lf 2040033) (lf 2040033)) (lf 114852675792886373586534460)) (node (node (lf 46732801122309) (lf 927836086473392172) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622825) (lf 891817742196850748) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 7305793449980110340134) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178789)) (node (node (lf 270359) (lf 136351656640566) (lf 270359) (lf 270359)) (node (lf 56630151028807) (lf 7674584199774221926408) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355549839528) (lf 111057922768944) (lf 136355549839528) (lf 136355549839528)) (lf 3514795)) (node (node (lf 31338833158153) (lf 909801897895477256) (lf 31338833158153) (lf 31338833158153)) (node (lf 16175079633) (lf 6936714443421567451156) (lf 16175079633) (lf 16175079633)) (node (lf 139104933028069) (lf 1098981670956924988) (lf 139104933028069) (lf 139104933028069)) (lf 13087719478))) (node (node (node (lf 11342520453) (lf 963862685005807656) (lf 11342520453) (lf 11342520453)) (node (lf 1089973376418857106) (lf 945860936517435434) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 7231952429390097743908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105595)) (node (node (lf 1761431) (lf 6863008546213539004462) (lf 1761431) (lf 1761431)) (node (lf 9224227824150619963546) (lf 1004423676336767044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 9002956955159259398182) (lf 1892547) (lf 1892547)) (lf 3211569)) (node (node (lf 303139) (lf 16912449608) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 765686710691774472) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 7305793456577180106802) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178869)) (node (node (lf 58827831894059) (lf 1004400583371014164) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 990873288056373268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 9002956971651933814852) (lf 16712130743) (lf 16712130743)) (lf 16913031292)))) (node (node (node (node (lf 1597579) (lf 783712100559470620) (lf 1597579) (lf 1597579)) (node (lf 33538124898341) (lf 860285396368900132) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704470319253) (lf 8117450179329202356244) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114361) (lf 1098992666073202768) (lf 16712114361) (lf 16712114361))) (node (node (lf 1171591) (lf 1116985074618269736) (lf 1171591) (lf 1171591)) (node (lf 64325524299797) (lf 1004406082942500914) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369885) (lf 9002893903664964468772) (lf 8389369885) (lf 8389369885)) (lf 8657969249)) (node (node (lf 10537361555) (lf 102259413696564) (lf 10537361555) (lf 10537361555)) (node (lf 138551150198940) (lf 122609103372362) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547813) (lf 909820590465564714) (lf 16443547813) (lf 16443547813)) (lf 3293509)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 1495254456089575492) (lf 7305757404690416893960) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 16175194321) (lf 8117459206319666413624) (lf 16175194321) (lf 16175194321)) (lf 10940022812))) (node (node (node (lf 1613957) (lf 136349911810076) (lf 1613957) (lf 1613957)) (node (lf 131403384971431) (lf 990896932388569124) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134423) (lf 7674593222366639472676) (lf 14430134423) (lf 14430134423)) (lf 16846119099)) (node (node (lf 10134659219) (lf 7822239236948668891180) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 891817741928415288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232471708) (lf 1098968476817391652) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326217)) (node (node (lf 10478164998020038606868) (lf 1008919572671742004) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 7674512142180183867400) (lf 1630403) (lf 1630403)) (node (lf 16712081639) (lf 891820483057057840) (lf 16712081639) (lf 16712081639)) (lf 3408215)) (node (node (lf 8486285992611741450374) (lf 105012487651336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223439) (lf 909801898767892488) (lf 6510223439) (lf 6510223439)) (node (lf 16309182643) (lf 882808888305942588) (lf 16309182643) (lf 16309182643)) (lf 819749701120606252))) (node (node (node (lf 13356032135) (lf 7895981175048344272936) (lf 13356032135) (lf 13356032135)) (node (lf 32439284441139) (lf 1004417077253636134) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 936838887815643172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304224522429)) (node (node (lf 10182981059645553156100) (lf 7822347323339725979692) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94905178124558541550665754) (lf 990896933999181884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 8117450189224807006246) (lf 17248821469) (lf 17248821469)) (lf 3309861)) (node (node (lf 86441664369572614215221262) (lf 116560715481146) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 747672308155727880) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 1098992666072973360) (lf 7181262891) (lf 7181262891)) (lf 3342691)) (node (node (lf 12416524455) (lf 990896930509520904) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020455122562727954) (lf 7748371182666264117268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 8117459212916736180292) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1335368))) (node (node (node (lf 1269899) (lf 102265856147496) (lf 1269899) (lf 1269899)) (node (lf 31339638579221) (lf 105015306240048) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 828752498637864996) (lf 68725987057755) (lf 68725987057755)) (lf 2105535)) (node (node (lf 14429642887) (lf 7822257252446690033710) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 122608700719172) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 891806189405732906) (lf 1925283) (lf 1925283)) (lf 3227955)) (node (node (lf 1351843) (lf 123159127523406) (lf 1351843) (lf 1351843)) (node (lf 7181393995) (lf 909801896485978120) (lf 7181393995) (lf 7181393995)) (node (lf 7449731119) (lf 9002947954557074407474) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 102816082665643) (lf 1004406080929234964) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995624981) (lf 7305712375291212873748) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 7674755370644922777670) (lf 16577781943) (lf 16577781943)) (lf 981897981551394894))))))
set_option maxRecDepth 524288 in
private def p24087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a5273bc3411ced39ce1948e72832f05fc0cb4e8186823a021aec33706b9392e1998e4a9d9f00fc37f4e2d895638b2218c51b086138f60218e3c848b0ccc122419b82fe066a1dcc4cf077108360c1820c8423060c108420f8306083a237c4cb08dd0d3619e834c86970cf41a5438786820e1a1c2c3410709179e0c285e68767133c1d943b1899e0ec21dbc4cf076d0afe19882be85870cc416142c586620b121f7c34307dd0be619782f885e70cbc17942f1865e0bc20e0c1810381070e0c081c28427060c1094271830a09c213ac18504e90fde1a183f687e30d0c1f841bb830206ea1b3c33f06cd11162668444857b0cc415e42c186620b0213cc18504f109ce0c2827284ef061413b4215830608521b4c33f06d10d9619f836486c30cfc1b04363867e0d8a1c4c34107110e2e1a0838a87eb0d0c1fa4477899611da239c4cb08e511c6265847088eb132c23a44e38992138a5f3c2d517cd3b161a18ec49d73060c75c45058a0a3b3a778c51f1d3501160bf80449cd306147344e538662394a1a7c03f069d390e0c08e4286a3010c1a84eef8a2e177a776c0b51dd7015c0df4ee98982135c3a787910d9a046409e42478376070429b8246828b05140b947098f0a1c225f4c5d1069214843bd4be597ca2fa2773c6c70ef5337605380a500490d2619a834883330044277819897cf0cc42fb80f505810fce1a183f297cb2f945f3840d19b92f96202840117c93b9619980a11c953b8e0bf85331d26002c0e04ee1880a37d23acc12d0e7f02740b946cb8232131422e83dd0e861d143cc87910d961cfc09d8157086d1c6e34e84911da605d43ac813b0da71c6c369445d823a18b41ee845c9dbf18d417944db8982136a76ec4cd0992116276dc5330aa53b662c185810a0d3b5e19880f505793b563a887838f0a1e0a769c4c102ea124426b4e21986637ec2018e2099ef19e43408662979b0cd401880db179a0d221f9c5bf07e5338e351866497d32fa467b840319c53b4650b8b3108062c0a6b0cd4b17f2100c6b043f3819e0fca767c4f70032070217ac32f05e93b360b081148de31c643784ecb82da0452764c11502c2054a104c279004a082409582f69d8f014c0e04ec5899613341f74ec38a7614dc349426582fa0992760c343018a0fca75fc63505e939be3518e6e9d7b0d0c1f946bd8e961af26afc0f50585356619f853106c9354e6a98d590746357a0dec1810a6606f217bc32f05ed3aee197863505ed3ae62b4808b04253ade34a85c90ca5092619982489d6b0cbc2d885b505f107f60bd807d03f91c7e0bf8233033914863a5871e808b1484022819a9d6702ec01782a1080a3944758c6c501b51b1e3a586c6833b00f40ce4eaf8cc23ab621185e0979b1c84364c7190d912ebe5e48bcd08022eba755c0d502753aa634b86290ade121c32a859b0f1e1e443b64ea78dd61b5a752c51b19393a8e37e86c09d4318bc35086928c47186431186929d3f01f40fd4e9d8402080c1c546fd8f121bf274dc17f0082066a74cce990a26143c6fe4e99993a142c64f4e979d2e37c42888e1e9d2f142c2868df29d2b033c1fb42ad86560ab238ec6b90e393a4e28d81989d230cfc02c80ab06d13a3e0128e3304da0b02746c083070d1bce3cc86f29d17130426c81391d131d3c743c7910d9918be318862f0a0d3a1605080b49d07317c66181cb170106660bf8198837f06040df4e8181060e2273fcd5d0726355273ec56507120e1400e86370a0d39ee0e58cb497732eac5e28393177139e608d845e9cef020c1c547558eae1d5273ac03b017e0092739c62d023a0b7a738c32f0c7a39be2c086929cdb132c197863f0d2539ae2ec86669cd316fc06782749ccf0a3420680b901b90d76294804d06b939960e58e63831e39860338e5f8db21ae63c586b89cbb161c2d14e5b8c6a1a4a72cc6a30cc5395e326840b0ba5395617281728ec71dfc3b14e538c0204041604e518a260a840c94e4f81ba1b1636e87690d89184e309861b0d2539362c285a29c97161c1244e498c1e1c1c3cc8780832f146c0cb4e478a9a391630b86210d2538ae1a08e2a9c8714cc0ef82b500b60702715c56901160e2205fc0c1017e05ca393c333048d19b62678591077119ae33586770cd91ba60c28e2a876b133c1da46b58d6a1ba2391c7890e4d1ac635887229c8303d40b94351867a0d42627c55d0ab6313a375c7890dd538fe07b81729c7b0cf4214834c8dcb1e2c37244318a2e146464f43518a3a0d421a7c33d0a320d3a1a8c43106a1090e19982428ddb1b943c586ec9c770cf41a846e38f121b8a37fc33d069d1bbe37f877f0ddd38e60bf819c9c6f031420c80ea9c6b03ec07f80249c6703f407c80249c63132c051809f004a0f8c23984710aca0e22717c0f301e20092716c633024a11ca2f3c0c304e901de0388077004917862f384ed0bc10b2671689570592224a716c2cb059e21ea715c0c30b6a09d2714ce291c5635b41438db09c570a4c13d8d7e9c5335cc6c482811ba1063e0bb818e9c4f060427a826b038535a66338d691c4e324413e8d7498cf319c149827b051e31ca713c281052e31a26b4cc671ad135c606180250a0209da633cd71050e0a746334d7199020a0c6b84d6998ea35a41458d8c93570f2c1e683c11355389602b805b02e5388e01d80ea988b088c114822b1889) (q (ReplayFast.packedGroup 6 0x11450c8f9706623e5448c40459f2a0cc47c88f9d149e011452c8f9514ce35c44f58f99006210347c685ab1f4309943808f9f8d8e036a7cec32f066209cc13884ed001a066a7c6cf8d051a293a7c8cf9112311bfe01c86fe9f330cbc19880b7017209c45274f959f2a18947cc4f959f3205ac22a8f9514b23e6e28c8e3b9c763c5402181149f2b3e545298f991f3a11544968a671f36286420689eb021e26ec0eb88709f3b18747cc4f9b9f3218946b8816b0a36066c01b81149f333e54198893705b2294c16688709f2f3e3452783311f2d3e567c68a4f06623e5450c8f9784fa0a2c5298f8f14cd3e567c68a4f1f22299c146828113d63e4e0888a529f233e3452783311de227ac13f8a531f1f187c16c4f8d865e0cc413982711e9213b42da800d13d6066c53382a114313c9619883330377014c0dd4d5f87aa357a194c3290c561b52787cf0f031d2fae019802f17d50fae27a836507d509160c1818104890fae1f584448b7b16f47924f8b8bde097c16582669f1318ac32a4f87981636c41508c7c9f0b00bc0c54f838d560f5c2714f2781363c9a7c0c7550e320abc0aa845e9c6311fc314869902ea3c7c1868e309eff00ac0eb8513052e3df60348e5f9cbe06427bdc12f0c7e11ca7a3c6991e8d3de604e809f00490486090811f1eef01d403780249eeb0c5475d4f738bfe0b127b8c47d06f20efc70a4f6f8be203bc1554f6d991e2e940ea8d3c8eb73d8c04b47118e221d6a33ac5990ec219d27b5c0c9004939d604081831ce93a7e0ba811b09023a7c26b4f69820211127b3c5ed0c15032606680c902e52146249849508fa2142426c493092a12344264f658016004c04b4f63865e048c0b94f6182460bda7afc6770b453d762c880ab076d3d060778f409eb73d246b44f5981020842797c3171e5d3d5e0918ebe8aaf16d42f145558aaa13a42ab47578b22399405582490eae06cc0da836707713d5605381b904913d4e07180e9004906be02481ae9ea3039c0a94f438b223d0a7a7c56704253d3631486549e971cc43a94e7384be39ca7a4c0c304e13d1e26b8e319c62194a7a2c343068211c27a1c0ab04913d062f882ac9e333c643974f3f825205ca21cc497087139960558e648f131e240f54f3d82c602d278ac039069939fe73f8d428f1302d404f85410386141c2fd87889c3f1d043a84c299852387c2068f148e8b1d143a74f3b9e1e0d2277cc6a51df13ce63518e5c9e6f03dc2224f358a36154a799c11f02420092798c7450e593cbe0918eba9e5b19e434086689e5717e43494f2986f23c9e2bf83a49e4b16e43494f23808238e2790c04102293c7e24b8699055d3c7635584e29c7f133471f4f1b81ca03840124f198e820f7a78bc75509a53c567288df08b17090c124858b04253c4e09e8f119d0e1d3c26a4f0f8dc21c82786c16902293c2e316837908bd3c2616381149e0f026c1d34f058c7e11da781c093011e0092780c0f505813bce31c8ef29dff027c05a4ef3824e09bc17c47958ade1a5c24f811b0c520de432a8ef308bd1b4e36987949dfb014c0df4efb8a6606fa77cc4b109c53bde09284749deb14f41b34ef38e321e4a774c12f0c7e11d2759c0a10e4d399e0508e669d3f1d3c743813c9d3b145c2a94e8f8af60d541d34e8b806e1aca73ec10902e539e61de837906aa37fa737c7550ee939ae05081ff1ccf161c3934e658b221c9a72bc5310aa5394628c834a9c631d7c3a746f18de21b326b8c0410d67146c0cd404f809e01440b9400980121aca6afc585076d2fa62888be88e9718a43a5479d806e3a4a3cdc40117e51e6638782de8f2f033c2df82768f23002c00a80ea8f1f05d47744209830a08223c5c09d1c611b2e24286ca8f130cc474742478302091a3c2c3311abd1dfe0ba8e8a8ef300ac73247738a16395a3acc1851ae1130e265875888bb130c22e46318c6239ba3b8c1771d651da62af8e9e8eaf0d0474e474b898639e23a4c02f1ca11a861a08e7c89b300c473343818d4239aa0c5c177031507e60bd81f883f705ec0fd435b86720e02157c4c109b10aae19582ae835f05e40d741ad82f206b20d5c1790355099e19582aa84770cb411d419182ee06420c6c1770319064e0bb819282fb05f41334337866e0d6a22fc4c308bd0e9626383a48e771d5c39d46d18eae1b42399c7570e651c663ab87488df71c6437d46e18e321b8235fc7190d7d1c0e38c870280131d2c00447378e961cda3b0c7730ee11cc63b987308a571e1429547398f0a1ce2382c7850e091d063c287408ebf1e443c747458f221d12394c7910e511c463c887108dab1e6436a415f8f32057a3a1c7990e851cf63cc873c8e571e64395470f8f321c3a383c7990e0d1d763b487788e2f1da438b46f98efe1be2385c78b0e151bde3c586f689cf1e2427346af8f121aba39ac7890e6919d63ce86748eb71e6c33a46d58f2e19d2295c7610a55139e3ad84e68d9b1d7c27346b38eba139a0afc6d502bd002635980088d5f1abc004443982ea130426c874f0f221b3408c813b0f1e18ac329874d0f321c3c14682df86520b7a21bc4c5086d0f7e2628438874f131c1d3433b86760f7a26bc4c109ad134e26084d289ab130426a4ee383ba3b8a76fc32f1dbd3b1e0c08ec69d7f0cbc75f4ea58a323a920cec17f033907f62af81fc9d1b0d047464e958b7e) (ReplayFast.packedGroup 6 0x1a1c33f8665157e147c5384abf8532011449c864f157e08e45414abf853226ce19988ee924f0114343867f066627bc38f866513fa27c414989268dd33e747d486e903ca27e2374c32f066209cc2768f9d0a163ecc37449278c9e08e447a46e98e3e1a1c33f86650a3e079455b451f853e147a285cfb3166e3ea450986e9159e0a64022832f06620ccc13984fb1f4629ec2858a928dd307947ce450b847223ba189c3130a22142c57d4313865e0cc47d6850d124e2cda12bc25d04ae14542898e3a84af3ea402289b3058e072412b8fb3142a0c4c37449db865e0c7404a831e8dd30b1c0b588710a4301e408a4257808a26cc0e48af30066293c1978331052a064436f86dd0d8e1af43ae8fab0dd2095c2018b2484af011401981c9052a064436f86bd1f561b6c37c8521069201140e48fb1008a13ec2da8fa3157e2a5453e83cb0472086412b46e9949e103456486e913b52b262068fb10b4a17443028ac89f630cbc1988272959302cc348867f00f2168c2aa49b395e63ea47d88033149e01144d98ac91f6a0a840c886df0d7a3edc7d589da9f6b3ecc019804513c6012454a8fb5166d2b264d98033149e0cbc198811315923edc4938ad09f6f0a847d78190936727e47db811313653ede4f88033008a01245098fb5844e2c46588818e9f670cbc19889269f6301140e581c7137e044c5404af39f522bcc5004faf880a02ec7584fab8092018a579ca8504ba293c5798fab042e1dc47d6c25d1c753eae20a8a7304321dc471d4fa9865e0cc47a441f7835207dc2734fa78322071c0e48a8084ab08e412a4fa3865e0ccc5334f99833e07aa790c4010ba12c964938b2e957f278c0598b2494bb08e454249df844e088453546e98176036a189c297054227e2022c04506620ccc1a781bd03ba078455f89df1e421ba418989e1806600b44db431386620ccc0de81dd062629241988333037a07740f08533038626dc52e8a2f06da011c0e280670d761be44f04f098a1a290a4f0c331066606f428b81dd143a14cc0e18013001607147848097042e096c2ca89e09e130534586ca3f0732290a189c331066614cc0e1801500160c4c147827d1e122a745868ab28627145419883330a66070c02381bd038a078452e81910dbe1af41898a89137e0db403443138a2a0cc419981bd038a064429981c30026002c1898217044a08641078a711cc7052c04b43138dbe1af419883330a66070c02381bd038a018c36e871706620ccc29981c3002a002c0de81e113c62c344e4842b0c3a03ac2f081330c860c4a586c42b029603aa374cf2113be2afc19883330a66070c02381bd038a07840ee8a2b139e2a14580802b0dd22a8413e8b0d03162c4673186de961b085c10c820f14e5278630e854c93bf0cc419981bd03be07844ef89ea8e3b1c741a449df957e0cc41998533038606f40e281e103ba277c5158513139e00ac14b81910dbe1af4023806293bf0cc419985330386011c0de81c503c2077452e8fa313c2101c51f89df1f322c324f0c51113c2298c1b68b0d07322c424f0c9df073227827d1c331066614cc0e180150016053421280ea9cc71af40314a63805a298c1a44abf86620ccc29981c3008e06f40e281df03c2077452e8a2315022aec4e28abf0a2a00cc1b68e63042e08641078a6e9e430cc419981bd03be07844f546f18abe1bc40fe4a5b9e4238e2107c32f06620ccc1078a5b04193e661b68f7e9f2b02e406d4f93805e075c7be4f9189f6177a79dcf3b03213c261978331066609cc13884f5002a070a71dc32f06622c044938aa094cf020410a4a65865e0ccc4ddc0831375298e39086bf00d1298635786d70321297619883330a7a017c0e14a5b89e6004c0e14a59846a025a52ac4611ced294e02a83668a3b3ac40c9442d8a3a10b41a54a4f865e0cc406785bf04f11bfe28c86fe94330f5405a4415865e0ccc213435181b63b9c2e8404586a2105450c804503ca079c529816b1e1129360a8866293d705ac08a49278b6a09ca1a8ca6506a2299c198832f1e92293c343867f13d6249c1978415143208cc18d492786a20cc41978f49149e105450c80410d0e19fc1998a551c7213ac1078a65149a249c0a78663063929565328331065e3d24527835114b2293402284151432065438f892794ce1a1c197867f14aa1994143864f05ba249a52cca67082a2864343867f045a29944f5c66514aa0a1c28fc64f12710d4653284151432147c1a88a5907320e4c1cb8a6314b62974217861d0bc613d427d8e8107aa15324ddc569042910567ca8a4f082a0a244f5827d1f251056022841503d226ec0158a6114b2146408889eb1f3238ec36f86c701b60fe41a54005800a018a71dc415008a07a44dd802b038a06442878a6494c3105402281e9137600ac0e2851503221b7c363862502223e9c4f54429829a388a213c0810419105602281c51f46296471d83f9082a109c2148a6114ce27ac05d8f909f1b00bc7c64e3b8a3205ac71d4fa3808a071428a803303221b7c3638fa313d63e6406d840d14ce18747d189eb006601140e2851503221b7c3638fa79f32036c2068a67080629842d983f91f4b145c2f14fa3808a061c08781ea9f2f14c41b34f95808a0714197833104e609c47348f490b6a02dc53089eb14ce10141508f91805e144c7c6ceb1032135c63ae86dc808b))) (q (ReplayFast.packedGroup 6 0x69428a8033066a01140bc869102de05440f881910dae107c59781f30226278c02486af00fa2c842308a551d1a12dc27d84dd07de10ec1db41f3808a0cc41998ad1054e23ac11c8a9483e301140e3841f152907be0228a11083e1c0450a81ef038e27c20f7c401141a14540198045032207bc36b84e50a4614a43918a0508760d841b383a1002a0fc422d8461141201f41ad41ef8a2a00cc19a804502f216ac14584010322283436b84e70ab2157c52a8a08834f0e6450941a5834627bc204840d14f2107c53e4009834600244f781a314da0a2449641a384621052004c009008a07dc4fa8ab305420ccc53f823911e100260fb81a70e0200240fb87010a2a00cc19a86e904322a52004c0b90a2a00cc19a804502f20cbc19985ab03ea1d240c8821703de068c0d281a111fe07c40f9800883eb02e475841a78e02145401983350e161c5c0f78045065e0ccc46188af04c207d40d3470185160a2450a41f783ee1c0420f839114211c5e1108a128e0301f4022833307262ac414480b90e2e07bc47881a78a2a00cc19a81790342069c53041ef865e0cc4199894911f607bc45f41f783ee14540198335154628241448b1d04421ba20fbc70114262ac428a8033051207dc0c9873784322a4a0fbc33503ed1c5e28a8033066a1c2e10b86e88e03088438089f50e161b5c39a83991422054433084bd08b611845068311817a0c42385c51500660cc40c9818f04fa07147c789f88e03088428a8033066a107c36482890dd3064c0fbc1f70dad1b261cc8aae883f0cbc0a88661063d0c462d6833a84c70c4c12b8311153a2b544fe83350066145414481a90dae2b84131839315b229940fb8a7084c727f42068ae308062b742d9840915be2b840198515153a0a240d486d70d6201141c98ad9072e0d1c2308adb1d1a0fbc1d4843506ba2b5a0fbc04502f20cbc198833312362484478826303ed06a60228191038e2a0a03dc04502f20cbc199826311de06a40d386cd0d5e156403d821486230c4c12b841f1402095c5508283008a0cbc199831114e60b7452e88ec862302e401782830d0e19fc5328fa315d62bec2ac84eb09f60ce428786c30dae1b8437e86c90c86199430e83108d9301140bc83330bca2c042d5864f0d9a09940d488f4862300bc141850f04561b0c36e86db0e2e1d8c1888a731f46156427985770b2a1532188c2dd06211b0e02281910326071c10b821f082a29aa2e7c23913e1107e197841f0d8627d4141892105ba173a361c29b1259107e20f89f5080610345558ab30b661b0c54c861f1f491b0e4fa829b0a2a00cc02281c903221b7c35e8ab1068e0e5c55380b313860124034441f808a0cc4141841f0b9e100c20684090d860a9c48c46c38d920e4c59b8acf165629ec2d9861f0d863e8a364c6c914ca3e8c5908ac309d613ec30f85e28d9329f453b8a6f14f229d42d98a550c3e1b0e27585e28b9f27bc28fca6514120e4c509441f85060b741978347123d0c4e12b8a1f083e0c4c4f38a27050a28ac022832f0666173c50d82dd0a3d0c4e12b8a2b06260444511451f8a3e23b22e7ca6514660e4c521441f84ae28ac50f83131446107c51d85ad0b9e0cbc521811113ce1b0c39b831e8d87290c28686430e16292414686c30ba5107e343832f0cfe1b244f3803b0296031418f80eb083e107433146c98b9e1c043bd870b149216ac14686c90dd11c2e197870a8e6f05441cc8a3e8e030cbc363870114921c2e385831f02a22c32385c66116191c06197828d09b21b24099831a8dd3144419785d30c860c840a88a3f0ee6290a364c5ab0a2200c419a804502f208c45218a1b0aba1b0c3b98a3f0d921b342948397072628bc51b8a330752020c23083868d9302e436480da8d8700c405c8f9f0ef5173e3618a3b07f20cbc2e78a3f02a20c7c3308a49081a279c0628e228d87100c08889e686270cbc18986c30dd21c0451d840313ce052c18f47018dd21b0c19785cf063e054451f46e98dd2287a361ca1f0d861ba6513827b008a0a9c32646c3943e1b0c51d8045054e0cbc19883330b9e28fc330815114920c6c140823111d6147c50d45cf8812279c01d85ce8d8710041fd8a490cc228fa326c3311231173e0a58e368a17018401243139e120c4a20cc0b900623e82189ca1f0626279c20c8045054e0cbc198833304f6289c0a5831b0462286c50e823911f110664f38045054e142c05e84191475142e4f38045054e142c51d85ad04ca1c0437e87370eee0cec2e78a4908560cc448d45cf88b6174c3218487147e053421284bc8a1701141538419866210644a74313943e01141538a1d039a09fc01880b901b61b0c38582d084af095c189850b149e28ec515832f06620ccc1388f4904e602dc00d89e709ea169427d84ed0b6a08545248a1b0dd21d9418f831d02a2173c51f864d14851d965248a3b1456279c343832f0cfe190c2e78a4d0635173e20182171486157449387650ef615dc2e785950c0a1532493c4030e6e0cec22d83931cee28ca374c32f09f60ccc10a8a1b1492279c0228a27053e26cc28fc2391439142e022832f06620ccc7d48fb304e209cc7ce801b09f613b410a850b142a29f438f8ae3152a08e428f81e515a1147e199829111dd142e197833104e613b438f8fa91f66142c198832f04e613b427d833304e2006c10a86e9124e) (q (ReplayFast.packedGroup 6 0x221c17a8caf012219441bc8173197a223471a847709520fca3a9c7530ec21662568c6250aa92b3e28d8c8e95932694126891095870a4c4594abf91662ace460830111a92a9e55380811d0a0842558cc8307260e5c6438aa319112aae0a681a8856313b427586830d1e2a9c0408211012e090409182f51ec60ac40638274954f0bdc7b0812b012d2a8e1d58e80953b22541858870953301541b24a95934e0c2c49a4a7b89d613a453d4a7f912a0c3c40b4a7d847e3d6253dc23f037e004c1084a79810e08423c5c1630f1528060158a008de30ce43784a778d063d7a48dc47b123507c614581f094eb0a547c94439860210e24fcc0cb13f1247e240891e88c30cbc2304a7181363ca251bc11d1e1528561e28e8e8cfb03f450a442d885a19f222dc0f508b51da60ba8f1e82f705ec3b44037806e28da537c0a31abd29b62658e2c94cb1ed412587c294c306140c1831d14bb0c9409182f8949f003c0088ed883f715740fd4a4d8b160832524c041029e03aa51fc0bf01d528ee296852f0d250f8625483e0855b17bc1564a338a3607aa1f0c3e1146528de0f38e92946704942394a2f8d121a0c2e08ed8944313dc277854c87d701741b140fb802a03ec1f54a1f8a6a0d9250dc05902e528560db82c29427027c0b94a1194220a241508d7e942330ac1458c00941b28341458289184928365ff82a11af928266f1828b1aed28160f38e8a9403072c58849fd808a072c0e389be93f3059c0b285bd04ed27d626780a302e527c64f88399072637224f8cdbd072a36e24f7c1e5032d279e6138cb3054238724f1c091011a38ba2cdc5710d2e166a4efc08908ce0e2a4e1c081042526ce33d86830cc526c62618f771293132c79f492780f2024404689219c5e045248fc11b11fd246e22e874509a923fe0ba813c91f70a841468a2091f316d42ef402f805e393c0c848f5884612da478c22d0e4d23b639e8780915f1a7474f474982ee1d2475387688ef700f40cd4777818603aa362c6c50eed1de66b881908eef00bc06d4773829a12da3b2c6e30d6d1d8e0198f3a8e6f052c7114717829a1c4626484cb0e17109425b470182960c922acc27505f1106e20d85588dc301243bc404d8746013220ec14f0992132c21786e087e310741f846e99cde166a19bc0c304ed064e28a8192809b013429483368cfb108433e46e59daa183a364c1330d9119f6342867d0992132c25a84b702a2199230fc61f1db91b8633084b88d93190c25d46c3899a132c293465781b63b9c2e9464d8856198a324c59d055d191626584cf1d1917463088ed509a51676737859c8b9f18b43888e728b67055c26d43f1899a132c1f845598b663b121f8c0c507e1149e1a18e948a4b01541b1451f8d32195a28ec63f025e0bda272c05f1de9136676a860a88c31a8c72d445b85a60b0a20fc0b90b560a3406d8ea302f906b602681ac882f105c145828d1671105e59d82a116950c9e319846e862315a41c542638096018a130c10b02e507de092847683eb18d433241f38c023da20c9c033032507be102812b05e106a601d80eb034f006c04b407b8dca1b62004c31304ae00240f981a700f607bc0d48283051227f20d4c1ef0a2a00cc1fc81f513fa06a405c86d70dbe1cd436380dd07f2105c2118add06222b7a0fac1ef0a2a00cc1fc86c30dbe1b1c7ca8045065e0ccc0fa41ef8a2a00cc4fa8a9d05361b0c36f86c708c204d4272407b8a2a00cc131807b153a1b0c36f86c7153a27d41fc80db01be27d405d8aab026a116a03dc51500660cd41fc832f03de285457180b90d861b5c370891d0c9a0b7403d8a7c83df0114197833303de27f40fac51f13de0b742e788ec83df145401980b903de3ac40d441ef817216ac28a80330d861b5c36f86dd0dfa1b1c3ae817d09b20c1c2e941a783e60024189825703ee069c131803307f2068c19381ef008a193415381f513f107be022819f066629b454c8ab114fe07241cb823910c62a9c05981ea834f069c20f8260834f07bc20f81a683df0c9c0f78ab1073213962118aae88c30fe406e80bb082e2aaa193c51500663e9c02241ef817200cc0f7431189120c420fbc31303e6002412b81a3058e1454019833507f201140bc832703ee098c23089f5136227bc5098a15044215742d581930dae1b74273875d0a4e14942e985d10c8a192436a87810c1d11860fb826303460fe423085150066139428e81f5032514760d1873714f513960d18515006607d44ef819288c3098c019804502f229b45588ab304421d247d78aab0732116e2098aae84c71c044fa82a1156507de20f81f704c309845098289156109860d382890d9107de28a803304c21b7c36381a703ee02e43648ab0834f069c5084261865e0cc40c98191042e071418e85d905b107de1fc80da83e700241fc831304ae2a84500802f051202e40f981a314e607dc57d82210a3907ce5508a01051200bc56a81f30d8607de2878afa83e72a8450080b9051200bc0f7c3f91d610026131800903de28020f8c5130b56064413286fd0dad07be189825715420a2419988ef034629cc52e80448013098c18982570011069630f8eae801300240d289f508121034557841f1565069600481a50812101c1fd8a1503e628320d2c009034a07bc201840d03e22cd459481f38a2e16cc30e85e283e3103420180b90512) (ReplayFast.packedGroup 6 0x7545688acf0b22231c5f582411b5e02cc5cc45d795a2013c42b88d103aa074c56788cf0b221a7c46383c70bae0bec6018141103a05d424a82af188e1d3c743891f027e30d44664141814213bc27486910d1e02340488147062e05cc38d81408baf074c2eb8c02988f36b40598b96987b1a0c33d85170cc530d625388b301aa23222ebcacf0b22231c1e3869f0d0619ec33286690b86175c23c85d111a5300e46a8acf0b22231c1e3869f0af215bc24985991e2e1dd25f5c3c511892d566ea84dd1b9d2c8606a813e828331b42c5413f827e05540a046719d6e19c4304471b8d221a3c7198f6302e6162c08f81b90049099e06a871a826f1e1c3c086d10e0e099c155828902ae04da53eca7d05420a246928c3d1b0529f661a8bed0516270c1708c028c8f125c3b48e89028110e60c8818d04322faa218c6990871013e02780790c8d053610e8c4680ef049c03b404f8c8e10c40a684ef0d221a3c01a86f1016602b453e8adb163a013c0408b2094fb146c28c86f10b2213ac53d8a7d16aa3a3c3288c4c964b094444383c51d1d2c8601280f102e5191e323843109d613a45908a330a32146c63d8ca5189625cc7ac8b249897146c28c84eb0b22312a63dc51b0a3213ac53e8e9109d6164411f8b55072e0e3463d4ca9910e0f1c4474c6d80b60702590c4310de202842c88b210aa92c9671d8b5506da2c925a2c1d9039a2d12626c36b1649312e1ec8e8109ba39ba5ffc42106992f6e6548bdb051a31b25aace9319392c96626821d194d191e089864683c7078c3ce4647886213ac274851b0a322c942c98e91075e0eac4b98647043a2ffc7ac8b5518953a4628c84eb1eb238ec62889731d220dc4749c21d189525ce4b9824d12052c960a68b2515a13a467528b5b06e232d2378c6f1049a09444344e8f92e609444424e8b825e0be2737c761195e32741c88cbc8de31bc44484e5b80be06fa72ac9731c9f26041e1899e856b016c15a4add814a2b7271dcb5b1c5b08745a34dc9882e2d7253eca7d18a332d410e8c5096732d5c59c8c96963b058c58e82428887017422183669b730b8c13b490f86aa383a2e2c5c506d11bc6125890e86d31644348868f06d23a4400986f09aff16441ec45c58b221a443478443143e004c05385c49afb0f4c5584d71814216446afc3d90169182e34a85c90c152cde7218172886310c44684b25814235c405a4b21816a115c1ec44318a3610c459280790a2e2b3c45985910aaa1944227810f16422f6c63c829919512c960a6851b086213ac27486910d122c942a481eb166e22cc64d867d1e0206c407a859313ea045403f82e300761d6264dcaf311a52cde59b8c7e964b146c2188acf0b22146428b84ed09d223142aa8455089e0d845908b2b16a6324c6548b2503b22172595cc7716562d3261ec2e11385191e752864716b51bc602e85c58b163954121459780163282027c6910d1e004c0278c9b15b50ad615a81c0886314640a6851b09d614242748ad103d215240ef8d5f118a165c6b8859311a60eac1d7876117fe2d542188c95187a05e42948f5902a2312c18d823905b622ac2e286f096ab0db41c98b549ae3077c28b86830cf6164454a8091064a0f6426e86628b2f165c2758c3f1d0a3d6462882391159357e0ef854903d2071428b84eb0a1213a47528b5b197e310c0248d5f06da0dc46538cb5075e35642c9800b1529357e45a88dd0b96298a656c4211ca132961d7805f06c9328603f8147012d326e172858a98f73a046574c25889223225ffcc930726328259cc36d19452cde28c8c7703d62d3459b8b389677012c5314b398b2e31f427584e90b260eac1c98c7a966f16440d98d5918f20db44624b2f80be3562595c36d18f12c96206840117b63b046524b21918e23141aa88ca956313ac2748ab0963b0b94043858a961b0b941094b018d3a1b9a579c2cb11792b8e0ba86e695bb02041214ad986aa0f7a567c857049e22b2561c5ef0c1504de0ad813695633a142c980a301692a9e00d807f0ab12a5627784eb0d1e2b6c05089c30102025c4f18f62948b121c325c3791c310536325814c8dcf1b9426d464b8a2e1a0c33d86650dce192a520c5ef0c1d1d863b08c9b072a32523b0c393073232b23adc75509a6233a373c22911a208a4120464b8a36192a33acd59001601743ad465180aa3562325c51909d62ac2120c56f11a9053627586830cf62b3c28b8665029a146c63f8cbf05260904325821b18a602041088591047e28cc494892b152a0f140598cb484832b3c28b814d0a3631fc65f867b0d06199427784eb0c96086c6298081138629ec1088c430b2209040e687611121192e63f8ac3197d0536341867b0cca2b4428d8cbf15b22b3c54a8acf0436314c27580810422164411b89c30a3232740f48b5b005a077c62180490a920714163814d054a06ac15886e700161af46ac80670c8f0db4653414d810208442c88579029a26144d4897712b20f1434d8adc829b0204108859116b6291452086830af20c3c32586470ca232f40a68831105a19d441f414d938602440a68e2b154e0f645f08caf095e1294206898906f225e256cc6830cf61994568851b197e152456c4add8bde166430787830edd19d61b885ef0ce92b6e050824295b3235446985c911651d8610d8c5301021a44341868f04a229fc0918e2b112a)))) (q (q (ReplayFast.packedGroup 6 0x1465068bda809f1bc456788d0800b13c4028807909e2013c0288005044e08640a08191044a13ac12985170a9201ec15889ad12760ce454a803b14f90ce6341867b1bae19942e489ae85630b1c05082270d221a0c347867b0af225d416980b50d36252c49483bb0b3217bc3b787090f06182414585c9055a25dc0768665163a05ca131ce5f00c501ee0a084f1009e0144002825315b613ac4e18add0a32145c1138219032202842c88237044a071428484e90d221a3c05a8aa304c62c742e28173020629f403d83d884c714645d28dbf06da19d46e24253844e08640ef81918b22061c0f585170a32067c0d9823f1a4a175c50f8d0d03223dfc0258d1c83f70fcc5e2414189d613a42c984f1009e001410c82270a3225cc2758f5916ee050468b836d1a460ebc68e419189d22ddc0a08d171a460db46528d1c80f710fc0c88bb1176e00cc03d41918056064436b86e3112106b61758172800b13c40288079000905ee065817280fb063c36d86f904b5001646888c5000a13c41588ab109d613a42c983ab075e13c403e800500a2071402785091eb214640ef86b502f62d8c5d38ba9035a2dc20bdc033031e1b6c37c825307262d9411c8b7280fb001427882b109e2013c2848051038a2ac427584e90b260ebc1d5807d0a323d6419c86b480fb13c402881df000b23142748ab109e2013c0c3805103d632942a48519038a13ac2848aa300fa08dc2c8823f03620f6400281fb17222ea45b88c9b02f63a9c0c641fb846e13a42848033031e1b5c37581fb094205ec5df41fb872613741cc8bbc800b0714015818f0dae1b7c37586bd000a098c6ec817b1a2500160e2836d10361bb400281fa82ef13c4277892080fb13ac5588aa309d213c4027818700a207ac65285490a32145c1dd81c50a1215e42c98f5911a60e846be869b02ee01f42cc8bbf17621dd41c8875a80fb1a6c2b7856d06e62e444e889cd17522dc45d9807d052e181c0c683750dae1c94375872306b50dce019834707260e640c789d713aa2e4c5e08bbd0dba0a5c303875d0ba6169c2d486d5113a2eea0bbc8d30d36067c0e281770a1215e4015818f0dae1bac39183730b321dbc3b5852b15fa36646fe8af91bd2345c303807d0abe0d6e0fe86d50c5a0d6a295c33506da2c3c68e8da11626384c70286070abe14ac36686d486e714240e2802b031e1b743ae86df0d7a1b5c469869b0af215bc2b688a304c61c8c3758d8f1bb2344c5748de315ce0dca451c36d068e0e4c1cc8d9d160a381c5838e03052e181c2e985a70b521b54700889d8e9a104c26988e28d9b169c27343738c0e01f40fe837306b61c9431686d4867300ac0c786d70dbe1bac35e86cd04c6344c66b83391bb11b36015818f0db61be41b682530d9a08e4376c3931a311b361c98ce48d6b10fc2ad8b77177e2edc0d6c239035a1bb40bd455b8092280219cc23902f50ac646284eb009e01445588aa3015e077c28c8517038a05dc284868f046e164456d8add13862274451867511522d8c5d48bb3174e0ce42ad81ad0a521b8c35a86cd0dae16ac0c78b8b004e0b8415848a98066063c36b86e3115206b41c98b6491530e4c5da48a389d601440ef8adb13862b742c88237154602bc28c81c5009e1424347802b031e1b5c3718d7f0cea243c45181ad09ba22a2451c4dd1145243e1b683930732137470148a999b20e5466f48a39bbe0e546ec489d89d6077c56d89c303da2b742c88237156202bc28c81c50a121a3c44e85d7176200cc0c786d70dc606b433a8bb6913b13ac56d89c315ba164411b8aa3015e1464284868f0056063c36b86e307b219d421f8891903606b46f0481b86da381426e83911c1d01ee0d6807b03211c6e08082c28c97171c308414186e205022ebcb77047e2daa250c23f13c50fce6f8836d1c1106b629481ac86d339247b742419a2a346c1b68b748413032c6dc41418a32345a028c04f048201441288c3480a3014412086f1014216440278219044e0894275868307e605044518e810412206c2eb80b3113a0da458e84dd08ea128445445d78d221a3c2eb8ab08413028427786910d1e08220a0c241009e0894113821900a20fcc378859109d6221c74083c10282192c01a80b3012e0204691464b902e16442758e81110e028434180b5110a0da458e84dd08ea2234250c4890c9510fe6708beb16d50da628c8a7a8283164444380a109de13a434886830d1e0234048871b0282051c0a8889502e611d46368e35111a0da44458885090e243a1f9c6f10142164427586910d061a3c68889c31122228c7408dcb06f222a4097847508ee0bd40b984a1087e0fca448c6f10b2213ac341888711223a046e58379111a04bc26e847491231bc42c88b251b9d014612086f1009e01446018891186b062449a4891809e090437880511122300e2c882270af20944654888f102e1a7c0ba84950ea71d4c1574beb86da33a253dc4e914f6278e6528b771a2e0db468e405184821bc4050804f0432089c11284ef0d221a3c04680910e360144104c14713c605ca028c091014213bc27684eb0d061a3c68889c31ec6048c17a80c7041201446b84417830e105c5a182891719090612088d08baf00d46508e7c8483175c568804f10ae07540e984eb159e16444638beb04823a0461e84a3119a0de46d280b317250906027885703a6) (q (ReplayFast.packedGroup 6 0xd663e185830b021f1c28385850d1203d416982c10ba216d413585f114da0e143088daa854703bc46482670b0a0a8c3e088bd06b217bc26c42a391921f04295869d0b0616142c080050d0622b43e187c7118e141c1ac82a3091a136426985ed0e9a232c39583e714e22332151c7c11036123c45182fb093a2aca133c0ef119214ac00284d71166160c2c086830d120a8c1638af31e020afc33e87c7103a116c28386f51c4e099c08c88c085470a8c40e85cb0d3a0f7c76942a38b061604341868901ea0b4c16082bf04ba20742e5869d01aa3b4c3a887c70e0a141c37a82a289af22cc3e084d710390f7e3a883df1179135e2e5869d09ae3b4a3e0c2cf10ad03be07788d08f3313d427d85928c23184446343e787ce29b237ac2fb05fe127446045f1863a2acc6c6449d84d60bcc53c82f4892f05a405a413b893a04ea1cfc695092d03be0778457073d03be0778455073f165409cc0050c4d03be46788c9073e1bd4459852b0b2a013c462844f11960f3416b8079027220743e088bd0be203bc3e284370e7a1d343cc47c587b60f7453688cc8f831a0c33d80f5022a1874332814f0cc504e634f852b0b2a013c03c80050d221a3c0ba84911da603543a6874f0e563a1c3e0819d0efe07ac08b8e4102711f0604c80a3142a231a37ac8cf0dea22ca3b4c0f708b104e634886830d1e19ec76181c300ae03cc0b98115022e034c09c46f59192234c34f85cb079a1f043c387690a56165402780050d221a0c347867b0d121bd23e0c7550f33123403d4769917a2bcc561439f9192233c46a83cd119e123c462807b0e9e1ca41cf46f588b63b0c2a6449782ea125a1cfc56f073d1b3608c82ff1d550afe0c08185057d19c62b18f5889af3b5406b4497861a125c2e4867109ad1abe7bc81728c4f14b42a6437789b60ddc3a8452b8c4e115c295466f861a2072313c5870b1e00142a645c381de2b621bbc78306ee170c7b345eb83660182295c0a10a56161c2c885ea8c230de446645eb80f2357a2e8c185068616fc283452b8b0e00142c785508a3f052404b43778be203bc34186890e821c241bb44e78306060456d4377886e3d041ed825d0b81035e308866f0c1900160028547000a161c1bb85850b4e035c3ad824b077a221a207c907049622221bbc0d7000a161429540d781ae00142c2858709d613a42a3851b0b3e3d64255837707c31b346284377919e231c4628857089a0d8446583551946071c67340d781ae00142c3837707c207142a285c487c300142a3800501ae1514449437d8eaa0d5a1bbc0d7000a151446943578d32243a06bc0d7000a161c1ab8377049623ba1bbc0050a8e035c43843579166035e00285850b0e035c0e2835706b2092c2d383c312090d6646283c3118d0d5e00285850b0e035c167869d0d0615e41ab824b120a0d64489891f0c221e1c3aa873309b6134c0ac817508fa0e94410890b06ee12821abc0d7000a161c2c288c5059e1a7445688c706ae235427388c90b9612342e843578d3a1a0c2bc85c90c221e1c3aa87330ed2134c783881d091e11fc1aa88c9119a0f8446540d7800a16142c380d706ae151c2d383c3110d0d5e002858701ae0d5c3cc85850d3a151c1be437b81860dea1bec6830af2169c443837d09a61d343a7872b1d0e3c9c7838a7106ee0d54446888b0942112440b888906122c821bec479091a26cc2ed888886af00142a3835686b30c2c47043578f32035c34e8605000a16142c385790d12206c44385c90616026c249851f1146067c16387850591035e002858509a215b400283570b0a1e6434e85950af2231c12d87c10f8a231437a84e71192172c246834709a61d443a687390e56103c2088f271e0e02ec06b837d06b21aba273c6830cf6176c3318479094e2244269437b884a29221abc799000a1614196869d098216542848579118e096c3e087c5118a235437a849309a61d343958f271e0e0dec1ab84e70c4e17ac36a451f89a61d343a786f30ebe08ec10e851e89b31a742e5848d09b11e663cc8004923f1a0c33d85c30b961994331890705f611e425984a71042227448547998b0e151c43441558f1a05543cc46e78bde290412f86e70f02055c38382ac921f124c26948e381aa1042470c49311471a742e488a291531a7457148a389a619c63a8874f0f061d7c338489d82ea13543a78e87123d02160428210912323347a58a7090372354489824b11291dbe51b876b9e6229c2376c47702c21112366c2270d991b4e07786ec8ca7026c1adc0ef06b504ee32986d302751d6e1de89048e4b241448189091cf2242a391c5cd126d1bb61de835a8d9b348c10c8cb48d6b2434125888e8ceb0efc1e489688c130efc1e488968c0f0de431485d79e9a3e043c9435b86aa17c41ad45cf882611da2e2c893049624422d3c8850496240a1bfc37f09cd15b62b683c9077a23822b6c8db077e235a26cc4d909a5157e1c783971d0237aa295c8c7077a231203ecdf3196e33d401981c700f912ae77e8eec893308645bb439f89320d1c1cf44a189563bda21fc69d09b5105e78881388203040416243f3861a191a1efc78315850eae56e858a86570cac2e74375942232dc5ee828d18dd0dce20b8dc886b73c641d3433989060de46f342b188ea11bc0948ebc84a70d54028419186aa17b41ef41418d3e136a03dc69f09a5) (ReplayFast.packedGroup 6 0x24cc49888af104501f609c808f012a1a0c2c285830b02203422d835906b60b1c169807d077602d40b1854711da3e0c1bb823504b608521bbc44d1f0616141dd80b502c6026409c8093011e203404a868304620fcc18f84bd0f8a0ddc23b85031d790fce17d8479089a161409c8579062a128c2af85850d5e1c1448786f501ae1e1c3688719027e0354497845d12610d6e0478581012602540f5859f0a8e060405a878902d2008c711811480fb116c1ac8139011e161440685810b060254341807d046a08541f983d71f0602d40b1854704b70bd42ab85d119c611dc25e407d82220b4c09c845b01260d641a6808f0b0a203404a81c50d0615e411883f307ae3e0c22680b50132058c2a381df00fa242c18f407d9d5e08c42ca82170abe190c74b825b00fa1bec37b87670db20d6c2e58c290872313c2bb435b92d6261c4a7835b12f10fce085811105a604e422d809306b2023c22c83f30b3e02d224ec0d5183d0fce2c185850d12058c0578059088a151c73486110a06178c1ba87cc86b30d6422988ec86ef058c34187c505f223847bc43598272116c2cf8547069e02d404f816301321124229808f0b0a20342c08583012a1a0c2bc8377046a1fa40c1821505ea174423b84bb11f210cc06983591ea50dde09c845b0b3e151c05a809f02d2058c04c844908a6023c2c28581012602542bc868904620ddc16982bf1e021e2408a875901a63dd41acc72f06b10dde09c845b0b3e151c05a809f012a0fcc0f582c70892114c2c285790e761cfc1bb879f0f9205d424e43778af2161422984490e7e02643ec8ed90baa0dda2edc5db1365116e09c808f0b0a20342c18093012a1a0c2bc868902fe08bc11981951d9e167c05a809902c605a404f805903ca077417b81150c22116c0698e3708ee1ec440d87250abe1c1448786e50d960bfc66482391a09243e4ae83bd12b5206e40d890f0d9624ac497892906b62462365c2cb128e253c4a8882d12a60bfc365490f9b5e364c409c3931b491ec6069858508a61fa47a98675121d0d6649b87b1102a0d64409490f8fee1fbc3d083590f9d2426165895906b220b21bbc5790ff6243c1bb89091231243e4108833105a0f7c418490986ee0e7c4ac48e38d221a3c3448061088a0d0c7b5473b8e76268239fc90d132a25fc04d873e91c3140413a478f9342269441f89650d3e0bfc3c7481b92ea265c4c1835b12ad0fce34886830d1e19ec1f9480d8ac20e22400c99f11c2269a3fdc999106e0e7c49745b38bda16ca3f4c6830cf6338c21186688e5f1fbc34e87eb0bda1f943f085b386aa0e9c397872b0e821d342d98ad88e7724444ba899713060f7c4ab46118d1218422eac57908921f6476c85d50e7626ca3ecc7e90fb220043fd835b10191fa63eb87cb0fca1f841ef87ea8e7715e423c84a70e76265439fc97f12e20d6c4aa473b8d3a134c3a8874d0f061cac39d85ed0c1d1cee484897b14e2264a2e1c07f0e7d147e065827185c609c202cc05906c9126603f851e87cf12645ad434b8ac6084209cc34b02710ebe05183af01690d2e002834b07cd0dde34e817506ed0fce76181c286b305d41f9434b82721fa4344807907ae3e0c05a845302d20d643f483d700f202d404c844d0b0a15e41a5855f92ae25d44c186d3132d0d2e3f485c301de00141eb85871f06114c1a585811eb2161440d8ead0dea157a2e1c0ef000a0f5c03c8587016a16147c18453069602740b481630b0211e47ac860d0946025c01d8a4f007a04541f082c70d5e1bd438280d70f0e1c6439d85c3125625a41a388e28b87170c75a83bd12b628dc4b745c38b0216142afc55f0b85242e3e282f904ea06142808f7891db161433a47e9800a161c07785811eb2161433a859f10351f8e1138d10893b1a743ef87e9093a1f8a448c143012d1b2e2f686ca903706741f047c5804600847798ed88ceb19d44bf83bd12e11f0641a834710611dae01180c5145d1c1641983bd1061184622283430c211bd635785cb0dcb24ac1de89288d5f25e41de896a8cfb19d43f746118b0a1a4434786891db238d407d86ae8c1b12c47c145c381de00142e145f1979e08745f045c39a4a08640ce8cbe8a570f041bc8e1689af0874624443f844e08645f642a3892a1dfa128c43f0bda1b920aac7f304a21eda077c15501de152c151438189660e02151c52b02aa03bc2c28457119e15e426b82a30b061a2407a82c30b6b167c25544d782aa14ac07782d50b0a15e4151c44f054512761e18355093a136a135c52d0aa105560aa845302aa03bc135852b00f2167c05a8169013a16d4467844909ad16d6169811501d2039c04b44d78b0a15e4151c8c7118a0f0c151449d9e963c1a247c01706c90f9e2c1855287bf026c1e1835a82ab234c0aa80ef07ae09ac03c80b5013e05a42c28583089a14ac7c180050d1206741ac81c303d60b1c46288c9118e232c45988bd0bda170c2e588ed0c190d661698f01022a030c21442a3915a231c4658653117909ae0778583000a154a0aac15511a5099e0c0817f03d5055646788b304ce03bc46485830b0a160429580050d120a8c1638af3057e3c0445687c7118e09742e8850704d623040aa8a6d119a11ec51b83bf0ed5055646085cb11aa2acc247862b1d6e05547a342a3854603bc4648267000a172c2c288c706b222f42f783bf09b1))) (q (ReplayFast.packedGroup 6 0xc460458310942303dc4d880b4941b0f5402c4a018a8a14fc28349f1800a168a40ace250385202640482a105162ff2173c2e71e9d20265ec828d18d5201e27984eb0aa51f4e2de82728b8f171c40488150b961f522e3c5c7100e17243e94723966e392a052c013014a070472545c78b8e1c8a2dbc5bb0b6e1a4a4f1c5f90d2616ec22240599ab214c402c805f1c95275e29981c08b6316c42d7869293ab077c76d49d18c6a0be24e6c6a71cb917d635583d71cb917ce2fa85f30a0d26be16a8784935b0f542c283ed8d46168a036c3ed08ed01ae036800100d50d661b083590a721a4a4d5ca3b0a99191e3238da28bd71394124859106b10916122802519ba014c124407380e617aa4d4c0f50229269e27c84f10a99123e27c848e908f231434dc929061625da1a6c8471a8e35942068bf6855b061407880f50559010e021834c82831a6c1e781408c5f151429f862e934b15042a3862e81bf145420180d981763e32001c0df000603623bac1df15a1192634f81750c9116661bc857b0d2e15bc24386290b321dd438c873308be05741d2498b902e2254183887e9037206c44749899c5e26c23e2c6a50f89157e34e855e88b71a6c22d40fb8bf203ea250c63309411c6e300871a8a7b14f472d4987862e3d5a4bcc88512ea0b344a54969871e364201cc03917fd15862b0838480ab015450f4909931620d424089888dd30f2c727453780a614da235c08908d604c22cec59d0dd123fe47f890917c523fe200840d17bd1cfe47f873f1ac1211e4238bf9080e2fca423c40b0812352a421c6d311151ba642183c1108d01ee34f86e900f51d4e34f875292cb25a463f896516b525a64b4896503922daa4b4cb99039633424b2c1d703a2310a4b1ccf31cf62f124aec175102d256e0c1817f0469062e0ea818a92a7302460884011819254616688bc929f075c5af494788022fa249dcbb9071a0e5c5df491f871a33ba29bc537037d243e487840d080636ca487cd9b080a3652485c90b167a2d042008b429217242c20684031795242e5d98405175924262018cba8f83072c3e048ff9ac210142068d44834f00340d345d38b52174a47ccc9917b2101464f48ed970a238e5a4822116d91e7e3cf8d4311c62dea3cfc79f11c60dac5be479f8f3e2e02471c36f06e234fa470cd5d04423402424c1751e25206e4cf824f121920063db87f3049e1f2a3fdc4971e7a02d44fa80588fd33cdc22c47d98b1239dc26247c5895a138a3e0c0490d950d2e11f834a8d9700ac7be4535830a14d22dfc5bf0d951ec62868e988f3f0db46a6479b9a9235441b68b848ecf1da43b34797871e0e5c6a0478f99fa088462d478998ba088467f477f90622314181895a8ed33114681821f18c51d9e67d8d3d044231622cec3cb077a212200ec7690229003e007801d012d05062ce81408eab30b42008c1e8e7f1e6c5fa441782ea105a21cc1ff062a08d216fc12908710ab613a85011c5d056e156815b05bd1cee25386628e5f1e5c0f947258ade3e22382c2ff0602210237dc9f11b151bde6c28d8b0726361a37ac49f13451bb614d8c2a8dcb1e0430546d1868e104229ac5350049094634e82508d97033c1fa464797360db46cd45b387861a742d9462796720a5c308cdf31c160db45e345d58d3a0f0c571435f86be01822c9c2390e9115de26d87510f06183c52085ed12a101f603c807c8ac71a0c34486ec8477026c11d455f8d2a268a2abc2ff12b514d6348868f018e05ea03bc12b00ed142e41d8961060e268a21cc43908ed131605183b288eb24d44b182ff1079116e34e899e887311d41f184be87e7027c03043af8d0608c417a8376831700ac730818a86ef158c10a435b82ea125478943598a6a0d8207ec09f01fa01820bbc4e902ed0a8e3f083bd0fc9096e3e787f50b921fda06bc9ab1ca901f606b807d0272023c04980950cf61a44341868f0d120d343138a2104b613ac27684f10a2e06546be8e2f014627d41d78459016a238c08b84450776077c064811507ea034c0978465042a198c11a82fb06b20d6c34d82a306ee25c2151c2a3106a1f04420848d0b8e37ea1bbc9a31316171c2b783471bf90d6e41e899f134e05d4323432b8186388a06bc45301ae0eec05a80a30ce9096e34886830d1e19ec51d862702ef13ac2c940d788a601f409c808f0126025433d86910d060cac29680d70c4e288427584f10a2e06540bb8e2f0b26199411a80d313ea085408b82eb1ad224dc49c893310461a5412d40d7865614b4224845300fa04e40478093012a1a4417d823303d6189c5108181033e13ac0bb8e2f0b26034c2128f5313ea176c0db8117063e04bc06b8359934a26a44d0883f0d3e096e249877e81af096c1ac85c901ae0b2c484895486b3268c42088af13390cae03e8139011e024c34886830d1e19ec085832b1476189c0f28a2103be13ac27882350b26085405189f5075e049c285432b8216044416982c70892114c03e8139011e024c04a867b0d221a0c347857905f628ec313834f1442077c27584f10a2e164c05189f5075e045c0308025019204a4093843308f20cac3c789368657096c1ac899f132a25544cd89610d3613142f6832a86b31a7426987510e9e1e0c7438a4111fe20b206bc25b1002035c3c387810eaa1c1c1ac87fb028205d47b7882c86b326547b7895484b7) (q (ReplayFast.packedGroup 6 0x7dc2c38ee51cce20bc10987b70332261c3e781ad031228d20fbc3dd0fca0d0425087ed06f2076c3e380a1003e1fcc2b985d71aae0c5c0aa81b10b15076e3e383dd0fca007c27e833d067e0d041a1855903ee3b947338505042629b43f683790e121fdc2ba87131c0a37a43f081db06da2efa384c1f7003e13f473382130a02008c13a898683ef15643e383dd0fca1fcc0fb85730baf0d0425087ed0f8e0de46ab8dcb068213bc112819d195d07de3f985590fee0f743f287c70ae20d041a181f7060a1f7453685990fd907de1ee87e5003e13f41a083431b961c241098eb30d0607dc2eb470987ba1f941a083430e111c4e3e3801f09fa0d041a187150e32323c6e582190e26344238cc341068608941828caf0e121f7238ac7c7003e13f41a083430ece355c389c2130e1329b42ebc3790fd9156617d87c707ba1f9400f84fd06820d0c2ac821314da0c5c3f687f70c521c242fa87ef0cfa15d424383790d32175a384c7f70f8e0f743f287f30ae205442ecc3411489156628080231d661a0c0a885d9024615622ecc7dd06820d0c759868303ee1fb40508243033e19ec17d87d707ba1f943e7831d1ce61c4c38a87090e323e2c3fa86630bb21f9c2418a368fab23ac43347af856e07023d3c13309751de62b88f888c9f1a74269432786820d0c1934447867a0cfc1a084a50fda1f841bc84871bce380c1a383550fce111c3f545e5868e13746f245dd8fd60d543f045cd867e0d0c2f785ed0fae07cc3f5413b81aa173409d45c786da1f82252c4a515e50f762c883dc891b1f743148a6d0fd90f7619f834101560ee219ccf830fce0f7424687790b8e11642f28339067a0d0c5d787a715de1894764833d0bba193c6fc47a7867a0cfc3d3464f867a17743278d9705261f5219ccaf3067e29bc08783388bcb140427785e48b8f1de422785c68f570cfc1a085850771177619f8343080238341b6810f1791171e246850109de17741a1833d0f56171c71047ab8a0213bc2ee833d067e0d0c0878baf0b8e1e9e708836d1bf51de63358f2d067e0d0c3bc448d95e6123424188108f4716141d843dd9f061f9c3d7833d067e0d041a18a6f0f4612341a38ddf1bce0d541bc87a70f56113c23786810fd10ce619e8343068e2bdc19c87ff0ffa120c1ee8df486730d1c19e834106aa0ce44054af7867a0cfc1a18ddf1bba0ffc60c4af3824a3d12577c33d067e36f46e1836d174519b6055866c9423305464782a11bad26264c4829d10cd26264c48be3050e2f4a4c4c285053e31ca425c47d092a1234425480980ea262202ac809067e15542988651100e0154529855301460ed41ea84f10b4619fc5088e76901314c42278a5280ab161402a41879012061a15cc2b9009d2b5628a8ad4857304e44e741ad857206b2575c397071e3252573c4eb1f212b8e092864095ab00cc787834892cf0c344b34abb920e093c4c64aa18cf20b12542c2df097529ce051809d071128ae2c3807c8ec714543b149cf814209221dac0a30b0a0f541da4599878216624d7c2cd1231254e07a8c6c82031804080494f9a560a245fc4187830e327a30ac4230c2a1162487c5450be523de27a84ed0a9923ae145829d05422fea433c86705120a6c6ba4867982e0a0c602482f8362092209ec5f7135d046608c830702791cbe3978e528ecb208c382882e8a530c1c48e445f899a3caa1d2c4f509da154a0acc5bd04f104761bc862d023a28dc22f874702b21cc41d243518b5202ec1a843e382520f8c2384145817e03ac0828144835f012c0e7852900ce1d940d746e78d3e0f3c3734745808a26dc0e78a1c88bf0abc3a2845e90cb0a3463247258d2e1c920adc30102b51bae0e481cb16f11b8e4a78cc088c7118c1f7455d921e254a132c0bd04c914662a185490a0d061e0c388091af60a24610425f89e613ac2a741f989e605ee275854c81f30cc407c817b0bee0b020d5c5191cad068e022832f06620ccc5428ae7034629cc5718257154221944e781cf035608cc56a82dd11ee219c15381e5157506ae542804510ca273c0e7804904ae2a8457d81a314e615745718ae7042e0ccc515850f0056063c36b86eb0dc607e40d5825f11dd21965758a8503462b8c197833315de23ac0f4886510cd23ae51581a304ae2a845428ae3008a0cc41998abb054e09f447548658346095c5508a8515c60cc4199886504be218a577caeb04ae2a8454281a315c629cc573832f066608cc0f38ad505ba219a575ca85008a071c5028a2a83472a140228ae7045e28ac0e381a315aa095c5508283042e2bec287818d0dbe1af4199832f13762bac1c78aef0166273c0248ae98056018a573c41515f62a145398ae3043a0ccc4564ae3808a08e45394add8d4e168a568c61d1d390bb607a833105d92b3e07a83310c020bb634982c505da27e2329c57f0ca52b0e26684cf149129f653e834f15ed29f626584cf1d1a2c6c1c98b328ef318743f4470f8a261de42e946e58076398a19dc5a90675056e165825f0bde18ac37287070e1e056a096c12d14f92ace0f085549563145c2a646a98d521a942f04aa386562f9a54ac12f0c7e0bd253ec129004929ee0b1847694f318cc23b4a6d825e3c12527c0a3076918de31b863b0a0d0ede05183b6949314c41b04a2181120e2a2fcc52f0bf2141a132c5ad04c9287e19885f70d25) (ReplayFast.packedGroup 6 0x90e17a82f10ace3d620ffc0a3143107f618b815283ef004431c863d1401076e1838938835b11dc2388633097d06662bf83de831308c4173417d8dd61b8a011c2810045057e2fb82c282ab18d418a8ce282830efc0af413b99f2315c1108d3482331aac1eb85a2803f16b400f40eb87b2028c1dc40bd86f21d2a03dc1670d25008e28885ab04ca1c0c3be8f20803f02f416e817d0dde07f200cc515031d00460c487ef003e1e840ba801907761f8409d87cb00460cf4008849509aa1d34395807b0fda29c43f287cf023211543f384b701d60d1c24e4119867e028c1a083b90af229bc3f981890fde007c3d081750fc204ec3fa814100fa200203dc1890fde007c3d0817500320eec24a84d50e9e3a1c08c87f706820d0c5368327094e06643ee401f80320eec0c487ef02321fdc09d87cb067e0d0425087ed02aa1f9453787f30afa11f400f87c70ae601ea00fc13b0f960cb419f81550fca29bc3f9857d03121fbc34f834102321fdc25087ed003211f41dd84d30e9a130426780a30772007c3ee862d0daa17343fa868306320e0408c87f702aa1f9426780a3067e0d041dc801f0fba12843f681890fde006423e83bb14de1fcc34f84d30e9a1d0c34483430fce117479b87ea803f007c0088987055a3d8a0aac1190fee04ec0d681550fb906b609d87cb068204643fb84a10fda00641dd81890fde057e23e876e82ab007c27e8f2f012a084200cc7e103121fbc08c87f7067a0cfc1a084c50fca0f0c00c87a109421fb41bc8f711bca12cc1a387e6803306243f787e1067e0d0426287e5078604ec3e5809b0afe130408c87f7065a14040118019067a13dc1a18175092a13543a6872b074e29c41aa87ed0fd629b419384a702aa07cc13c87e7022e070c3eb834702be336c1548d78831304643fb813b0f960cf419f81891df2183404a80b30fe61f1c3f0824d0ae61e6a0c4c1190fee06b43f687a109121f8408c87f7035a1fb4352833f0682062427184c50f8a1f940fb87e6831304643fb81ad0fda1a9409d87cb07760f4c3f28a7106f21cb4394839b068e076c25687e682ab0d041a18a788233055408c87a1012a15d43e3415583fe1fcc0c4815507760abc33e415583121fbc24981ff0fe61a6408c87a102aa04ec3e5824315e61fb4151874d0e9e1cac3af8a710caa1f9417d87ab0fc2058c7a88338848706243f7849303fe1fcc09d87cb0486096c15787e514e20de4396872907390abe19f83410f450a8e0c483570fdd096e12181ff0fe604643d0813b003e13f419e833f068205441da809501661f943f082110f8e0de43cd8d1f0436372a121c7ed03121fbc249869902aa134c3a7875f0caa0d0c1a08a6d0fba0c043e741ff83121fbc121847903fe04ec3e5857d02321e8404a87c700f7093403d424383121fbc08c87a102761f2c57987ed08fe02543e3824d1ac507fe19f834107760f1c121418982321e8425287ed031212bc3f3825b03fe1f940fbc37903ed096e08c87a1031212943f6833f06821fcc2b784dd0a56090e26287e4831304643d0818904b61fcc2b7824284b7111c0ff87e4848704643d084a50fda121c1a08e1906f20f4c3f2418982321e8425287ed090e0cfc1a084e31e3a19ec3f983b10ade383c3f28e1b074638620aac341068618ac2464119867e055408c818914de1fca08cc7ef02ea1a6424f813b0f960d041a187e50cfa0abc3a6874f0e563a1c53887ed14da04643ee418982aa1fbc0ba849f02761f2c2be856f079a1d4a0aac33f06820d0c0aa83070fba29b40c487ed093e04ec3e583a106f21d2c3a38731054629c20aac1330c8605543f986ab03fe1f941eb8f830b460a8c1a0813b09de13dc12d82430fda12f41bc84511aaa01f42a9425b867a0cfc1a08dff1bb60e4c7044243867e0d041a185630bb907fe19f83410b0a0f441d84155867e0d040aa81898fca0f4c262415582761f2c2be8697093e0d041a184c701361e543f68a6d0fba1c943c9878d0e660ca42e687f50fc2285422587ea82771f3c1ee87e504861fbc09d83c30fc104ee0aa81890f420d0c1a081ff14da1fb408d87f70c52090c3f78699061a05d409d87e71c62115412d42438bea05540c48343068207fc53687ed0f421fdc18683dd0fca1e543f941ff82aa06243d087f7061a0c7c0ff818902aa1fdc3d083dd0fca17d43f9849f0ade0f045aa41ff82aa06243ee87f70f420f743f7867d086106260aa87a107ba1f940c486a5035a1fb41bc848903b612b43f381f7867a0d043f082a30bc9076e19e833f0682138c6f38e030166171c5de41ad89460c9a0c4c01f0022055404b87ef02aa1e8424a817503121f741ee87e5077e13543a78e870e9a1d0c51b87ed064e129c0ccc7e70d9a1f3a0c4c0a10a02008c277801103fe0c5421c82431dbe066c0d8827482ab02541ee87e50142007c27e834106861f1c0ed81890fee05542c38e67105e17d410981990fde19f453685750e26124c34c87ed05f6181a0aac1890fee076c3e383dd0fca0284277801f00220d041a187f30ae205540d8858b14da1fb471c85d902a21c4a0aac7c703121fdc3f9857107ba1f941a0834302aa06b453687ed06f2355a0d6c7c702aa1fdc3f986970af61f7418283c10b363aa43b687ed0ebe2bcc23c8778831302841a084a10fda076c3e383dd0fca0ccc00f84fd06f2))))) (q (q (q (ReplayFast.packedGroup 6 0x28b44dc851100960db41a487210d7e0192034c41d040a149c0a7828d0542144c089842f06f6183413d804b06da10041a487210d7e17cc034428d829e0a34217c39514fa108426484cd0c4a1162146c205083a0d4c143814f04f63b4428a811306f618a40258a63040a0a3220ec42f15861072217cac3146110761028a0705422c521bdc20513ca0a844da427b840a2c0c1508a02840b059c217814e82cf059c1ca8a7d0846059c30f814e82cf059c1028a4b15ca0a6c13d428d83aa2a5a13dc28d142d081613d816714520a84102428d8222053a13dc167053a0a7c13d4287872a29f41ed841b07e2149a142c1e504bb146c3bd422d88463e920b3c51b029e07943bd414f845a053c342816d02ce1a2c54d85ab15a60a1455c829d053e28944fd851b1e46184c161825d1e910a160a7856f144a08b454d85ab15a60a844fd80c3072a29f4212842884bb08bc17b422d84ba0a14141814f050e0a3425c822d13f50a3620e8a1684bb053c1bd828d04ba2ae457284b9872a29f4211861e84bb0dec12e814f051a2b4c1ca84b914f909761bd856f04b910be1ca81a514f90976069825d072a10bc53e437b84ba053c1ca8a7d040a0dec4fd856f085f06942f2437b829e0dec2178a250adf146c38f442f86f615bc13d441d95a615bc525437b872a29f420e814f05160444569427b829e17da102c9ff029e044455c414f858e053c502816d022a0814116c39514fa10bc26484cb0ee508160a7851b045a067c1bd862b04f60a04149871f058e0104345816d058628140bf868502ce081454f427b858e053c28d862b00820dec345816d045a067c1618a0502fe1a140b3871f15ca09ec55a820581863d2417b8205004a2b0c2cd462b858e05b40a78a05022918a64f28b0306da2c521bdc2c702da053c28d8a0514b508b60a7851b045a065c79181dd14d20a644f6422d829e0e5453e862905320a04149822d0c2629441bd8a56845b146c347817113da27fc0ee8533045a066c393800b037d18a60a7851b0d1e05c4534861303ba14cc50b819b0522002c57288f1037d053e1ca8a7d0992132c2d586290c56292c1498a29029e1c2a315c5ab0c520a5c1478ae5072a29f40a787108b570e5453e84230b5512e633084c90996108c0a884b88c5318a4525829913d118a614a8297142d186e0f084551db5184e28d81dd1d3518363068031005a26d2306ca030052274a2f9c1d513e5149e26584cd0bca149c2f98a0e8c0f13342658aa50a4e2c622fcc45505b116ae30e8edc8b4b16942d485ab1d8a2ab22fbc9e9022228922f9cb31054228f22f2c5e5142e27a414589f68bcb23ec55a82891495177626484cf07b1122e2458944872b19141a78395163e0e4457f439587320e5457645d98946138a2b7c51b0add175e7348a6c891720a424589428b9b06140c082d31dad0ebe33b86a3075d171e0c281811dae1efa2ddc2cb0dcd16b65fc8bef05162f422cdc16d02e2018202ec05d1435022e0458569042107f609181fc8b1702ac2f5457b99220a34634457585f205cc11e8eea8ae302340488430867f12a419f456f83ca3a6a000c001000e036a2b1c4f90a6614c403080248ab315140fb84c5026114d60b38ace8a030ec409840c18222030227ec2e9063d030601d807f0182050c03c8f3d07ae07fc2a0816702ca058c0b08267004a13f40ee81b70366140228cc6330cc908ee2bf823a8a030eec0a1807f02ce05940b18117007628fc21584490a020bec52c85190a5723bc494892b1232194c497451985f6319c1758f5a8a031404282835b0a0f25fc48689550ca62652282c821105a20cc32988368a0325c41ad883089fb01841b08449147d13de03f889089df1cbc597871a89af14cc0c085170c36184c2d8856707a10046008880889a7004448744c780221462262c0110c6d130600885f8825b0044096424580220912257c0111e65129600889a489430044317449d802217ca248c01112411236008853480ef004403b4487802226c2242c011124d12060088a2e88f700447bb412180220482238c0111ef1118e0088f1a88bb00447a94451802239d2225c0111e05111e0088ed8887700447504439802238ca218c0111c5d0f7e008878a87bb004471a4025802200921e8c0110a0d0f364328c5480f7059403d43c789e213e42a940bd890e02f2127c24f0f690f0617d8988877f071c37543b18c661cea039c0a700e50de60408378875f298417e4019806600621d3c5bb08c50e864fe87448253161c417406d825201b21ceca65065906260408188873711f444e4345868a24ea1c0c7d9076d0de61d7867086ab1a54325434182fa0cf661b8c5703a22d22182c8e118bd0bf619e83050682256c3e182fd0f990d0e27884f90aa1093e196824f0fe10d063ed818503060bc4091833d042e003a19fc1251ea10cf64ad87c28673114c25e432d89ce1f22194c9d1063509fe6378c7d04fe2f72193c327101e1eb42428804864f0c9c3d4847b0f490c9e240849110050c660bf84f1030213e42a883178c4a07aa182c17f03061d9c182830784321f8a182c17f03060c0626b8c8e85cf00440468f1a85bb004416e806f1e050b7600880b5013e3c0a157c3550e561cf41d3867315b10ab634e8a408553004429080f101e63c0a151c01100f2248213cc53303c23b1a12dc43b09c9) (q (ReplayFast.packedGroup 6 0xe4c64140bf842e0c1c04580010a46132411383a3082a19c47ac8ba51b9613cc27585670aea07ac1a78dbf0a2a02fc1da8b2f1b8a012c1b68a6314ea0e441fc8c15155637522bac2171eb2159c338841506a2201a1d1c227042e0c1c04580010a4619c47ac80b31b96293c2798dcf153237141d18079110d0a6614c8c908acb3d6404084f30aca0832261c3fd03cd0c1e0008301060e0006112821b0452000462942d18266070a0b9c1090065000610b8229044a290c3388f59010213ac2b38173042e02041068f5909e613241128229098601e40f58b5b0aea002c013803b007e070c5f08c9d054a0a44168870d0d8e1af4031804b0002329c201825b197115d610b8565013e016c0b380968acb0bf401281c3024e09a41214559801600ec4d481c282e71324112822909860d440b944c3839a0764621803916b505ce26484c30de229fc351817289931324112822918fd130e37882fd06ca0cc4261871b0f0a19e4340855907aa08141988091011a02cc057843900c212bc01945598f0a17fc33c82170de227c42a9452781860092261c4c30a6612aa261c8690de20f5c35a85a70a7a29bc1b285c505fa221c2bf809b0b66222c07a83311ca607cc22485bf019e04942618057006611ec2318f0c8a4713240e981cd03b230ec01c8b4e899331d41138d8a879b13241e645138596255227acc9b1165135e3628f84899f19e434485a2899b0a5414c8cb689971414418415f82be0b0c297854c89930a844a744b98f123542254cc79199a071c698424b84962412230cc7d1a66071c6674451839a074c61f430587c20c1221dc2a11825005e00a8017002614fc2ac413d827a0ff42a9852f05d910be177821282e7154c4038173065e08520fbc32f03ee01a2216c42d052a09f4600442d98160a246b64421825610760938024883739fc3cb8d57071a352220cc7fb0f3d0da61ea8e4c859b0484056803283430684166836887bf12a41ef43fd866203d401943fb94ba0bca1f8c0a100650e563ea857b17ad0e0e1c1863b14f60ee202bc05b00ae00ca1c4cdd7142210343b141438316050c0194385870a0e24617840718390e261fd83fd18410e163aa8c3286ff0e241c3856508e50bde09782f705ea38ac2e88a6c86f716840344365859221c2001c0030ae90176001805c86b3000c26b435380061f4a0a2c00302890d460018e4484c3000c130415980060562176c00305d903e600180f88677000c4f14335800626aa146c0030e450a1e00185c2850b000c2db427b800616c2102c00306b1079e00188148327000c50f418b800628fa0bcc003142505ce0018a3a82e3000c230416d800616f20b3c0031ec5053e00184508193000c0644141800618c2099c0031d85037e001862281bb000c21d40db800639c205fc0031c8d02e600180be80d3000c3494033800605ca018c003012202342188095066602840b98f63095e06cc1d5402f912e21ac44d888102822262003c00300ba0d92001c03300060e5c1c68645163d000e05c8007000600bc5054003800e000c06d8217006e28e40898ac703a62a42017c39514fa03742098007164602ec1fc80330062000c06d8217006e28e42d58b2700d21c3c321802e81bb001c06e40db800e02e4505839514fa03742098b230176000c2d58b270b5200cc206851100620cd403484cb099e11543b880db14721b0428d81e70e6a186c40385530676297c1c2852302f20dfc58b40dd806602e45058003022616ac593840d0a2200c4563806902da1a2c76e860506a22c8c3618aa90582169420c8279054e297a017c0330a2a01a41ca8a7d0992132c3d3802e8073014c0f08efa806700cc0018395007229f206cc4f509da1542019c64515da2bfc003838f15e1001e059800380060b1c0b680b90229000e0a78069072a29f426484cb085a001c4dc89d30a2a00cc05c89b501b2000c211841313ca277405d80df0dbe1b74363875d02e2037206fc007072a29f405c89b50006104c4ee80bb084627942d4842d13a603640a789b90066145403481930cae0e5453e814f1372132426586430976054406f89ca80070e5453e842d13a602e44da80d9029e26e403484c9099612dc09981511396000c36f819301bf08944e0400380d21b1c00140d9872a29f4206840313ca106c4ee40078316059c0a7800681730e5438b8a7c800f0e5453e842d000e28b41c98a46800f1894088839514fa10b403484c9099a001c5018459150e0fe4211841303aa3a6406c8af4800f18940888ac300d20e5453e84c9099a001c1b68459140e104c5858a8b03aa037a003c51501721894561806909921334003804b0222116450383f9179902e628a80690d960754312864500d20e5453e84c9099a044422c89f307f2104c05c8bcc831719141ca8a7d085a053c03489d915da28d45618b09151a012c1b6818b044e2c7a0b8c6c90ba5059e0b6816701a604520b3c14f144a271c1ca8a7d099213344fd842508b20e5453e89fb07e22b2c01580690c0a18745618e3d15a62b0455e85a906da251a0a7c14f050a0e5453e84251d95053e0b8814f0082146c0cd8edd0a96177405a414f850a3b2a05cc0b90176181c1c98b2c80d3053c0b38069046627ba034c14f0222053c31282050a4e01a44f48a4b080a10741a98287029e0e5453e84c90d161fa421081130c1a) (ReplayFast.packedGroup 6 0x130c16981110012098408b8147001e0c9418d84a501b60b940978e8d0ad60f44260827b1cb211e42828971109220c2282c50710921412261c1eb033e15640228ca10985089e2db82170a9604e408c807903fe151c2a080010b4629dc0a480b51e7a125c3fd86a3050e16fc1698111075e0c9418e815101220d3c238822709f63d647794227842e000418e813907a2177c2e182270cea0dd449442278cea089a2e1c2e11cd20dfc2b545bf8e023c322dbc5470b6d05061e8860302820c8e06d83228b7b0f44301814101b60c7227bc03b09ed16de38f80008b630624040834b06a116ae1998e650b2206241a8447f83f23d621c8c227077a0f2c4c040db865e01a406d847e844f07ec1138b388417130430081c30416399a014c431005104860568035024202341c8424d865a09343f845a981920fda2d2c99f049a243210cc63f1d1505360a68d0d043231fa0a6c2270299166e14380968b1f24cc2e489a086cf1a8c192405d80ba0d9a099c18905ca04ca098c569050e04c2099c13303cd14ee29d898c8af720f412688208aeb0c6c0d3827513a10f9e1f382271c59100e32d84028ad302bc0194301860224d229dc24d120d148e02e83628a2712fc25d841314d908de11b832d028e0244114435d98fe0d7460744d3842e0c94000449d8b0e08dc19683330d4e127403444c9934626147b8899c881310241c244af870a1034710447f8c720f4222fc45f0bfa0f4221fc51313410f96494897112de11fc45140fb81f60f9422c443b850a10ca21ac0c91d79100e32f806887bb17fc2fd83d0872310c40194389887e17c21aec2891add0d260648432862f0b9418d41af835e0c5c5cf836b17390c5e1b783711b6d0c0612688ee84b3252c16589748003000410b823f8a360672114c33308620fc2112c5a1015e01a404b860307ba059a0a4c16f016902ee082803280e33424683838d1a15019e29d87ae80bf12ec25f84c50b9d016e0cf8045006610e40f34029824e00ca000c071042e000405080290492001409c8ee501660c5a014c0710166000402d805f141a00a40338229169e32141a7836d1905019e0598b5b194e0d3c1b68c9c805301c4112805f07aa38ac02d84c9042e000419980710142089402f83a301760f547158a0d0b2a08fc059808100b608dc17e822916b6329c014804b0a660d3c2d0806702920244183877f02e2082c31a84d30cca145c76d41498666025c11e8057029239ba11ec1c1095e10e40194067838a019c35d86f904b1017e03880b300020284112805b066608f41808b4f0a660d3c641836d00be3212180c23d00e202cc00080a1044a016c199822916b614cc1a78c9d06da329c02fc77508862cbc02f89f5029e3b3211ec07101660004050822500b60ccc1a78e8f038a06cc0a780bb047a2d3c6478c830052143403586bf07260e643908c87191a0d242b48a550806322a11ec05b04520004050822506663a3c0d981df029e31fc05d8291125101c6000823d06020894040821701423b941d58249000a163c0388550847b0894000823f060200d40408217047a273429981e1043a0d664038212847b0c040008225010200d411f8245047a09e455982d501f10c5e18b826a860f0e4441843019d0a000212dc1490065089602d8523060102ee02d8be104522f5a03bc4cd17b9016e0008217044a08641138d110102028402d8ee504922934002813904d60c5c038c68305fa00d40388077091a0bd202dc227044a0864688800100b60c1c05083330a2a0d645d28f6d06da0dc46e28dcf141a017c12d8775029e374c6c58c150176100c14a8f8c86b302cc0f08dcf00aa0dac6e2405b8002089c11282191a220c1c11f80a1066614541c48ba51eda10ec1ac8dc50096298c1fc835d0076053c02d814286bb145460a835d14ea10d21acc533047e02841998a0d00be053c1ae8359156110ee7428389847e02840408333006a014c122814f019230546e9838903a6044c6c5443586b2145c4ea8d8a874700ec0a784f700ad0e26201876302260a546c5435d87123052150cd8d0542301a10ec0a11d8e091409383fc843709bc1e8420d887637420d7cdc117420db46dd404d893a0372000c21d009a000410b83a3043608a46298a43011619c47ac8081041a32bc2b380df076a15ec27984eb0aa607a45ad81af06da0dc46538575196906be27984eb0aa607a45ad802d13aa310c02481c509f6290c03386b70d62166c2d080db0246329c0d7835d054a10d430141239ab2048c003459b871a32d22bdc34f193915d61b085a10882036a10ec04d0002085c10e821b0452314c5218574843b01340008217144e323c10e8c490aeb19c47ac84f309d6159c06f854c8747013410b8c8f043a31247ac84eb0116321c76783a28247048c7b24523843608a46294391861e25da125c24b110d01360008217044a08641138d1115c2022c3388f590102372c27984eb09f6159c10680df13aa154c2a68cd5038a07a41da8ba5009201341a785a11b7e036c1c8836d1b8a11041b043918a2a1b2c53183f907223e946ea8aab142101361128227174a373c0268371060f0d3c6df404d844a089c6e78ba5009200ac10c8d11042e3d64279808b1b962b8403386b70d6201343fd8dc4856b0ad40df80bf82ce3d92000c21700020c1c04580bf0993321c647834f0747))) (q (ReplayFast.packedGroup 6 0x3d642b384fb0ce204642138081082a150403c834f024606d40f082d30b420bf410b8225001a024418386690cca09d4121812f11e9077603c854703d6003c00082170ece02041a582090b461a8c10581dd036e06c42b2808b012200fc1da8307165e1e7a0eecf3d033e011474281dc841734ec69e8ecf072e34da104c21700f207ac00780010ece067c02280af074626a403c834f03d60f545978001001e1d9c7158217033e01140da81e10b4202041a585410a8e0bf434d84a50cd201a433285af0bc6180c2598f6504161dfa0f0c0010f3608ac5a48c5d06da316a0dacd3d1a720e4c69b4189861e24e20b6c00114d6087c50e41418002317c10f8d0081db0c241858840801f152c09d8079028202d40a48497050e29dc79e800f0a82151c0ff80ed042e04cc33d85bf05a60c941d7831d02a2024400285c307f50506007854100f203b47338217015e130c4ed8325028e0982007c6a302661a8c2a0854700f207fc0768e6705f6085c1dd83d7015e167c1a784c305a6050408b8165028e003c0d3831b041209c40b882191d1a15ac1e884c104f633dc23c850504a5050610b8141029600241304141863615d4197816d13a104ee01e82170a8e38e2099c34f00020da42d185811d02106a094c0010f1d046e000813a81db04cc77281df02663b940f08189036606d405081290b0e17d4199818305f6085c2a38ee3006202d40ff814f07763b3c50685a11c56148400e8ecd00d203b407b823d0826050423c861508ee05b408d4133842e022c0c18001082a19c47ac842709e613ac27d82e502660b4c15d834f08350aee05785a11c7e16f2099c0790ade04ca107c6f5107504ce21382e105ca10542a0854703d604cc33c85a1092e0b040ee4133841e060c338842705ca168c06d8569057604ca03bc077099a0a5c61542b987ba0b0212fc4c10fd1092e485837112160dbc6f18c19080a3772124cecd1352077207dc0fb01a108f6224860304f610ea104c5470a821a04252832281bf07740f54059886215a2002c3d11de611c2001c1d5039e3102000c005042e016400080df0de21894199813904be0ae475989c30a66390c0c482e505c2000a06fc00500b2000410b8209066602847338587051a020406f82e506b1082602c8217073a00140cb800104121a9c22b86190b4e0da435a824b078608f40fb842704920c6a11ec2170b3e19c41f04209800a0b1c10b8059032e000409c85c502321ad411e86a30b460da41a780af0496201c1d285a71eb209247b281110216356477d80090ad20c6c16c820902e204f408085e90a2e17540ae423d80b2085c09c81190d6a0e74002800109a602340a38091086208f4124c059042e0e740468091086200040a3814b032e0d3c2d380090ad227d41c4423d882a3d6421382e10ad213cc16c85a309562a8206fc3331d66062406f41c19db63dca0a6c53f0a8a003c1904005829a02841998059042e0e7400081c1011a051c048823d04923b94002423d8a66015c11e41c1829a02841998059042e00040e08555000a09242d88eb2800b001413541c18666399c7728587031202042998f6503820d9c2d0806903260aec4038b0d0ad10d9e1b38e5c829b016410b839d032e00041a782cd02990d760568172864307dc06e8320859b02340a580910012064624884310599053602c85a7069e1bc410b839d00020d742cf85a1029a151429f84550c2e103c0fb832101ba0d1c0d1414d80b2085c1ae80b3032e169c37883d507ae1ad412583bb00020bec2e288070d3a3d640a683e703b2205c4ae84db0ea21d3c3a08e87032204540698495027d064607680f70322222a1aec0590b4e1bc410b819706ba1a9c22b85a306d21ad4338838984960f0c1f0435d80b2169c3788217032e04e440381191eb21ad41e483e0860311ec23880b4855f144428a87b1197d093628b86590669040e28b827b0bbd035628d8f2280b3000410b824d00b2040c01d814b06360cbc2cd4059849a077c10b82d70272273c0f282c700b201e408580d504a30d3c00440d5800203540a38179069e15a44fa8d59072225ca06ac3011592000417d8217064a0c6c2bd81f91eb20e2406a853b08a611242d28175115e0abc1dd856904a204bc4c942af816a028c10b81f91eb20e2418280d501ae1f1429d424d80f20004126856f03d6067c022814b0076085c142c1050b35093602c824d00f207140008f0d090a148405a80ed02d603dc1a782850ade07ac0da82af08ae16ac1ec42af8002085c192831b0c6a3c3405a85eb077626a409c854d1d661424276851705c2180c201806909c211641fc843307b60abc1ae805180a2061c1b98b3b073701440c3836d06e50d7649b892f126617b421b84951c3e193a157c83d10460b2c2b9835c850b14840b5807913523b3400081dd044f28cc38f81ea83bb14cc0f34059842e152c09c807903fe151c2a0800105f6046411383330142399c27380311dca04a402c80b5031207740ef81b307760d3c2d0814f1c563b3400e85211c7e03b40a0827b050a05b4219847708f2046e08d825392e220c41cd896e82370bec0ae811b126625fc129899482bb208c4198253106d046e0ba884909aa057408d874d12fa0abc4c942cb907e208c165882c844f085c2a58139023201e40ff85470a82000417d85b7044e0eec1a785a1015e) (q (ReplayFast.packedGroup 6 0xf5c06e885705a6231445e88ad11a622cc46388cf0bde06640df403f807e3b9400789ad01fa0b4c09c844d117a22b446288c70442232a09cc0fd00f2150401f814902fa1a8c007820511b60d3c20c81390b45081607e82d302fa00fc4d68ee5058e003c45e88ad118a234c45988c70bde06641e181bf91961364612417d807e26b47728013001e115c06ec2d505ae218442a885310b2216c0cc844f10bd00fe16380dd007e03f4169800f07ae0eec4678129917a234c45988d50bde0d5c76a860a807f0374163800f01fa07a4169854103fe052479e8007025200fc46282130f3d04a646988cf0abe231445e88d5118e29041e1837d0f0d03f6009800f10ad0376009800f05ae215a02bc0d3079900de33788d48027071401b8129032e098c06e8533002626a427b895300ae0fc40df40dd806e04a40e2819704c603740ff800f02c209c415285c701ea0b0c4d4871b0cf21a043448205023203f422c828708b905860918c57169a073c61c412981ba00dc0e28161033e14cc721804500260adc76d83a5100e145c05285a10b3e01a40948e6701420a34040842e8253067c02285331df6027c02b82b51eca0c8457140a5833e011479e8128802703740e289d7037a002c009809f1cce025c0528eda82c300dc0ff81c5001e058419880f5032e05f42d0859f015e0d3c2b4813d05da13dc29a85170d020acc10288c5073622ca0bec03703fe02d404f8d59038a037440383a5032e003c1a78a7302fa114c7d28193042704e408c41938f3e237446b88b5063a23620bec56d1d06231459c81c703aa2d9a002c005030a0be205dc4f7017505860e282d901bb071406e853f02c2161c2da416182fa0584733417d8a7e03740cf8045006e07144a98625022a3bec27b805681bb00dc0e280dd032e0e8206ec037038a003c3128123032e0374077833c81bb071401b8625032e003c3e1853f0a8a115c0ff812312ca115430b83511ca21314350876101ba12d2091c17d077e07540e98b6081630fcc22e403780ea01bc0e28037016200e440389d71cce028409183fc8163071401b821d1e4a01d403786a70a7e00e44eb89531cce0fc40c98567024500de01b8323001e044c0588331008a09c454081c7144502c603783230652356401b800f0162231413884a9042602cc10840b18212071419183c7074a01d403782c3057a133c058803304a6032c13b42138dfe084c1b5833b98ee071c6654329838a01545374323801e115c19185850b3e00dc312856d04210c8e0598adc811302241c3421188c2114410843218016015c24c8ca10cd50c762e58d52861f27e42b4430b811a0244012400380062da40e38b58860f34ec6878dc719a632246e885931825084e37f86511a5e0dac69840a589d213ac0528c6d02ce084a181c27b1f490b96250861d19c50b36093847a85930ca41924263808a098c0e881c9136d0aee1b78c9284e325444694253865e094a132cbad04ca2e2a131c045138a072c511403587d614f47b98360805300d4014802484a710840b9424581da208a121c303104508ae0968a20844b25dc4c2895913320664489422390fa21b445288a104430ef4329421f914e122440c421d8b0e14da10cc48d004a0324240421198be330c0e48d3284170cbc01940bf859202fa033c06716b5082601d818a83bb00ac131406780ce2dda01fc03f17fe3e0a099c133168e088c5a74133844208ac5b74067843e2e92007c00f0d4e019c09941ab923e33820a6c345176104a61f884aa8107020c23383868243336c1c98cea801f0d3c0078217032e000409081dd18c50486090814d1cce003c29980670955048609081dd029a06ac0078217032e0e940008129198e14543e080490396227c53183f90b963e946b34121829a085c00781970412053409041dd842e003c0cb814d03ba0e5c09441dd829a003c10b819700ce0c120d5c00f00ce085c0cb814d03ba06aa0fbcd15192e08846f841ab80020c14104836f06e212e40d58129800204a20eec14d0dfe048610b800f032e07740008067006a0f1c09080970106106a0a6c00f100e085c03380811eb2270c2c38ee50a663a1401a821c80cf003c10b81970166019c35383d50002167c1a7853f04161d9c0ee81f703c2187430b8625029a0234048814b02a20d3422a87f90921082e10b80670b3e05820fbcd590b2e001a0b0c6170d4e060c20a81f706a2159c4e1413b90ee21bc4318879033221d208dc0f5066218040f9833b00d203340b08449088a11b41fa40bf86ca26bc49b4067801e085c0cb80b307ae0f540078067017d01660468091028e016205fc0010ed21d9c1a780af0776085c05f83fd1942051c005831b1ab204bc0f08252817f00043b388071d020f1c10b82d902360b3409d8f651ab1019e00788070b3e16840578217082a3d644e18ee5074602fc0dc83fd1352019c177807a817f14cc4eb8c6d017d04a60948d488413000447641e1800212e43cd812906da238a0eec00114d62a4c1108a1c836b14bc301413b800212e44bc879b02520e4c1b68b7e8247021c1098211024e161c122408b8882036a007c13b0a9607740ef8ee50a8e003c00082170ece19c404581230b461a8c0da869b1d9e048c10b800f00021d9c03c8541082a10620dacd3b1a7a0e3c69c4123842e07740ef8ee5001e00043b3808b076a) (ReplayFast.packedGroup 6 0x14fc0098095040a167c30b87b50d4e036c18f4205802608c43538369037a0d3c04780070b462034038c07110d107a6009808f0d4e02cc2d180ad0a8a024c30e81e905fa080e037821883d31874009808f0d4e0da405985a3101a02b40de834f0a8a024c003823100de0864196807180e2106c11c8ccf19a20e5c66541cb8026080c73341c9808a07240e68a1c83430cec6974199911e21446da8da70726365a09bc851043d03f6428820e81f70bf42384083912621ec43f889502b621c2010c7b90f661eec0cc87bc800f001c351836900420f5c7c185d9023232b42b0862501f60b62010c013000e1a8c04a8021065e0c540aa86350cd2042c21184b7025e15a409b4021800e03f40f486a3010618940f28541069e04dc2cf8111021600241a989710042040c0d08933073609ec1164021802602542528633004204c20d0c6a300d2396411e8302826f004c1a780fd0c4a001c04786a306d204dc1f640dd907624cc17f8960800f001c1eb8013011e03741a78625022607fc08c8137901a03ee515841a81bb001c06e81190b06189479a40dd800e044c0ff8625100e3a042fa83d702fa02d404c844d069e06f408c857901f6037443d8843110d037609b81a1077a03744a641a192c62ce45dc81cb024103762f783bd0eb625ec06e8984826f260c4cb86d312ad03ee44289771296240c4b689750bde037634a81a0800f044c009834f0c4a03f40f285470a82077c00382fd046a044408581ff0012037410383d10c72040c1f9844b024e09bc07d41038ff6167c08140dd802603f40f28007046a044c04180950a82077c77281ff1c5618944b8834f0222002408582fd011e142c533837701ba13ec2b38ae704e6040c1f981af0736112c1dd82df0409040e0ff8a4908820dec3fd400781fa077c772854103ca07140898013069e189404a8083058e003c2ca82fb04620444085809b03fe0c7c4b88007134224344aa883b126619d42af8a410bde040c59c8241026e08e43cf41038b42167c2b4810305c60e6a003c1ff149211043fd8007042b16842cf82e900f5081649f892509161dbc4a141a58446226a02fc05f051a01ea06ec91711fa2454479815b1201022e1d0809a802f005c2b440838026134407e808b0d460da404a808f05ae15042a381df03ca3b9404182fd046a12946718669084612dc7d284fb05ee0852041c013011603f408881e905ae042c0f2825103be3b941a78541011e0254351836905f60c5411882050776167c2b48353010619640d2827b00d208f47d240838106123c3e6839b0fbd020e08b85470d46129433184790106084c2b580dc840b1a8c1b483ed101a063e03e841a82af26cc1d884650fd1026e02281a30626278428a818f0ab61b6c4df89bd0df20952045c0fd03ca03f410e8205015e0eec0f481ff0216044416b8013012a0bf4163823503da0944130809b1cd6049c138812f05d6112c0ab80bd033e0fcc2a085470b42167c0458a4882af0f042f08449044a132a04dc0fd043a08140578013022209441308235077607a40ff810b05ae024c04a82fd09a20b1c0ef834f0b42167c0ab8ee50362040c4fc8a670136159c224807b087a04a411d420583d207fc085811105ae004c049808f012a0bf40e284d1001e3cf40a48a770a8e0c041a7854103ca0fc405b82351c560aac1028221040e086c17a422189a2299c57386750559026e04d8220855b37bc6598c271c3a279c20684d68557150402f428d88d212ea0edc1db1239086634882188477263c4968835073e264205ec851126e193c3a686f30e8608ec05e892a8477207c11d882484ef1c144b340bd927202f44984225844a0c34295421d843a03f400981e90462399c04a82fb09a20b1c08581ff13b60c7c1388f3d099e29dc0be82f91cd2111433a822084e30eec2b48117025e21444248841107e228c4114253825a009425d8348844308942958493114625d44888957132e06644c1421d85ae03f2109c4d110921414418420588f221441f1884c82af21440ab884c836312fc25d8157889204b452483f2810f021c10a400380062e0c66281cb18c104a671084af1dc20e1207ec62505b1026e3b283c10a520892009c00f002604a40ab83d7119d004e07e807903fe004c00781290362055c102854b118a234c46388ad013615fc2d988cb0c0213bc2cf8170840b04a40ab83bb002603f403c89a901a606c40ff800f040a231446988d5118e22cc456849306ae172404d857f0ea216cc39c88cb08921b444644157802603f403c89a901ea0cc413380b5013a027c01d8212825304a4007820509e904a6009800f040a03f403c826704420f5c2cf85a10252129410e8157119d087603c8331135201a43008459084a19320abc00f01fa01e4009820504420eec0ff82670a8e231446988bd118e17bc1568b010baa1e040ab881d0e0e0aac2428f231f3104a611083d7001e233c10e800f01fa01e41028221077607fc09481b111a6235446388ad06ae026c2bf87510b661e0c4658355184904a611083bb040a003c0944221802603f403c8267016a027404f8f0d08ba0b9c0d4421d801e2312109c4630b3508162a580fc836306c477241bf965e14c438d836082fb35643288efe82730dbc6c740138026077c07e40dd88be01a201fc0371165004e77282c70026003c01f83bb07aa)))) (q (q (ReplayFast.packedGroup 6 0xd4008c45900c2094a003c0a50b42167c009823300060cc407a856907aa024c04a800d000a2cbc08d8459000e0adc10a831e800f201c74080f50132145c1a782fb066215a408b80b3077604540698e37084a0c7c7bd802f000e09c40088646805f39bc017888f03a6075c0088b86805f022c0178816814b000c07a800d000a133c78082c50a66044c052407b8b3e168403d4087900e0264043851b046902e616082bf087102c615c8181057902660e08552801b000c1988013030a003404c8093011e02bc059843905aa045422a81428133004c0c28003001a1a9c2d18545088e09b416e408b90a2105a017c823059e20fa006c00d000a000c009859f0b4200bc28d8edb015e04f2017c0f5066200bc2b482e305d608d2017c0f506620c3a00dc3ff081237da006c0050026061416e800d0d66004c002818505ba006c00182690196003411480f507fa02b41a7833113ea201c740841b019e29dc23b8a67099e00546ac87e903e6025477d809904da08d418f83ed0af2111c2ed847900e200bc045886d1142229c441809b877a1dba045c893110e16cc4454071811601c40d581cf0299022e5dc8963039e0482041cb9503aa31f2038caeb071e07540e38b6480db121c05a405b925a26441868834809b19d4486897f12c21dbc4cd40118b1e268a003c97507ca25da002c07903fe000c16980f5022a004c04a800508aa2a8a002c08f05a601e407a81150b9a00140db844b08ba11640618e52800b0b4c03c80f5022a173438d80208007001400180070026150404a808f012601e40ff8267055210c40608229002202bc2b4805b0d1a38dc0108449088a388c00a8d588043116452480b08023004c003800300f2099c1548541000a0b740a487fb018a038c26787e8801f365c6cf836d172d00162a58003801e02fc002853f0a8a0134002800f0a8a004c3518369000e06f430b809501260d3c0cd8203002213fc17e8e810f6a08140e4859f08aa01a42018633064e000a008c203002600142a280930336023c04a86170c3a1a8c1b480070942198c22a8491002212dc711880d00da111a007c005000e004c0078595012a023c049802100e206f41a783c7100e020c218849101b6167c057809b0aa614bc2b181710172299c0cd808a813702bc009834f0126023c04a86a3001e165428d851702c205545338a59013605142b480b90a01036e00986a306d2133c16e817d1c6e038c3f4408380420f1c009800500e20d3c0de8093011e02543518369000e02cc056865107da133c53b86910b062814568843102aa338c4d9803305f611e408b8157096e112402f81a5005e0f2410940718026025435183331cce3ce47358ee50462275c2998c6d1db6005428b851902610086002853f0a8a0084026c33309ce161c0e5804c8043004c00280930a7e15140cd808f012a1a8c1b48007037a187430b8155040605842278361034a0084218849100220fcc3ac8e370901004600983ed069e151429f86a3001e165410382e50462022a002c005017e004477289d7002a14cc13c80131cce08c41178e6b0b0e0ccc0028095000e036c1dd85a10aa6056428b8d69126e04dc0388082826f142c3b288a90bde246206dc0111dca14cc6368279014901c663a8d2d03aa2e3a008c005017e004c04780110b0a20342cf85830d06001404a8007078e154c28d80db05ba2a1416f81371b5a182444740118022001405f4011800a004c04a8007002201c40d083d5069e201c74086f71316144c7748198834301c400882fd0026024c0478095000e29dc2d1867f069e06844c5843105ba049c17a8033018602b478641a19b1636241cb8d8480e3004c04986b301b500460de80050026024c0478095000e003c2ca82310466036c00883d5069e02cc0578885078e201c74084310922026c2b480b90362112c2b18e6f00c2154c5248509089222241a38b910ab6332a008c0130466036c11881bd000a001c2d1867f069e00444038e8100e100460028013011e028c1da83c7100e39dc00880b481b706f4003816101661bfc02fc21103420e5c6688c7f038e34d200bc0cb0065001600980950d4e14fc2a280050666161c77281cb0b46275c63680170939001600985450a7e1a9c04a800706d2080c002859f00be185c10782fd01b6262c2278455040e069425f884d15bd083e30b805f000a167c10186a706d2004c1a785450a7e001c0078595046208cc227809b034a081c010c0210659081e03480af0026024c0478095041d017e00280af0b3e080c02f86a706d206f4009834f0a8a14fc049808f012a001c0e8861706a2081c17e820f81b613142188491017204c2103c6a1024608cc4b28455097e1d820e8c04503a207344df400584061a9c0098545000e168c30e800505fa02d478682dd01861daa002c2031e7a004c35385a314ee02542a285810a7e024c11880b5000a0c7a102c12304222bac4b242038d4e004c2a28093011e02cc05685a3040a0bf410142058d4e0da40de8013046608143da85450d4e02cc2d18013011e024c05682038c3a080a102c0b3000e19d410841e9808a2a040e789c480bf004c0498545033607a43538369037a004c1a785450a7e02540038161040a0bf411a8e2b040e167c30b80db00be262c37d420780261a9c17e808f0b463cf4223837706f209bc16e42058a8a) (q (ReplayFast.packedGroup 6 0x1b6400c400b8222002c05180a1069e000c22a816f02c60c940d381f91eb20b2473482750b721e6420181bf0865002e1a7800b021a041c03a81e300ff00242cd400b8016020403f834f0592095c130400b8dca002a06dc18100562c42005c449001617e204bcf4308fd002e18d832f04c2147c18b812f016a002c01e809680170c6c197832508a6025c16b800300160f647328f97000607e40df838b01d601f402bc05701b50746216827e839f22dc45d88b10ca622aa0c1c183030a0b2417e419b905612544a2415b8336056a0e5c003037b11542aa40db925224cc4778823126a15f424a80da83430684499413b827621ca090c081154d02664fa80a3013204841dc4029815a0a1c014416d9b9a309c14d8cb2825704ac166415b905212244a1411b997a30c41448d808203134424a81bc807f05b45414037806e00fa03dcbf100f6316205cc8bf11ce23a445c815b11850016002829705020cdc637404f81721a0402740838202046c04141c985e207bc20e41c78926127c41441bd907611f441c4039807206f2091c123167100367ad800c8267187409940899c5602220e0c1850a4d00a61978028837f197412641bd93d609220a1c03b0285062600685e71ad100fe01f8189048906ee0a9811f024a0fda0c4c189007d06e60b08a9500e105060a08d3a819709d413980cb1d7506c648e8243116506ae00088b2834b0b4c4d440cf813600341698274801b00340d280cf05322f5a067c29305222f8a006c0cf001a320414f8bd4834b0a541478297182d05c6100817083431254411419b88fa125441341999c2a32cc6908e1d0e92309a052c0a5192d063e0d189bf06da2a220c5c9f50a4502ae35284e2814f17ac05380ab06c506065d9828b171505f62118111017d05d62eb82728187030c14d8283180105c60d9802482c33994188866c80ef01dc2f1415d82ea208a0a2c84b028a24220acc92d12be0bfc41a4157865e05560aa82770ec905560ed8764829f306c56a8bdc8243277c090414d9956100465841458906126c427413d819a11aa060c2730f320d4a00fcd151af2379400f8dec810f021c13a40bf817e030465b829f17b904de21f8932826710ac7d241319a8e2e0c1b68d4e82530964494412382460aec5a8412386d60dc45a94121875a00ca07fca9d10ad019e0998066815303fc054835e818b031449440899d761474044411d823a0a5c1408b4a823b2e3413e8b5c8237074c0ec8b56800f001c6cc89691b25046600b827481bb03746b6410382960bf42b8405d8a620172080cc5f1702075c69940ef868205840918b4481db352c5f9841f1a510196016806481bb36c41458c7c81b70f3c32440cf854231d2063c4bb0b5210ca062c977061a20c2061cd730512304a060c29d0dd902fe1068c88817b23fc47c40a59be60a2c6bc409b87820e5204cc3b3076e16244ef404f825a11da007c003009e003c4e7408b828e00ca00bc0c7002d006e09483850816006a026c04d15b5021e06580c7041609ca03dc29b0512349a03bc79904f501ce2928a530b1a293a02bc0570b5901c67328eb90cd9018627984eb0aa1017e55d888880a70f641dc8311152a26ea026cf2500a606ec0508246806f03b401b4035811a08da017c0010ecd00860e881e8802b16241c1401381e601ca008c319134d003e00080ee801b0a6c14e8c10800f001c1cb8812800f36a41c68dae800b01dc7c3400380060f5c00283ed1f061aac1b484a30ac232b42fa80070a96063a003c00307ae004c00286ab06d2001c04983ed0a5a1a447c184a30ac232b423c85f515a21acc0aa84ab001a1064038888d10d221fc04d8886801b106c0388884800f01e4009800307ae00141f68691140a024c7c184b1095a02b40c585f5007214b42678cad09462b44089878508ae11341d280bf07de017c2ae8888800b000c22b80030bea0f5c08c8581000a02d41a78a73031e000c1eb80051e7a29dc00381190bea0de417c8013012a14b42a9851b063e08d2003c0031f06004c08c8005012a0f5c05a858114e629dc79e809f030a112c06784770671001603c80030026046405680950d223e0c1e3810908a6121c25e4003800600345f38013001e1a8c0038003066203d40528569022e02cc1ea83bb012602540068005069e026428b851b0cca19ac0aa85190d0211e425b842500420b142248b2f058e00441e080dd126e1a7432787510f06183c33985ed128224f408e8922802301844b8839b1265003e00382fd00060cc407a80a50ad202cc05783d50026023c0498095001a00142cf834f013213a428b851b046a003c088801500f6040c30082b70021005604c851b046a0e9440382fd05de19040438f550259003e07a80990a2e146c0f688071d020d3c1988569022e02cc05783bb022a06fc7808ed71ad2034c0a78e3702861094340819f037211bc01780bd12e2122c00740078006001400680a501ea026428b8013000e0c5435182311cce08cc17d83310ad2045c1ea83bb012602540108111002a0404162803508b233dc1d88479009a0186424815d10610056001833101ea15a40098095000a3bec15b801500f618cc0984021816602bc07a8331022a3c040a1842519ed001e0018005001a029407a80990a2e0f1c1a780130462399c1988569016602bc1ea808f0126025400381010042) (ReplayFast.packedGroup 6 0x189401d40138026065c009805300163944057801d089e000c30e80d9004a06a400589eb022a26a421a80f313ae03bc007873f10b9009600581a9003a004c001806100a6002c7288457089e27ac08a89a91d9a03cc1ec805d13ae03bc7a188851eb20782009c01d0a92067400e85430c42185c0298457089e07ac0cf804500ae1394001801307b216440128e6d00e1014e312801c80773c3401d859a803b000c2aa800b00a6007405a81a91e19007611f801c80af00ec142401d8006014c0f585330a9a145c284819f008a23dc057800b1ca207141048115034a007407880f70886021c26e8ebd006b006c01a405382220b4c0f28053016a3cf4742800b000623dc0fc8fa5010a015c0d382750592033c4594057834e09d4164802e80a7002c728811103ca002416981c5000602bc47b8fa5010e014c22683d309ba292421a801b004e00d2029c0af05a6000c47b808700163e94728811103ca077c1ec8f4300a623144648347030e22ca029c00100ad00d6028892c806719ac00d80b8805b07dc64b8bab0ab6336a013c2af1d31004e0cf804513523b340f3400b8006004c0054025814e0582005c00b012a00940cb800b0122039c046802502fe079424840258016023404880e700ca1154001855502160d3c00580e70012115422980950892000c169802505fa0cfc01881f90eea3d6473b802f004e02d479e80a302a6035c2598423060e02fc0e78846804f000c47b808d012202bc2b4825b023e06ec2b18ab10865009600582d302160d3c073800908aa114c04a80910892000c0a88147006a022c2b489f501ae07e44d38f5914e60c141ef88b3118a000c06b8507012e07f426488cd11a21664463400b8006004c00181bd001603d4198828700060b4c29085cd08ba06dc519815e8017000c005801380f206f2005c00308aa1554013808f00160bf404980130922117402380e305ba11c4215842508aa114c2248431069e0fe40018025025200b433580c4805b2e3c6c28d8d0a2200b2012c2fd00a608bc0f5866b11ee13940b885e7031200cc012813080a708d40ca807a802717e40298003069e009c08884530892023c00582fd012610c410b83f9038a004c05a81491e7a028c0c580d712520204062807d1eea3afc31a8089045e39a423b814f02fa05b409a8101108901f603e8928810336ec5d08dcf1b82143459d407d8aae20c2029c5f900060d3c013811108a61124047800b05fa024c21883f9038a004c16e80b502923cf405b80a303161ba40d781fb03ca048c2878053167e306c1b68c2280a70a6c7c6403380fa014a009c453004e0d3c08884550892002c0f2800307b202bc04782fd012610c411a8009006602042c58757002604b2040c2fd086202bc0048033058e000c0fc88f70102299c28b812700f7158c2a64027804e035401384550016000c01b842b020a044422a82fd03d607e447b819f03120114143845d03663d6401788b2804f08fc22a8027006f000c2aa4027869e002422a84530892002c0138ecd00ba3c3400181eb016a00e447b83d9023206e2013c34f0012115422984490016000c085802703f223dc01b80b51d0a028c7ac80d7118a00040a04037815e231408c8001125201ec1848830804f0b1c00480030eea23dc0138eef006e020479e818b035d020600183bb015e046404d8080804f000c47b81f90012009c05a8e851e7a028c7ac818b01963aec0d781230362035c0614027800623dc1dd80af0232009c1d58427010200bc467809791a222f446985bb1181020649b893308b605742bb40278c6a000c179809707b1002e013810f001500960e3819a801711540018555004e10ac082845508a60204119800b0892038c1a783f90006071413382270a66153416e844b033e139428484ed07b2011c02285e713ea045c10b8099025224a40128c7714c62d3204cc3bb05f6026409b835b0595026610b8b2b0c8e03ac14580db1ad60db45c44081800606f401380e301d2002c133847106360cbc05d4027804e002c047809300ca01e40e5407394a601cc27984f9045501960018011092100f609c8b90804f0c6c1978027015a05cc01380790636000c09584f909e211542a74027864a0c6c31a800b022a00f40138496807b05fc01e8e39092213b4090402788aa0c6c1978325000606fc005800308a611542aa822700720c6c1ec802705c23992013c00b1d9a060c08a82c9010210c4013832508a6000c1ec845508920c6c19782db069e0fe40e2822700ba14cc01c854d02c2142425380511166000407689290f360e64098400b8222002a012cad501320092016c065005a1c72012cad51d32009204cca0900960602012cad501b5002e08985f905ae11241a7800b046600241188093042e000c22980251d0a02d405180d70eea269c0fc847114e6026418f85131dd23bcc07e8eef1ab633c469082390331026606b8315037e02641ba8e690182197c219409981ae14aa012c10b08a60b5c224834f001608cc0048003015e15a401284fd063e1ab4097833509da145c0634025800607e41a78233001215a428f811704620f6473281c50892024c0478217062a06fc02b80eb00fa009432d84030cbe026429c860309da0cd2012c003134e10cc066813d004a011c03140eb87760bec499882303422122031c373030e00b403186b91cde))) (q (q (ReplayFast.packedGroup 6 0x24400382fd0321001e002814706ba00140a881470002002c728808d0122000c7868115092238fc079817f030a140c1a189a71f2e10d40e2861d0036009c00940018006002c0028e51012a044c312811102161dd4008855503f2001c0d2803103ca009c7ac8001005e005c05a809f014629cc6ac8193035602fc04d801d1cd2242c05e8be504961b8200bc00500060254005800711ee3944057856902ce096c08f812507ea00ca000c005000618940fc800b022600440858e5101160164539841b000a0544088800b1ca2000c3128007002e113447b8113002201640fc810b011629cc02983ef003615540f2814713ea00c40bc8d59012a3d643ba80010356236400e803a802f000c312855503ca044c0858005028e27d4008803102f2356402c8151012a07e47ac800b1ca2001c01387750222035c00b8305005a1844464840d080e309a00ac0e10029005e4b588c500020d3200ac10302861cdc07d401380a21f42003c8f71f4900160058003000a006400380130d2205ac01281a30292155422b801501ae01541db4015808a2b1454781cd003d004e0038019000a004c0058003002a113c22b80210142139c05380b505ba3d74084810f01f2005c4a480d7009a12dc0a2822f0046356c6d681d31965008600a8457089e001c0028003005601bc03a8109015a05cc039802101ae0e041db806d09e209aa010c02b021e001c00c8021007200d2010c02b002a002c78a810908ae113c00380050042007c6a14021815a01bc0058003049e017c40d8029090e25740104035940a0842015c01508ae113c0038019000a004c0058003016a3cf424b808f0126027c0518f0d0316070406b8be700560974041402b81ae3944444888502760d1c6c9861d04ba189a011c22f004500960058f9a804707444384021911621fc48d888c803f22141a38888800f02cc00a8457089e006400280130016000c04780931ca2019400f83d90c0a0ccc0b280210346095c44280d90c3a3b0401184b7035a0ea4003818e80470114343816508e605145668aaf16522cd41538022803f000c00a845707b2028c00c8013011e024c005820900c900663128015800a00da003c34700bd0016009800300f200540b4809d013e02840518005089e115c16b8115000e01040e08be70466187406b83d91c5214aa003c079000a0b5c00a8169022a02840b7816300162a8c06f4005802a028c050809f02de05a40b1801300f2002c0018035022a0124226818b000a01040ca8e37015e001c3548076800f027c04e807902d2045402081c104ce08cc11781c9032a002c0218217000600640fc8a73016204a40034019800606bc0fc847514e605641e583471c52007a002c01502d205bc0b180030016004c03c809d013e02840518035022a099c024844d0316010c0e281eb01be23dc7d28533054a3b042a68509004a024c16e81c1016e00ac4948079002a05a401a81150016004c001816302de027404f80a10146099c0248043004a07e453981eb0a66071447b8fa501be0a9404981c105ba02dc069844d03163b042a68509009e3c04340867909c612f433282fb062a00ac0038479042e047403586b90db200142ce813f0d9e1ce44b5803d082200641c6814c807b0a5c1408aeb18e100160528005003232da015c013042e002c091803d125a063436b86df068e1bf435e826515d200ac0258d7703e2378a01ec12300ae00f414b811d04fa0dc46bd403d8c8e00f4145836b1ad5015e31380dc8093099c22c80490082065471b8d5903f2097a024c0df0656394a01ac1e5002a05bc01a844d0006009400582d30146028402488f703f206d41f78a7300a6137c1d3806902ee0cd2029c4e30cee0ac2024c0350006004c03c802500160b4c088801502d2058c00888f703f23e9416e8a7301a205d4139804909be12f418a81f48093044400a816902c6004c01280790006002c47b8fa503be05bc01a844d0316394405180ab0036016c4b581af125a08c4357803b804e00b44f3839903f500d60f2801300f20054001800b08b2024c01a84b700760fa400884708077002c01a84b7002a027c0518d5908b2058c00187e9035a17f40bd8a72806b01e40098015013e028c6ac80250006035c00584591ca20b4c0888217006a39a400888f703be3e9416e8e9706ea0fa4494815b02462f0c2ad8cf0806b01e400980150142027c0518d59004a000c06b800b08b20b4c04e816f02c6085c1bf87e9035a19e434085fd028a0b442a68bc3196633c4284855a804b02bc00ac013000601e405a803508ae0f642a186210c2e187422780930022023c01282a3001608243c887771c6e0ccc19886871f2e17040e184c7044e0054332870b028a055c56f4035802601e404980030022023c01282a30016394447b8fa504120cc433f832f0d0e01140d1819f1466089c2a686650a62055455b8ad713920db4094402580f2000c00580b51ca2071408882d705a6079400488f71f4a021c0138025089a0f4c26e8435149200d2012c00b002601e405a8e5103ca000c16b88f71f4a0b4c0438093011e00442188111001215a40fc81df038a085c22c83d90152112c115812d019212dc0a2801b125a061c1b9811b00c601241c98cec8027004c03c879d0026043c0848075069e01fa00ec8d911ca0f1446f4013803a004c05a8149092e) (ReplayFast.packedGroup 2 0x4cc30e88f68013002417e8079038a001400380e100021a1c197867f0662002c04a841508520c2c06a8667008e39440138313002200340ee89c900ce2afa008c111000d0026002814b000f00040028095000e002c72881970011001e000816b001614840f28e5100110006002800b012200540008005011a)) (q (ReplayFast.packedGroup 1 0x105439b800f007e215a004c007021e000c002800701ca1acc0708001008a067c343867f001602542148737001e199c1d080ff1505000e00380030012) (ReplayFast.packedGroup 0 0x3810f000e000c0048ef1000200140708045033e002c0088263012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24087 : (runProg 6 (evenMask 217) (s24087,get4 s24087 0) p24087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [30] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [30] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4636,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1052,Z6130,Z1052,Z1052⟩,⟨Z2144,Z7100,Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z7770,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5248 u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1292,(R Z6354 u88 88),Z1292,Z1292⟩,⟨Z2352,Z7237,Z2352,Z2352⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z557 79),Z5450,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,Z6566,Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R Z7404 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3560⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5729 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z6799 u88 88),Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R Z7628 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5091 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,Z6184,Z1083,Z1083⟩,⟨(R u108 Z2173 108),Z7136,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7839,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5288,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1308,Z6410,Z1308,Z1308⟩,⟨Z2375,Z7257,Z2375,Z2375⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z646 79),(R Z5525 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1550 u96 96),Z6626,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2577 113),Z7470,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3641⟩,⟨⟨Z922,(R (R Z5748 u32 32) u96 96),Z922,Z922⟩,⟨Z1977,Z6832,Z1977,Z1977⟩,⟨(R u116 Z2902 116),(R Z7658 u118 118),(R u116 Z2902 116),(R u116 Z2902 116)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5147 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,(R Z6225 u118 118),Z1171,Z1171⟩,⟨(R u108 Z2223 108),Z7184,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3175⟩,⟨⟨(R u65 Z437 65),(R (R Z5352 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z6460,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7308 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3412⟩,⟨⟨(R Z697 u6 6),(R Z5572 u90 90),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6742,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2680 116),(R Z7523 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3719⟩,⟨⟨Z967,(R Z5976 u88 88),Z967,Z967⟩,⟨(R u38 Z2033 38),Z6862,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2961,Z7698,Z2961,Z2961⟩,(R (R Z4269 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,Z5204,Z139,Z139⟩,⟨Z1247,Z6270,Z1247,Z1247⟩,⟨Z2326,(R Z7211 u88 88),Z2326,Z2326⟩,Z3222⟩,⟨⟨(R u76 Z486 76),Z5393,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1478,(R Z6526 u118 118),Z1478,Z1478⟩,⟨(R u108 Z2497 108),(R Z7360 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3496⟩,⟨⟨(R u79 Z747 79),(R (R Z5659 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z6767,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7556 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3787⟩,⟨⟨(R u116 Z1006 116),(R Z6022 u118 118),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2110,(R Z7051 u118 118),Z2110,Z2110⟩,⟨(R Z3014 u90 90),(R Z7739 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R (R Z4516 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,Z6138,Z1063,Z1063⟩,⟨Z2154,Z7108,Z2154,Z2154⟩,⟨(R Z3093 u52 52),(R Z7780 u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5261 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R Z6366 u88 88),Z1296,Z1296⟩,⟨(R u38 Z2357 38),Z7241,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5458 u32 32) u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1517,Z6572,Z1517,Z1517⟩,⟨Z2541,Z7426,Z2541,Z2541⟩,Z3575⟩,⟨⟨Z875,(R (R Z5733 u32 32) u96 96),Z875,Z875⟩,⟨(R Z1920 u102 102),Z6806,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z7636,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5111 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z6192,Z1091,Z1091⟩,⟨(R u108 Z2177 108),(R Z7156 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z344 79),Z5304,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,Z6424,Z1355,Z1355⟩,⟨Z2381,Z7264,Z2381,Z2381⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6658,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7491 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3672⟩,⟨⟨Z935,(R (R Z5752 u32 32) u96 96),Z935,Z935⟩,⟨Z2004,Z6840,Z2004,Z2004⟩,⟨(R u49 Z2920 49),(R Z7665 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5169,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),Z6230,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7191,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3188⟩,⟨⟨(R u65 Z447 65),(R (R Z5366 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6470,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7332,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3420⟩,⟨⟨(R u70 Z706 70),Z5591,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1736,(R Z6750 u88 88),Z1736,Z1736⟩,⟨(R u116 Z2688 116),(R (R Z7529 u88 88) u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3739⟩,⟨⟨Z972,Z5986,Z972,Z972⟩,⟨(R u38 Z2041 38),Z6870,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2978,Z7708,Z2978,Z2978⟩,(R (R Z4326 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5211 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1273,Z6292,Z1273,Z1273⟩,⟨Z2331,Z7216,Z2331,Z2331⟩,(R Z3227 u118 118)⟩,⟨⟨(R u76 Z500 76),Z5402,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1483,Z6535,Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R Z7368 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3506⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z6775,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z7567,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823⟩,⟨⟨(R u116 Z1016 116),Z6104,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2122,Z7067,Z2122,Z2122⟩,⟨Z3018,(R Z7746 u118 118),Z3018,Z3018⟩,(R (R Z4530 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,Z6154,Z1072,Z1072⟩,⟨(R Z2162 u44 44),Z7117,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3097 u44 44) u52 52),Z7793,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),(R (R Z5265 u32 32) u96 96),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1300,(R Z6376 u88 88),Z1300,Z1300⟩,⟨Z2361,Z7247,Z2361,Z2361⟩,(R u127 Z3261 127)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5462 u32 32) u96 96),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z1522 u32 32),(R Z6594 u118 118),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2549 49),(R Z7442 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩,⟨⟨Z888,(R (R Z5737 u32 32) u96 96),Z888,Z888⟩,⟨(R u38 Z1929 38),Z6819,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2852 127),Z7644,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1110 70),Z6200,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2182,(R Z7168 u118 118),Z2182,Z2182⟩,(R u127 Z3152 127)⟩,⟨⟨(R u72 Z386 72),(R Z5327 u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1370,(R Z6442 u118 118),Z1370,Z1370⟩,⟨Z2390,Z7271,Z2390,Z2390⟩,Z3318⟩,⟨⟨Z669,(R (R (R Z5537 u32 32) u90 90) u96 96),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6672,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7503 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3684⟩,⟨⟨Z948,Z5883,Z948,Z948⟩,⟨Z2024,(R Z6846 u118 118),Z2024,Z2024⟩,⟨(R u113 Z2943 113),Z7672,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5186,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,Z6244,Z1195,Z1195⟩,⟨(R u108 Z2280 108),Z7195,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3196⟩,⟨⟨Z455,(R (R Z5370 u32 32) u96 96),Z455,Z455⟩,⟨(R (R Z1415 u12 12) u32 32),Z6490,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2454,(R Z7341 u118 118),Z2454,Z2454⟩,Z3456⟩,⟨⟨(R u70 Z717 70),(R (R Z5602 u32 32) u96 96),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1762 u100 100),Z6754,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7537 u88 88) u118 118),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3760⟩,⟨⟨Z978,Z5991,Z978,Z978⟩,⟨Z2064,(R Z7039 u88 88),Z2064,Z2064⟩,⟨Z2989,Z7717,Z2989,Z2989⟩,(R Z4394 u90 90)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1282 u90 90),Z6306,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,(R Z7225 u118 118),Z2343,Z2343⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5424 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1494,Z6544,Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z7379,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3525⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1831,Z6783,Z1831,Z1831⟩,⟨Z2768,Z7577,Z2768,Z2768⟩,Z3829⟩,⟨⟨Z1031,(R Z6114 u88 88),Z1031,Z1031⟩,⟨Z2131,(R Z7084 u88 88),Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R Z7752 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4542 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5069,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z6170,Z1077,Z1077⟩,⟨(R u108 Z2166 108),Z7128,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u116 Z3106 116),(R Z7813 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z300,(R Z5272 u100 100),Z300,Z300⟩,⟨Z1304,Z6402,Z1304,Z1304⟩,⟨(R u38 Z2365 38),Z7251,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1546,Z6608,Z1546,Z1546⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7453,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3613⟩,⟨⟨Z913,(R (R Z5742 u32 32) u96 96),Z913,Z913⟩,⟨(R u38 Z1941 38),(R Z6827 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2880 u52 52),(R Z7650 u118 118),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5143 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1130,Z6208,Z1130,Z1130⟩,⟨(R Z2214 u44 44),Z7176,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z414 1),(R Z5333 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z6452,Z1381,Z1381⟩,⟨Z2397,(R Z7281 u118 118),Z2397,Z2397⟩,Z3352⟩,⟨⟨(R Z693 u6 6),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7514 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3710⟩,⟨⟨Z960,Z5964,Z960,Z960⟩,⟨Z2029,Z6856,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z7689,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5198 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1207 u8 8) u32 32),Z6254,(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7204 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3210⟩,⟨⟨(R Z482 u12 12),(R Z5375 u100 100),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6502,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2478,Z7354,Z2478,Z2478⟩,Z3489⟩,⟨⟨(R u15 Z728 15),(R (R Z5607 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1772,Z6760,Z1772,Z1772⟩,⟨Z2700,(R Z7545 u88 88),Z2700,Z2700⟩,Z3764⟩,⟨⟨Z987,Z6000,Z987,Z987⟩,⟨(R (R Z2077 u100 100) u102 102),Z7043,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3003,Z7733,Z3003,Z3003⟩,Z4456⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5231 u90 90),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1287,Z6334,Z1287,Z1287⟩,⟨Z2348,Z7229,Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5432 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R Z6561 u118 118),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z7399 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5725 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1873 38),(R Z6794 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,Z7590,Z2806,Z2806⟩,Z3847⟩,⟨⟨Z1045,Z6122,Z1045,Z1045⟩,⟨Z2136,(R Z7094 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z7764 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4562 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,Z6132,Z1053,Z1053⟩,⟨Z2145,(R Z7105 u118 118),Z2145,Z2145⟩,⟨Z3068,Z7772,Z3068,Z3068⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z5254,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1293,(R Z6358 u88 88),Z1293,Z1293⟩,⟨(R u38 Z2353 38),Z7238,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1508,Z6568,Z1508,Z1508⟩,⟨(R u113 Z2538 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5730 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z6802 u88 88),Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R Z7632 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1085,Z6186,Z1085,Z1085⟩,⟨(R u108 Z2174 108),Z7138,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u116 Z3115 116)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5289,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1311,Z6418,Z1311,Z1311⟩,⟨Z2377,Z7258,Z2377,Z2377⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z647 79),(R Z5526 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1551 u90 90),Z6632,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2594,(R Z7472 u118 118),Z2594,Z2594⟩,Z3642⟩,⟨⟨Z925,(R (R Z5749 u32 32) u96 96),Z925,Z925⟩,⟨Z1978,Z6835,Z1978,Z1978⟩,⟨(R (R Z2909 u88 88) u118 118),Z7659,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5149 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1176 u88 88),(R Z6226 u118 118),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2224 108),(R Z7186 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3177⟩,⟨⟨(R u65 Z440 65),Z5356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z6462,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7313 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3413⟩,⟨⟨(R u70 Z702 70),(R Z5577 u90 90),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2682 116),(R Z7524 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3733⟩,⟨⟨Z969,Z5978,Z969,Z969⟩,⟨Z2035,Z6865,Z2035,Z2035⟩,⟨Z2965,Z7701,Z2965,Z2965⟩,(R (R Z4270 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5208 u90 90),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1248,Z6278,Z1248,Z1248⟩,⟨Z2327,(R (R Z7213 u88 88) u118 118),Z2327,Z2327⟩,(R Z3224 u118 118)⟩,⟨⟨(R u76 Z489 76),Z5399,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1479,Z6530,Z1479,Z1479⟩,⟨(R Z2504 u80 80),Z7361,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R Z5660 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z6769,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z7562 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3813⟩,⟨⟨Z1010,Z6026,Z1010,Z1010⟩,⟨Z2116,Z7052,Z2116,Z2116⟩,⟨(R Z3015 u90 90),Z7740,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4522 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4676,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z6144,Z1064,Z1064⟩,⟨Z2155,Z7111,Z2155,Z2155⟩,⟨(R Z3094 u44 44),Z7781,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5262 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R Z6368 u88 88),Z1297,Z1297⟩,⟨Z2358,Z7242,Z2358,Z2358⟩,(R u127 Z3258 127)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5459 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1518,Z6580,Z1518,Z1518⟩,⟨(R u49 Z2546 49),Z7427,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3582⟩,⟨⟨Z885,(R (R Z5734 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1922 u102 102),Z6808,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7641 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5114 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1094,Z6194,Z1094,Z1094⟩,⟨(R u108 Z2178 108),Z7157,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z346 79),(R Z5313 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,Z6426,Z1363,Z1363⟩,⟨Z2384,Z7266,Z2384,Z2384⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6666 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2619 u52 52),(R Z7500 u88 88),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3680⟩,⟨⟨Z938,(R Z5764 u100 100),Z938,Z938⟩,⟨Z2006,Z6841,Z2006,Z2006⟩,⟨(R u49 Z2921 49),Z7666,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5173,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,Z6232,Z1183,Z1183⟩,⟨(R u108 Z2274 108),Z7192,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3190⟩,⟨⟨(R u65 Z449 65),(R (R Z5367 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,Z6472,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7333,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3451⟩,⟨⟨(R u70 Z714 70),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6751,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2691 116),(R Z7530 u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3756⟩,⟨⟨Z973,Z5988,Z973,Z973⟩,⟨(R u38 Z2042 38),Z6873,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2981,(R Z7710 u118 118),Z2981,Z2981⟩,(R (R Z4328 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5212 u100 100),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1274,(R Z6294 u88 88),Z1274,Z1274⟩,⟨Z2339,Z7217,Z2339,Z2339⟩,(R Z3228 u118 118)⟩,⟨⟨(R Z510 u90 90),(R Z5418 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1490,Z6538,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z7370,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3517⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1819,(R Z6777 u118 118),Z1819,Z1819⟩,⟨(R Z2750 u118 118),Z7569,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3826⟩,⟨⟨(R Z1017 u88 88),Z6106,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2125,Z7072,Z2125,Z2125⟩,⟨(R u63 Z3019 63),Z7747,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4532 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1074,(R Z6162 u118 118),Z1074,Z1074⟩,⟨(R u108 Z2163 108),Z7121,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u116 Z3099 116),(R Z7796 u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),(R (R Z5266 u32 32) u96 96),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1301,(R (R Z6394 u88 88) u118 118),Z1301,Z1301⟩,⟨(R u38 Z2362 38),Z7248,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5463 u32 32) u96 96),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1526 u32 32),(R Z6595 u118 118),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2550 49),Z7444,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3593⟩,⟨⟨Z889,(R (R Z5738 u32 32) u96 96),Z889,Z889⟩,⟨(R u38 Z1930 38),Z6821,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2855,Z7645,Z2855,Z2855⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5140 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1119 70),Z6202,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2187,Z7169,Z2187,Z2187⟩,(R u127 Z3153 127)⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1371,Z6446,Z1371,Z1371⟩,⟨Z2393,Z7274,Z2393,Z2393⟩,Z3325⟩,⟨⟨Z671,(R (R (R Z5538 u32 32) u90 90) u96 96),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6696 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7505 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3686⟩,⟨⟨Z949,Z5958,Z949,Z949⟩,⟨Z2025,Z6847,Z2025,Z2025⟩,⟨(R u113 Z2946 113),Z7677,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5193,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1203 u8 8) u32 32),Z6246,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7200 u118 118),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3200⟩,⟨⟨Z459,(R (R Z5371 u32 32) u96 96),Z459,Z459⟩,⟨(R u76 Z1428 76),Z6492,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2475 u44 44),Z7346,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3458⟩,⟨⟨(R Z720 u80 80),(R (R Z5603 u32 32) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,Z6755,Z1765,Z1765⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7538 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3761⟩,⟨⟨Z981,Z5992,Z981,Z981⟩,⟨(R u72 Z2065 72),Z7040,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2990,(R Z7721 u118 118),Z2990,Z2990⟩,(R Z4396 u90 90)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5225 u90 90) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1283 u90 90),Z6310,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,Z7226,Z2344,Z2344⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5427 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1495,Z6546,Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R Z7381 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3536⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R (R Z5714 u32 32) u96 96) u100 100),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6785,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u38 Z2769 38),Z7581,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3830⟩,⟨⟨Z1032,(R Z6116 u88 88),Z1032,Z1032⟩,⟨Z2133,(R Z7085 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z7753,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4544 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1078,Z6174,Z1078,Z1078⟩,⟨Z2168,Z7130,Z2168,Z2168⟩,⟨(R u116 Z3108 116),(R Z7828 u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5273 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1305,Z6404,Z1305,Z1305⟩,⟨(R u38 Z2366 38),Z7253,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z622 15),(R Z5514 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6616,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7454,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3620⟩,⟨⟨(R Z914 u90 90),(R (R Z5743 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 (R Z1946 u6 6) 38),Z6828,(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨Z2883,Z7651,Z2883,Z2883⟩,Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5144 u32 32) u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1155,Z6210,Z1155,Z1155⟩,⟨(R u108 Z2217 108),Z7177,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z415 1),(R Z5334 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,Z6454,Z1387,Z1387⟩,⟨(R Z2398 u102 102),Z7282,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3353⟩,⟨⟨Z694,(R (R Z5548 u90 90) u100 100),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6735,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7515 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3713⟩,⟨⟨Z964,Z5966,Z964,Z964⟩,⟨Z2030,Z6857,Z2030,Z2030⟩,⟨(R u113 Z2955 113),Z7690,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5200,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1208 u8 8) u32 32),Z6262,(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨Z2295,(R Z7205 u88 88),Z2295,Z2295⟩,Z3213⟩,⟨⟨(R Z483 u12 12),(R Z5378 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1447,Z6506,Z1447,Z1447⟩,⟨(R Z2479 u44 44),Z7355,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3491⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R Z6762 u118 118),Z1788,Z1788⟩,⟨(R u49 Z2706 49),(R Z7548 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3765⟩,⟨⟨Z999,Z6006,Z999,Z999⟩,⟨Z2083,Z7044,Z2083,Z2083⟩,⟨Z3008,Z7734,Z3008,Z3008⟩,(R (R Z4470 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5236 u32 32) u96 96),Z194,Z194⟩,⟨Z1289,(R Z6342 u118 118),Z1289,Z1289⟩,⟨Z2349,Z7230,Z2349,Z2349⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z551 79),Z5436,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R Z6562 u118 118),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z7400 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3551⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5726 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1874 38),(R Z6796 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2814 63),Z7596,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3848⟩,⟨⟨Z1046,Z6124,Z1046,Z1046⟩,⟨Z2141,Z7096,Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z7765,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4576 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4658,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1057,Z6134,Z1057,Z1057⟩,⟨Z2146,Z7106,Z2146,Z2146⟩,⟨Z3071,(R Z7774 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,(R Z6362 u88 88),Z1294,Z1294⟩,⟨Z2355,Z7239,Z2355,Z2355⟩,(R u127 Z3255 127)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5456 u32 32) u96 96),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1509,Z6569,Z1509,Z1509⟩,⟨(R u113 Z2539 113),Z7423,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5731 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z6804 u88 88) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z7633,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5107 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,Z6188,Z1087,Z1087⟩,⟨(R u108 Z2175 108),Z7144,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u79 Z340 79),Z5299,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,Z6420,Z1341,Z1341⟩,⟨Z2378,Z7259,Z2378,Z2378⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z648 79),(R Z5528 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6650,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2607 49),(R Z7488 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3652⟩,⟨⟨Z926,(R (R Z5750 u32 32) u96 96),Z926,Z926⟩,⟨Z2001,(R Z6837 u118 118),Z2001,Z2001⟩,⟨Z2912,Z7660,Z2912,Z2912⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5153 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u88 88),(R Z6227 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R Z7188 u88 88),Z2241,Z2241⟩,Z3182⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z6466,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7316 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3417⟩,⟨⟨Z703,(R Z5583 u90 90),Z703,Z703⟩,⟨Z1712,Z6748,Z1712,Z1712⟩,⟨(R u116 Z2684 116),(R Z7525 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3735⟩,⟨⟨Z970,Z5982,Z970,Z970⟩,⟨Z2036,(R Z6867 u118 118),Z2036,Z2036⟩,⟨Z2969,(R Z7703 u118 118),Z2969,Z2969⟩,(R (R Z4271 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5209,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1259,(R Z6286 u118 118),Z1259,Z1259⟩,⟨Z2328,(R Z7214 u88 88),Z2328,Z2328⟩,(R Z3225 u118 118)⟩,⟨⟨(R u76 Z496 76),Z5400,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1481,Z6532,Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z7362,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R u79 Z749 79),(R (R Z5661 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z6771,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),(R Z7563 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3816⟩,⟨⟨(R u116 Z1011 116),Z6028,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2119,Z7058,Z2119,Z2119⟩,⟨(R Z3016 u90 90),Z7741,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4524 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,Z6146,Z1070,Z1070⟩,⟨Z2156,Z7112,Z2156,Z2156⟩,⟨(R (R Z3095 u44 44) u52 52),Z7783,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),(R (R Z5263 u32 32) u96 96),(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1298,(R Z6372 u88 88),Z1298,Z1298⟩,⟨(R u38 Z2359 38),Z7244,(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 Z605 76),(R (R Z5460 u32 32) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1519,Z6586,Z1519,Z1519⟩,⟨(R u49 Z2547 49),(R Z7432 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3586⟩,⟨⟨Z886,(R (R Z5735 u32 32) u96 96),Z886,Z886⟩,⟨(R u38 Z1925 38),Z6817,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2849 127),Z7642,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5116 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z6196,Z1107,Z1107⟩,⟨Z2179,Z7159,Z2179,Z2179⟩,(R u63 Z3140 63)⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R (R Z5316 u32 32) u96 96),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1364,Z6428,Z1364,Z1364⟩,⟨Z2386,Z7268,Z2386,Z2386⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6668 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7501 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3682⟩,⟨⟨Z940,(R Z5786 u100 100),Z940,Z940⟩,⟨Z2007,Z6842,Z2007,Z2007⟩,⟨(R u49 Z2932 49),Z7669,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5177,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z6234,Z1186,Z1186⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7193,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3194⟩,⟨⟨(R u65 Z450 65),(R (R Z5368 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,Z6478,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7334,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452⟩,⟨⟨(R u70 Z715 70),(R (R Z5600 u32 32) u96 96),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6752,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7532 u88 88),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3758⟩,⟨⟨Z975,Z5989,Z975,Z975⟩,⟨(R u38 Z2044 38),Z6880,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2984,Z7714,Z2984,Z2984⟩,(R (R (R Z4378 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z5218,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1277,Z6298,Z1277,Z1277⟩,⟨Z2340,Z7218,Z2340,Z2340⟩,(R Z3229 u118 118)⟩,⟨⟨Z512,(R Z5419 u90 90),Z512,Z512⟩,⟨Z1492,Z6540,Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z7373,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3519⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,(R Z6779 u88 88),Z1822,Z1822⟩,⟨(R u38 Z2756 38),Z7571,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3827⟩,⟨⟨Z1023,Z6108,Z1023,Z1023⟩,⟨Z2128,(R Z7080 u118 118),Z2128,Z2128⟩,⟨(R u63 Z3024 63),Z7748,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4536 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,Z6166,Z1075,Z1075⟩,⟨(R u108 Z2164 108),(R Z7126 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3100 108),Z7799,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),(R (R Z5267 u32 32) u96 96),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1302,(R Z6398 u88 88),Z1302,Z1302⟩,⟨(R u38 Z2363 38),Z7249,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5504,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1535,Z6600,Z1535,Z1535⟩,⟨(R u49 Z2551 49),Z7446,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩,⟨⟨Z903,(R (R Z5739 u32 32) u96 96),Z903,Z903⟩,⟨(R u38 Z1932 38),Z6822,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2859,Z7646,Z2859,Z2859⟩,Z3879⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5141 u32 32) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6204,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2189,(R Z7172 u118 118),Z2189,Z2189⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z5330 u90 90) u100 100),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1375,Z6448,Z1375,Z1375⟩,⟨(R Z2395 u102 102),(R Z7276 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3328⟩,⟨⟨Z690,(R (R (R Z5539 u32 32) u90 90) u96 96),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6698,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7510 u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3697⟩,⟨⟨Z950,Z5960,Z950,Z950⟩,⟨Z2027,Z6848,Z2027,Z2027⟩,⟨(R u113 Z2947 113),(R Z7683 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5195,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1204 u32 32),Z6250,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7202 u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3201⟩,⟨⟨Z478,(R (R Z5372 u32 32) u96 96),Z478,Z478⟩,⟨(R u76 Z1430 76),Z6494,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2476 u44 44),(R Z7351 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3460⟩,⟨⟨(R u15 Z726 15),(R (R Z5604 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1770,Z6756,Z1770,Z1770⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7539 u88 88),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3762⟩,⟨⟨Z982,Z5997,Z982,Z982⟩,⟨(R u72 Z2066 72),Z7041,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2997,(R Z7728 u118 118),Z2997,Z2997⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z5227 u90 90),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1285 u90 90),Z6318,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,Z7227,Z2345,Z2345⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5430 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1496,Z6548,Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z7382,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3545⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6786,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u38 Z2773 38),Z7587,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3831⟩,⟨⟨Z1037,Z6118,Z1037,Z1037⟩,⟨Z2134,(R Z7089 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z7755,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4548 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5077 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1080,(R Z6178 u88 88),Z1080,Z1080⟩,⟨Z2169,Z7131,Z2169,Z2169⟩,⟨(R u116 (R u108 Z3111 108) 116),Z7829,(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5274 u100 100),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1306,Z6406,Z1306,Z1306⟩,⟨Z2367,(R Z7255 u118 118),Z2367,Z2367⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6622 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),(R Z7459 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633⟩,⟨⟨(R Z915 u90 90),(R (R Z5746 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 (R Z1948 u6 6) 38),Z6829,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R Z2884 u52 52),Z7652,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5145 u32 32) u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1167,Z6212,Z1167,Z1167⟩,⟨(R u108 Z2218 108),Z7178,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5341 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z6456,Z1388,Z1388⟩,⟨(R Z2399 u102 102),(R Z7288 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3357⟩,⟨⟨(R Z695 u6 6),(R Z5560 u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6738,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3716⟩,⟨⟨Z965,Z5970,Z965,Z965⟩,⟨(R u38 Z2031 38),Z6859,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2956 113),Z7693,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5201,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,Z6266,Z1235,Z1235⟩,⟨Z2318,(R Z7206 u88 88),Z2318,Z2318⟩,Z3216⟩,⟨⟨Z484,(R Z5380 u100 100),Z484,Z484⟩,⟨Z1452,Z6510,Z1452,Z1452⟩,⟨(R u108 Z2491 108),Z7356,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3493⟩,⟨⟨(R u15 Z732 15),(R (R Z5655 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,Z6763,Z1789,Z1789⟩,⟨(R u49 Z2707 49),(R (R Z7550 u88 88) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3773⟩,⟨⟨(R u116 Z1000 116),Z6008,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2084,Z7046,Z2084,Z2084⟩,⟨Z3012,Z7735,Z3012,Z3012⟩,(R (R Z4472 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5243,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1290,Z6346,Z1290,Z1290⟩,⟨(R u38 Z2350 38),Z7231,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z555 79),Z5439,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1505,(R Z6563 u118 118),Z1505,Z1505⟩,⟨(R u113 Z2535 113),(R Z7401 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5727 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1875 38),(R Z6797 u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2815 63),Z7604,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3849⟩,⟨⟨Z1048,Z6126,Z1048,Z1048⟩,⟨Z2142,Z7097,Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z7768 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4668,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1058,Z6136,Z1058,Z1058⟩,⟨Z2153,Z7107,Z2153,Z2153⟩,⟨Z3075,Z7775,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5260 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R Z6364 u88 88),Z1295,Z1295⟩,⟨(R u38 Z2356 38),Z7240,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z599 76),(R (R Z5457 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1510,Z6571,Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z7424,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3572⟩,⟨⟨Z864,(R (R Z5732 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1919 u102 102),(R Z6805 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z7635,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3863⟩⟩,⟨⟨⟨Z35,(R Z5110 u90 90),Z35,Z35⟩,⟨Z1089,Z6190,Z1089,Z1089⟩,⟨(R u108 Z2176 108),Z7154,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z343 79),Z5303,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z6422,Z1343,Z1343⟩,⟨Z2380,(R Z7263 u118 118),Z2380,Z2380⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z656 79),(R Z5531 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,Z6652,Z1553,Z1553⟩,⟨(R u49 Z2609 49),(R Z7490 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3661⟩,⟨⟨Z934,(R (R Z5751 u32 32) u96 96),Z934,Z934⟩,⟨Z2002,Z6839,Z2002,Z2002⟩,⟨(R u49 Z2917 49),Z7663,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z4168⟩⟩,⟨⟨⟨Z88,(R Z5154 u100 100),Z88,Z88⟩,⟨(R Z1179 u88 88),(R Z6228 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2269 108),Z7190,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3184⟩,⟨⟨(R u65 Z446 65),(R (R Z5365 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z6468,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7318 u88 88) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418⟩,⟨⟨(R u70 Z705 70),(R (R Z5587 u32 32) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u38 Z1723 38),Z6749,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2686 116),(R Z7527 u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3738⟩,⟨⟨Z971,Z5984,Z971,Z971⟩,⟨Z2038,Z6868,Z2038,Z2038⟩,⟨Z2977,Z7705,Z2977,Z2977⟩,(R (R Z4272 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5210,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1260,Z6290,Z1260,Z1260⟩,⟨Z2330,Z7215,Z2330,Z2330⟩,Z3226⟩,⟨⟨(R u76 Z498 76),Z5401,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1482,Z6533,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z7363,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨(R u79 Z750 79),(R (R Z5662 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),Z6772,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3817⟩,⟨⟨(R u116 Z1012 116),Z6102,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2121,Z7062,Z2121,Z2121⟩,⟨(R Z3017 u90 90),Z7744,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4528 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1071,Z6148,Z1071,Z1071⟩,⟨(R Z2157 u44 44),(R Z7116 u118 118),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7792 u118 118),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),(R (R Z5264 u32 32) u96 96),(R u72 (R u70 Z276 70) 72),(R u72 (R u70 Z276 70) 72)⟩,⟨Z1299,(R Z6374 u88 88),Z1299,Z1299⟩,⟨Z2360,(R Z7246 u118 118),Z2360,Z2360⟩,(R u127 Z3260 127)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5461 u32 32) u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1520,(R Z6593 u118 118),Z1520,Z1520⟩,⟨(R u49 Z2548 49),Z7437,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3589⟩,⟨⟨Z887,(R (R Z5736 u32 32) u96 96),Z887,Z887⟩,⟨(R u38 Z1927 38),Z6818,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2850 127),Z7643,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5127 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1108 70),Z6198,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2181,Z7162,Z2181,Z2181⟩,(R u127 Z3151 127)⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z5320,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1366,Z6434,Z1366,Z1366⟩,⟨Z2387,(R Z7270 u118 118),Z2387,Z2387⟩,Z3317⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6670,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7502 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3683⟩,⟨⟨Z941,(R Z5787 u100 100),Z941,Z941⟩,⟨Z2009,Z6844,Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R Z7671 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5183,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1189,Z6242,Z1189,Z1189⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7194,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3195⟩,⟨⟨(R u65 Z452 65),(R (R Z5369 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R Z6486 u118 118),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7336,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3454⟩,⟨⟨Z716,(R (R Z5601 u32 32) u96 96),Z716,Z716⟩,⟨(R (R Z1761 u100 100) u102 102),Z6753,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2695 116),(R Z7535 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3759⟩,⟨⟨Z976,Z5990,Z976,Z976⟩,⟨Z2047,Z7038,Z2047,Z2047⟩,⟨Z2986,(R Z7716 u118 118),Z2986,Z2986⟩,(R (R (R Z4380 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5222 u90 90),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1280,Z6302,Z1280,Z1280⟩,⟨Z2342,Z7220,Z2342,Z2342⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1493,Z6542,Z1493,Z1493⟩,⟨(R u113 Z2528 113),(R Z7375 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3521⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,Z6782,Z1825,Z1825⟩,⟨(R u38 Z2767 38),(R Z7576 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3828⟩,⟨⟨Z1025,Z6110,Z1025,Z1025⟩,⟨Z2130,(R Z7082 u88 88),Z2130,Z2130⟩,⟨(R u63 Z3025 63),Z7750,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4540 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5062 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z6168,Z1076,Z1076⟩,⟨(R u108 Z2165 108),Z7127,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7801 u118 118),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z5269 u100 100),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1303,(R Z6400 u88 88),Z1303,Z1303⟩,⟨Z2364,Z7250,Z2364,Z2364⟩,(R u63 Z3266 63)⟩,⟨⟨Z618,Z5505,Z618,Z618⟩,⟨Z1536,Z6604,Z1536,Z1536⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7451 u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3602⟩,⟨⟨(R Z912 u90 90),(R (R Z5741 u32 32) u96 96),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1936 38),Z6825,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2875,Z7648,Z2875,Z2875⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5142 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z6206,Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z7174 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3162 127)⟩,⟨⟨Z406,(R Z5332 u90 90),Z406,Z406⟩,⟨Z1376,Z6450,Z1376,Z1376⟩,⟨(R Z2396 u102 102),Z7277,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3351⟩,⟨⟨(R Z692 u6 6),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6710 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7512 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3704⟩,⟨⟨Z951,Z5962,Z951,Z951⟩,⟨Z2028,(R Z6854 u118 118),Z2028,Z2028⟩,⟨(R u113 Z2952 113),Z7688,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5197 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1205 u8 8),Z6252,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7203 u88 88),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3203⟩,⟨⟨Z479,(R Z5374 u100 100),Z479,Z479⟩,⟨(R u76 Z1440 76),Z6498,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2477 u44 44),Z7353,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3488⟩,⟨⟨(R u15 Z727 15),(R (R Z5606 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1771,Z6757,Z1771,Z1771⟩,⟨(R u116 (R Z2699 u100 100) 116),(R (R Z7544 u88 88) u118 118),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3763⟩,⟨⟨Z984,Z5999,Z984,Z984⟩,⟨(R u72 Z2076 72),Z7042,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z3002,(R Z7732 u118 118),Z3002,Z3002⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5229 u90 90),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1286 u90 90),Z6326,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,Z7228,Z2347,Z2347⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5431,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1497,Z6556,Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z7387,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R Z6791 u118 118),Z1871,Z1871⟩,⟨Z2775,Z7588,Z2775,Z2775⟩,Z3842⟩,⟨⟨Z1038,Z6120,Z1038,Z1038⟩,⟨Z2135,(R Z7091 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z7758,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4552 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5088 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1081,Z6182,Z1081,Z1081⟩,⟨Z2172,Z7133,Z2172,Z2172⟩,⟨(R u108 Z3113 108),(R Z7832 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5275 u100 100),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1307,Z6408,Z1307,Z1307⟩,⟨(R u38 Z2368 38),Z7256,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5522 u90 90) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6624 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2576 113),(R Z7466 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3639⟩,⟨⟨Z917,(R (R Z5747 u32 32) u96 96),Z917,Z917⟩,⟨(R u38 (R Z1950 u6 6) 38),Z6830,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R u116 Z2891 116),Z7656,(R u116 Z2891 116),(R u116 Z2891 116)⟩,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5146 u32 32) u96 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1168,Z6218,Z1168,Z1168⟩,⟨(R u108 Z2219 108),Z7181,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z434 65),Z5345,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z6458,Z1389,Z1389⟩,⟨(R Z2400 u102 102),(R Z7292 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3359⟩,⟨⟨(R Z696 u6 6),(R Z5562 u90 90),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6741,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2678 116),(R Z7522 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3718⟩,⟨⟨Z966,(R Z5974 u88 88),Z966,Z966⟩,⟨(R u38 Z2032 38),(R Z6861 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2958 113),(R Z7695 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5202,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,Z6268,Z1236,Z1236⟩,⟨Z2319,(R Z7208 u88 88),Z2319,Z2319⟩,Z3219⟩,⟨⟨(R Z485 u12 12),Z5390,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1470,Z6518,Z1470,Z1470⟩,⟨(R u108 Z2492 108),Z7358,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3495⟩,⟨⟨(R u15 Z741 15),(R (R Z5656 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,(R Z6765 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z7551 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3774⟩,⟨⟨(R u116 Z1005 116),Z6014,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2108,Z7047,Z2108,Z2108⟩,⟨(R Z3013 u90 90),Z7737,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R (R Z4514 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5247 u32 32) u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1291,(R Z6350 u88 88),Z1291,Z1291⟩,⟨Z2351,(R Z7236 u118 118),Z2351,Z2351⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z556 79),Z5447,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,(R Z6564 u118 118),Z1506,Z1506⟩,⟨(R u113 Z2536 113),(R Z7402 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3557⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5728 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1879 38),(R Z6798 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2826 63),Z7617,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨Z1051,Z6128,Z1051,Z1051⟩,⟨Z2143,Z7098,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z7769,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24087 ok24087)
