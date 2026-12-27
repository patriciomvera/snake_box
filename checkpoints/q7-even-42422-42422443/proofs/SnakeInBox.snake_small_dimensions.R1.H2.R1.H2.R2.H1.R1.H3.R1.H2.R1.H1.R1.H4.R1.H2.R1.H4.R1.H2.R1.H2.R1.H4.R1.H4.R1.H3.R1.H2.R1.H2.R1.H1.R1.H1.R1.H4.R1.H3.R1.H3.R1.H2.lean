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
private def s16918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862972514117985091624) (lf 57349) (lf 57349)) (node (lf 1564855) (lf 127558315606120) (lf 1564855) (lf 1564855)) (node (lf 1974385) (lf 7969939303522319876164) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 10403094675) (lf 1135009369000722484) (lf 10403094675) (lf 10403094675)) (node (lf 62128917192721) (lf 1044950569250971730) (lf 62128917192721) (lf 62128917192721)) (lf 136905641238713) (lf 1116999922186387510)) (node (node (lf 8191210140627507527822) (lf 8043744299713359953998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51133398278219) (lf 1098953083654602760) (lf 51133398278219) (lf 51133398278219)) (lf 8658034801) (lf 426000)) (node (node (lf 7583637521) (lf 936830092729516052) (lf 7583637521) (lf 7583637521)) (node (lf 7852630117) (lf 12348784682) (lf 7852630117) (lf 7852630117)) (lf 3375425) (lf 14362001432))) (node (node (node (lf 1006706695) (lf 123156577386536) (lf 1006706695) (lf 1006706695)) (node (lf 1613893) (lf 909834883244310596) (lf 1613893) (lf 1613893)) (lf 7852679219) (lf 3391869)) (node (node (lf 5838921751) (lf 102266795671606) (lf 5838921751) (lf 5838921751)) (node (lf 14430134419) (lf 127558314983528) (lf 14430134419) (lf 14430134419)) (lf 16980598971) (lf 16913031292)) (node (node (lf 417827) (lf 8855446081551400173658) (lf 417827) (lf 417827)) (node (lf 1567320846489067610) (lf 101165002620948) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3162371) (lf 1116998268757737488)) (node (node (lf 64325524299797) (lf 909818390569893926) (lf 64325524299797) (lf 64325524299797)) (node (lf 15638257863) (lf 1044932977064640562) (lf 15638257863) (lf 15638257863)) (lf 3293511) (lf 837761893560287260))) (node (node (node (lf 13745036271621) (lf 9297978763947629002798) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035941177349128326) (lf 122608834805830) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13724936101522781798452) (lf 123158389325848)) (node (node (lf 3959660571) (lf 9298276008120105762874) (lf 3959660571) (lf 3959660571)) (node (lf 118761350267028) (lf 747672312182259720) (lf 118761350267028) (lf 118761350267028)) (lf 140754468946164) (lf 131948911722512)) (node (node (lf 2751782921) (lf 101164197339144) (lf 2751782921) (lf 2751782921)) (node (lf 53332555800609) (lf 9002956945263654748180) (lf 53332555800609) (lf 53332555800609)) (lf 3424537) (lf 1117015860944044048)) (node (node (lf 136902151184567) (lf 14965768234) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904835915945) (lf 12348915772) (lf 136904835915945) (lf 136904835915945)) (lf 3227987) (lf 123151745187868))) (node (node (node (lf 5301723147) (lf 8265105211006091182126) (lf 5301723147) (lf 5301723147)) (node (lf 13960298692) (lf 122609103372362) (lf 13960298692) (lf 13960298692)) (lf 16577880247) (lf 95661001654307)) (node (node (lf 778273) (lf 131955220676686) (lf 778273) (lf 778273)) (node (lf 9076798002144061472918) (lf 936823494652952584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105567) (lf 819747494782369808)) (node (node (lf 10994736874783047434250) (lf 1044957718224109576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 843811) (lf 91265639612454) (lf 843811) (lf 843811)) (lf 3326251) (lf 11677319192)) (node (node (lf 35738222026805) (lf 1044957721042681906) (lf 35738222026805) (lf 35738222026805)) (node (lf 13429788193594314408036) (lf 936856480001851452) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3318163) (lf 14362001436)))) (node (node (node (node (lf 90119) (lf 819747494782468136) (lf 90119) (lf 90119)) (node (lf 106115624272032) (lf 107758515421244) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584194641) (lf 9002983993249698086980) (lf 7584194641) (lf 7584194641)) (lf 3178869)) (node (node (lf 14161436819) (lf 14630469684) (lf 14161436819) (lf 14161436819)) (node (lf 16174948559) (lf 1098993765584724050) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812360920) (lf 981891933633462330)) (node (node (lf 4362346525) (lf 9298122896727891165262) (lf 4362346525) (lf 4362346525)) (node (lf 67626072694811) (lf 9002758786880050085908) (lf 67626072694811) (lf 67626072694811)) (lf 8657969217) (lf 864791188308672528)) (node (node (lf 32439284441139) (lf 1044916484390510612) (lf 32439284441139) (lf 32439284441139)) (node (lf 15638241477) (lf 1044942872669356074) (lf 15638241477) (lf 15638241477)) (lf 3522881) (lf 16643981336))) (node (node (node (lf 2617368583) (lf 9150666016837537234984) (lf 2617368583) (lf 2617368583)) (node (lf 1459221259480481796) (lf 972885278027612228) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577896691) (lf 3383707)) (node (node (lf 14429642887) (lf 136351656640566) (lf 14429642887) (lf 14429642887)) (node (lf 8929206034056095482002) (lf 134155384815724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846250171) (lf 1080987068958376032)) (node (node (lf 88859811084653856798556166) (lf 9150666047623862812768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1826911) (lf 882786895388966932) (lf 1826911) (lf 1826911)) (lf 3285391) (lf 14630469648)) (node (node (lf 11437260579116744491030) (lf 945847187588923430) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577781927) (lf 882803390747803698) (lf 16577781927) (lf 16577781927)) (lf 3260747) (lf 819750793317302300))) (node (node (node (lf 9740061028098481635332) (lf 8855274920576303972398) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 50033081278475) (lf 1098987168514957382) (lf 50033081278475) (lf 50033081278475)) (lf 139104933028069) (lf 107214597963804)) (node (node (lf 12550627475) (lf 123158187999296) (lf 12550627475) (lf 12550627475)) (node (lf 48934106587207) (lf 74774038790152) (lf 48934106587207) (lf 48934106587207)) (lf 16980590836) (lf 3489890320)) (node (node (lf 12416524455) (lf 882780300131205128) (lf 12416524455) (lf 12416524455)) (node (lf 141302345441489) (lf 1098959680724369428) (lf 141302345441489) (lf 141302345441489)) (lf 3440925) (lf 1135043453861691408)) (node (node (lf 136352328261814) (lf 114355585286186) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117024664621465828) (lf 972888582535184458) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539287) (lf 12214255644))) (node (node (node (lf 13892706439) (lf 9298140893534214635566) (lf 13892706439) (lf 13892706439)) (node (lf 43435743043599) (lf 972891875097378896) (lf 43435743043599) (lf 43435743043599)) (lf 2039929) (lf 107214597963828)) (node (node (lf 86441664369572614215221262) (lf 123159664394326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 53332287348761) (lf 1098953083654209544) (lf 53332287348761) (lf 53332287348761)) (lf 2056415) (lf 1134999473395925008)) (node (node (lf 104465350049934) (lf 1099000913752653832) (lf 104465350049934) (lf 104465350049934)) (node (lf 1925349) (lf 8560172046994641551398) (lf 1925349) (lf 1925349)) (lf 3375413) (lf 426008)) (node (node (lf 68723570860085) (lf 107764488331332) (lf 68723570860085) (lf 68723570860085)) (node (lf 1639378441600868452) (lf 972888576092618812) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490145) (lf 16643981340)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (node (lf 565315) (lf 122610042732604) (lf 565315) (lf 565315)) (node (lf 1153054011731804368) (lf 1099005860212703324) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3252619)) (node (node (lf 29138736029715) (lf 16912449588) (lf 29138736029715) (lf 29138736029715)) (node (lf 50033618214931) (lf 1044957723592818776) (lf 50033618214931) (lf 50033618214931)) (lf 9445854496202495295672) (lf 1135014320964337722)) (node (node (lf 6509830169) (lf 9150666037728258162766) (lf 6509830169) (lf 6509830169)) (node (lf 999919527894007962) (lf 7674647256766074994708) (lf 999919527894007962) (lf 999919527894007962)) (lf 17249050849) (lf 1080963973643681808)) (node (node (lf 133603213598867) (lf 1098959680724262932) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876165) (lf 1044953867785797674) (lf 1876165) (lf 1876165)) (lf 3227973) (lf 1008926169741606936))) (node (node (node (lf 13355786375) (lf 864786790262145070) (lf 13355786375) (lf 13355786375)) (node (lf 12027736550504854511682) (lf 1044957722250641476) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577880243) (lf 1597456)) (node (node (lf 48929945329673) (lf 105565599039546) (lf 48929945329673) (lf 48929945329673)) (node (lf 16443400389) (lf 8559955857719852957704) (lf 16443400389) (lf 16443400389)) (lf 70926889492573) (lf 95660598820880)) (node (node (lf 127005338443943) (lf 122608834625599) (lf 127005338443943) (lf 127005338443943)) (node (lf 778319) (lf 945837291111677972) (lf 778319) (lf 778319)) (lf 3211529) (lf 16912449552)) (node (node (lf 101717107957927) (lf 122606687322150) (lf 101717107957927) (lf 101717107957927)) (node (lf 66527500754985) (lf 107764488110140) (lf 66527500754985) (lf 66527500754985)) (lf 3178833) (lf 1008901980485435420))) (node (node (node (lf 11275411590) (lf 9150449847353957941294) (lf 11275411590) (lf 11275411590)) (node (lf 12175328519691862294538) (lf 1004418179181199434) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1135043461982863588) (lf 119859854393372)) (node (node (lf 51129505521685) (lf 7896134310629814681664) (lf 51129505521685) (lf 51129505521685)) (node (lf 47834326425623) (lf 801715507710803976) (lf 47834326425623) (lf 47834326425623)) (lf 1056863) (lf 229392)) (node (node (lf 128105521160359) (lf 909801897895477256) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153045214564843680) (lf 801731999311478822) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408159) (lf 119852807454744)) (node (node (lf 67623924949019) (lf 7248535594) (lf 67623924949019) (lf 67623924949019)) (node (lf 1117024664621449384) (lf 972892980581695570) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342681) (lf 12482723868))) (node (node (node (lf 5435957263) (lf 9150666020136072118318) (lf 5435957263) (lf 5435957263)) (node (lf 8781650092566125297862) (lf 1044949469739343952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13872528070710259515480) (lf 119859854393396)) (node (node (lf 1564833) (lf 136354072559706) (lf 1564833) (lf 1564833)) (node (lf 1549291054346977304) (lf 936823496532164616) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 1958111) (lf 864786790262095888)) (node (node (lf 4362461225) (lf 801722103908155412) (lf 4362461225) (lf 4362461225)) (node (lf 1892547) (lf 1098969576328888358) (lf 1892547) (lf 1892547)) (lf 3408183) (lf 12482723864)) (node (node (lf 68723839311901) (lf 122609103994954) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175194347) (lf 115454895603772) (lf 16175194347) (lf 16175194347)) (lf 3228003) (lf 1080983764853276700)))) (node (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (node (lf 1614019) (lf 14966161468) (lf 1614019) (lf 1614019)) (lf 1153054011731804368) (lf 3506553)) (node (node (lf 10182836931262867980292) (lf 1008926169741606964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12470512453668770955282) (lf 7248535644) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8255135803) (lf 14631329882)) (node (node (lf 15101075617) (lf 9150566962934502342742) (lf 15101075617) (lf 15101075617)) (node (lf 68725987057755) (lf 909828289731313684) (lf 68725987057755) (lf 68725987057755)) (lf 17249018049) (lf 1008908577555300368)) (node (node (lf 133053390676114) (lf 122606687060006) (lf 133053390676114) (lf 133053390676114)) (node (lf 7047274567) (lf 101167015886898) (lf 7047274567) (lf 7047274567)) (lf 3162439) (lf 1117015860944044056))) (node (node (node (lf 7305658333200028598407) (lf 1135002771930906670) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 98531217821735768159698950) (lf 936857580520210502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007157) (lf 286744)) (node (node (lf 10330573015638421454856) (lf 136351925076026) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14564237461) (lf 6567788562548890320904) (lf 14564237461) (lf 14564237461)) (lf 68726792364093) (lf 105557411430416)) (node (node (lf 1035923583082487942) (lf 747672311309844488) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1827023) (lf 1098959680723976212) (lf 1827023) (lf 1827023)) (lf 3195157) (lf 1117010363385823248)) (node (node (lf 9076653869361651925142) (lf 122606687453222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13282196222757368004648) (lf 115461069619260) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3293521) (lf 102258474123292))) (node (node (node (lf 5033517067) (lf 123156980039726) (lf 5033517067) (lf 5033517067)) (node (lf 1053962173398212802) (lf 122609103241290) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7986667575) (lf 138551552344092)) (node (node (lf 85837127663781805736280084) (lf 9298239982621621616704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 135804116164807) (lf 945857085945036808) (lf 135804116164807) (lf 135804116164807)) (lf 115457138689183988937637950) (lf 131948911755280)) (node (node (lf 15637749897) (lf 972852292678778888) (lf 15637749897) (lf 15637749897)) (node (lf 942181) (lf 936849888703545382) (lf 942181) (lf 942181)) (lf 3162407) (lf 11274616856)) (node (node (lf 104466155454618) (lf 882803389875388466) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181262891) (lf 1098997068683182168) (lf 7181262891) (lf 7181262891)) (lf 3178845) (lf 12885426204))) (node (node (node (lf 3422724115) (lf 1080963973643681844) (lf 3422724115) (lf 3422724115)) (node (lf 1712209) (lf 1098992666073096272) (lf 1712209) (lf 1712209)) (lf 136905775554793) (lf 13087719478)) (node (node (lf 1826971) (lf 138553498501216) (lf 1826971) (lf 1826971)) (node (lf 136904298930391) (lf 74774039199752) (lf 136904298930391) (lf 136904298930391)) (lf 2105473) (lf 1135002771930857488)) (node (node (lf 7583834159) (lf 882786897200971796) (lf 7583834159) (lf 7583834159)) (node (lf 1089999768121016514) (lf 1044932977064558634) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391803) (lf 1008911876090232856)) (node (node (lf 516151) (lf 118759604609112) (lf 516151) (lf 516151)) (node (lf 16040943791) (lf 127550328897596) (lf 16040943791) (lf 16040943791)) (lf 3211625) (lf 1135039055815114780))))) (node (node (node (node (node (lf 90117) (lf 95668786282536) (lf 90117) (lf 90117)) (node (lf 1564847) (lf 14966784108) (lf 1564847) (lf 1564847)) (node (lf 70926084186217) (lf 972885277826285636) (lf 70926084186217) (lf 70926084186217)) (lf 3260781)) (node (node (lf 12013707411) (lf 12885426228) (lf 12013707411) (lf 12013707411)) (node (lf 1513271053890756686) (lf 1044957723190165586) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 136905641107641) (lf 1135014320695902262)) (node (node (lf 1318945) (lf 8265105228598277226574) (lf 1318945) (lf 1318945)) (node (lf 51133398278171) (lf 828753600833699860) (lf 51133398278171) (lf 51133398278171)) (lf 8658034785) (lf 123151745187856)) (node (node (lf 7583834129) (lf 945837291984273428) (lf 7583834129) (lf 7583834129)) (node (lf 7315693637) (lf 118753161871402) (lf 7315693637) (lf 7315693637)) (lf 3408193) (lf 14630469656))) (node (node (node (lf 1543577607) (lf 131952670539816) (lf 1543577607) (lf 1543577607)) (node (lf 178127595151426) (lf 936856481008582724) (lf 178127595151426) (lf 178127595151426)) (lf 8255332435) (lf 3416479)) (node (node (lf 12282159251) (lf 105565330604086) (lf 12282159251) (lf 12282159251)) (node (lf 16309248211) (lf 1099005860212703327) (lf 16309248211) (lf 16309248211)) (lf 16846315739) (lf 1008919579315667022)) (node (node (lf 1876137) (lf 9150593986731289870426) (lf 1876137) (lf 1876137)) (node (lf 1567305453124927516) (lf 1044936278552674324) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3187075) (lf 1135012667535654928)) (node (node (lf 1387172460931489842) (lf 1004413778718703654) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 15638257831) (lf 7969876243231931924530) (lf 15638257831) (lf 15638257831)) (lf 3162443) (lf 11274616860))) (node (node (node (lf 22541666230281) (lf 102266258800686) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035945575395639430) (lf 1044957722384859206) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104933028083) (lf 138551552344088)) (node (node (lf 6107144219) (lf 113262583201856) (lf 6107144219) (lf 6107144219)) (node (lf 134154513055892) (lf 9002758780282980319240) (lf 134154513055892) (lf 134154513055892)) (lf 140754468946164) (lf 136347495104528)) (node (node (lf 7046766631) (lf 122607895642120) (lf 7046766631) (lf 7046766631)) (node (lf 106390194929471084095537184) (lf 9002983966861419020308) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3490073) (lf 1135030259721961488)) (node (node (lf 136901614297257) (lf 107758515421226) (lf 136901614297257) (lf 136901614297257)) (node (lf 132506789388457) (lf 134152767569980) (lf 132506789388457) (lf 132506789388457)) (lf 3277139) (lf 131948911951900))) (node (node (node (lf 5301723143) (lf 9150548926545760272430) (lf 5301723143) (lf 5301723143)) (node (lf 1695823) (lf 1098989367538212938) (lf 1695823) (lf 1695823)) (lf 16577781975) (lf 95662008336430)) (node (node (lf 221207) (lf 136353267253326) (lf 221207) (lf 221207)) (node (lf 9076798001593970114710) (lf 972852292208787464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535) (lf 837761893560287248)) (node (node (lf 10994736881380117200906) (lf 74774039224328) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 942187) (lf 1044926379994873894) (lf 942187) (lf 942187)) (lf 3178801) (lf 1008901980485435416)) (node (node (lf 35738222026781) (lf 122607492759602) (lf 35738222026781) (lf 35738222026781)) (node (lf 1639371844329750628) (lf 972885277557686332) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3375457) (lf 14630469660)))) (node (node (node (node (lf 155655) (lf 11274715176) (lf 155655) (lf 155655)) (node (lf 140750441922744) (lf 108858027065404) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584161873) (lf 107759388033092) (lf 7584161873) (lf 7584161873)) (lf 3228021)) (node (node (lf 7748434236364146507923) (lf 15033172020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16175079633) (lf 118753631895640) (lf 16175079633) (lf 16175079633)) (lf 9445854497302812360888) (lf 1008913531397734458)) (node (node (lf 6509830173) (lf 8265123242996786741326) (lf 6509830173) (lf 6509830173)) (node (lf 104575551798932480008470554) (lf 101165002211348) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 8657838145) (lf 12214255632)) (node (node (lf 92487031301390908245950482) (lf 1044957719029415956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1908965) (lf 107759387836458) (lf 1908965) (lf 1908965)) (lf 3547567) (lf 16912449560))) (node (node (node (lf 4764852231) (lf 9298239969427482083368) (lf 4764852231) (lf 4764852231)) (node (lf 1459221259480481796) (lf 107758515617860) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846332147) (lf 3441023)) (node (node (lf 14429905047) (lf 138550679928886) (lf 14429905047) (lf 14429905047)) (node (lf 14564352197) (lf 6124985639985762959368) (lf 14564352197) (lf 14564352197)) (lf 16846119099) (lf 1117015865977405536)) (node (node (lf 88859811120682653817520134) (lf 9298240000213807661152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 794719) (lf 891794094777925652) (lf 794719) (lf 794719)) (lf 3293443) (lf 15033171984)) (node (node (lf 11437512784544503578662) (lf 1004418176765280294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15503777959) (lf 9002947954557074407474) (lf 15503777959) (lf 15503777959)) (lf 3293515) (lf 837765192095219740))) (node (node (node (lf 9740061028098951421956) (lf 9150422825756193669166) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12175328519692063694914) (lf 1099000917913403462) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980582645) (lf 107214866432028)) (node (node (lf 14698111123) (lf 131954281152576) (lf 14698111123) (lf 14698111123)) (node (lf 65426915254343) (lf 801715504489578504) (lf 65426915254343) (lf 65426915254343)) (lf 17181942004) (lf 100059182235664)) (node (node (lf 11342766217) (lf 1004410478170505224) (lf 11342766217) (lf 11342766217)) (node (lf 1153045214564909264) (lf 1044926379994726438) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490077) (lf 102258473926680)) (node (node (lf 136351858475176) (lf 118753631862826) (lf 136351858475176) (lf 136351858475176)) (node (lf 1080992019110461608) (lf 972891881070067792) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178841) (lf 1080963973643681820))) (node (node (node (lf 13892968591) (lf 8855446057362144362542) (lf 13892968591) (lf 13892968591)) (node (lf 100949364644900102929465358) (lf 1004421478118785104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 70926621122665) (lf 107214866432052)) (node (node (lf 1319067) (lf 131955757547606) (lf 1319067) (lf 1319067)) (node (lf 66526426882073) (lf 8560172030501967134728) (lf 66526426882073) (lf 66526426882073)) (lf 2023663) (lf 95661001654288)) (node (node (lf 130854635823270) (lf 747678908379611156) (lf 130854635823270) (lf 130854635823270)) (node (lf 1990885) (lf 972868785151868966) (lf 1990885) (lf 1990885)) (lf 3391797) (lf 131948911951896)) (node (node (lf 68723570860061) (lf 122608701341764) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 1044949469739221052) (lf 1957999) (lf 1957999)) (lf 3514795) (lf 16912449564)))) (node (node (node (node (lf 1597575) (lf 8855256902879259574312) (lf 1597575) (lf 1597575)) (node (lf 581699) (lf 14966030396) (lf 581699) (lf 581699)) (lf 140753663541480) (lf 3408249)) (node (node (lf 29139004497941) (lf 1008919572671742004) (lf 29139004497941) (lf 29139004497941)) (node (lf 12470512453668972421186) (lf 118754504335448) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8389615731) (lf 13087801408)) (node (node (lf 4362346513) (lf 9298239990318203011150) (lf 4362346513) (lf 4362346513)) (node (lf 1126021967331868826) (lf 101165002358804) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17249050817) (lf 1116992771199516688)) (node (node (lf 102266796662930) (lf 122606686912550) (lf 102266796662930) (lf 102266796662930)) (node (lf 1892455) (lf 127550597431338) (lf 1892455) (lf 1892455)) (lf 3260741) (lf 1117012562409111576))) (node (node (node (lf 13355835527) (lf 11677368366) (lf 13355835527) (lf 13355835527)) (node (lf 12027664488512300269574) (lf 107759388057668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16846315699) (lf 123158389325840)) (node (node (lf 10330320810210796666888) (lf 8855301948771138011194) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14161584277) (lf 666607518889443336) (lf 14161584277) (lf 14161584277)) (lf 68727329366109) (lf 3489857552)) (node (node (lf 100616656707719) (lf 122609640030271) (lf 100616656707719) (lf 100616656707719)) (node (lf 1843423) (lf 81370034962452) (lf 1843423) (lf 1843423)) (lf 3293449) (lf 1117005965339246608)) (node (node (lf 101717107859607) (lf 1044926379995160614) (lf 101717107859607) (lf 101717107859607)) (node (lf 13282196226605860044900) (lf 108863999754300) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211601) (lf 1080959575597105180))) (node (node (node (lf 1376393) (lf 9298023799943902789678) (lf 1376393) (lf 1376393)) (node (lf 99740291233317385788735498) (lf 972888576562495562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543) (lf 123158389325852)) (node (node (lf 51131384569877) (lf 9298140903429819285568) (lf 51131384569877) (lf 51131384569877)) (node (lf 103367511432038939215151126) (lf 9002812823478508863496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007735) (lf 113254932381712)) (node (node (lf 128104447402121) (lf 936823495659749384) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445746397715736690848) (lf 8560090982201348735014) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440927) (lf 123151744991256)) (node (node (lf 94905178124558541550665754) (lf 14966161450) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925227) (lf 118759604584536) (lf 1925227) (lf 1925227)) (lf 3391835) (lf 1080966172666970140))) (node (node (node (lf 5435957257) (lf 9298239972726016966702) (lf 5435957257) (lf 5435957257)) (node (lf 8191291231262545068174) (lf 1044957723055947856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872496543863466164312) (lf 123158389325876)) (node (node (lf 1826977) (lf 138553095848026) (lf 1826977) (lf 1826977)) (node (lf 12691900407449987498008) (lf 9002947931467330224136) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1958079) (lf 11677319184)) (node (node (lf 3154452497) (lf 101165002645524) (lf 3154452497) (lf 3154452497)) (node (lf 1990891) (lf 1044926380263669798) (lf 1990891) (lf 1990891)) (lf 3424567) (lf 1116994970222805016)) (node (node (lf 68723570810909) (lf 114361558098000) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194343) (lf 118753430536252) (lf 16175194343) (lf 16175194343)) (lf 3260771) (lf 1117012562409111580)))) (node (node (node (node (lf 4630585349) (lf 113260972589096) (lf 4630585349) (lf 4630585349)) (node (lf 1630403) (lf 134155384815676) (lf 1630403) (lf 1630403)) (lf 140753663492304) (lf 3539321)) (node (node (lf 1220754) (lf 1080983764853276724) (lf 1220754) (lf 1220754)) (node (lf 102158438020456222074355730) (lf 14966161500) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16980599027) (lf 15033983072)) (node (node (lf 15033958561) (lf 8855446079352376918102) (lf 15033958561) (lf 15033958561)) (node (lf 53332555816989) (lf 936849887495585812) (lf 53332555816989) (lf 53332555816989)) (lf 17248952545) (lf 1116994970222805008)) (node (node (lf 33538661834773) (lf 882796792805621798) (lf 33538661834773) (lf 33538661834773)) (node (lf 7047274535) (lf 882803388063383602) (lf 7047274535) (lf 7047274535)) (lf 3211591) (lf 1135030259721961496))) (node (node (node (lf 1122313) (lf 6863008546213539004462) (lf 1122313) (lf 1122313)) (node (lf 127008023109831) (lf 1004418178912763974) (lf 127008023109831) (lf 127008023109831)) (lf 68727597867061) (lf 1597464)) (node (node (lf 10330573015638421438472) (lf 138550948364346) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16443449493) (lf 828753600028393480) (lf 16443449493) (lf 16443449493)) (lf 114852675792889672658419772) (lf 196624)) (node (node (lf 1035927981128999046) (lf 1004393985495842824) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1843297) (lf 9002893894868871446548) (lf 1843297) (lf 1843297)) (lf 3293461) (lf 1008926169741606928)) (node (node (lf 9076653869361651826838) (lf 1098969576328912934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13282196226605860028456) (lf 118759604551740) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3342673) (lf 105557411659804))) (node (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (node (lf 1712331) (lf 1044946171204460618) (lf 1712331) (lf 1712331)) (lf 16712130775) (lf 878304193193394216)) (node (node (lf 10478164998020239958042) (lf 117661569302606) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9076798002144061571270) (lf 972878683709308936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105595) (lf 136347495137296)) (node (node (lf 128105521160329) (lf 1004421473286946824) (lf 128105521160329) (lf 128105521160329)) (node (lf 876647) (lf 972878685722574886) (lf 876647) (lf 876647)) (lf 3309863) (lf 95661001654296)) (node (node (lf 137451705688242) (lf 1004411580500721714) (lf 137451705688242) (lf 137451705688242)) (node (lf 16040943819) (lf 12348915804) (lf 16040943819) (lf 16040943819)) (lf 3244381) (lf 1080969471201902620))) (node (node (node (lf 5570207763) (lf 12482723892) (lf 5570207763) (lf 5570207763)) (node (lf 62128917192783) (lf 1099000918584492112) (lf 62128917192783) (lf 62128917192783)) (lf 136905775456473) (lf 981891933365026870)) (node (node (lf 1237135) (lf 136355548954736) (lf 1237135) (lf 1237135)) (node (lf 16711950553) (lf 1098953083654471688) (lf 16711950553) (lf 16711950553)) (lf 8658067577) (lf 100059182432272)) (node (node (lf 7583686673) (lf 891794096455729172) (lf 7583686673) (lf 7583686673)) (node (lf 1876069) (lf 12348522538) (lf 1876069) (lf 1876069)) (lf 3440955) (lf 1080969471201902616)) (node (node (lf 516143) (lf 122610043519064) (lf 516143) (lf 516143)) (node (lf 16040911023) (lf 7248511036) (lf 16040911023) (lf 16040911023)) (lf 3309929) (lf 1135043453861691420))))) (node (node (node (node (node (lf 155653) (lf 9150368779262130241576) (lf 155653) (lf 155653)) (node (lf 1581121) (lf 134152767570015) (lf 1581121) (lf 1581121)) (node (lf 62129722695761) (lf 8560262135479863541828) (lf 62129722695761) (lf 62129722695761)) (lf 3309933)) (node (node (lf 14161191059) (lf 1080969471201902644) (lf 14161191059) (lf 14161191059)) (node (lf 1513262256791076880) (lf 115455969452114) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 141303956185305) (lf 13087752250)) (node (node (lf 2214830105) (lf 8855401038958056620110) (lf 2214830105) (lf 2214830105)) (node (lf 67626206978123) (lf 747678906030800916) (lf 67626206978123) (lf 67626206978123)) (lf 8658034753) (lf 131948911951888)) (node (node (lf 1369155863667130408) (lf 81370236551188) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 7852564549) (lf 972885277557686314) (lf 7852564549) (lf 7852564549)) (lf 3440961) (lf 15033171992))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (node (lf 178125514752004) (lf 1004417079266902084) (lf 178125514752004) (lf 178125514752004)) (lf 8255332403) (lf 3539325)) (node (node (lf 14429642899) (lf 123157516910646) (lf 14429642899) (lf 14429642899)) (node (lf 14698569875) (lf 1099005867393450088) (lf 14698569875) (lf 14698569875)) (lf 16846315707) (lf 1008926176385433690)) (node (node (lf 1867944) (lf 9298239996915272777818) (lf 1867944) (lf 1867944)) (node (lf 1567320846287716380) (lf 101165002752020) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3219847) (lf 13825064976)) (node (node (lf 1387172460931489812) (lf 936839988334166054) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 16040911047) (lf 882803389674061874) (lf 16040911047) (lf 16040911047)) (lf 3195211) (lf 1080956277062172700))) (node (node (node (lf 9739988966106397196292) (lf 8043618181331607306286) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486466157489704943750) (lf 108858899685446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712114419) (lf 107214061027356)) (node (node (lf 6107127819) (lf 117660629778496) (lf 6107127819) (lf 6107127819)) (node (lf 134154915709076) (lf 101164196904968) (lf 134154915709076) (lf 134154915709076)) (lf 140754468946164) (lf 138546786795536)) (node (node (lf 57727112241161) (lf 74773166522376) (lf 57727112241161) (lf 57727112241161)) (node (lf 106390194929471084095471648) (lf 1098959680724238356) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3375389) (lf 1117024657037197328)) (node (node (lf 136902151184553) (lf 122608834625578) (lf 136902151184553) (lf 136902151184553)) (node (lf 136904835899561) (lf 972885284000301124) (lf 136904835899561) (lf 136904835899561)) (lf 3359063) (lf 138546787024924))) (node (node (node (lf 5301985295) (lf 8265123225404600696878) (lf 5301985295) (lf 5301985295)) (node (lf 44535523139655) (lf 945870277333106768) (lf 44535523139655) (lf 44535523139655)) (lf 16577781943) (lf 13087653934)) (node (node (lf 778267) (lf 138552290541646) (lf 778267) (lf 778267)) (node (lf 1777753) (lf 74772965195784) (lf 1777753) (lf 1777753)) (lf 2056439) (lf 11274616848)) (node (node (lf 1433647) (lf 122604674187272) (lf 1433647) (lf 1433647)) (node (lf 106994141370981130044981282) (lf 7969876236634862157862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419) (lf 1080959575597105176)) (node (node (lf 68723839311931) (lf 12819300412) (lf 68723839311931) (lf 68723839311931)) (node (lf 1639378441600868458) (lf 107758314094652) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408225) (lf 15033171996)))) (node (node (node (node (lf 155659) (lf 981877083783725096) (lf 155659) (lf 155659)) (node (lf 140750441922720) (lf 122608834625596) (lf 140750441922720) (lf 140750441922720)) (node (lf 132507192074449) (lf 1098986069003305028) (lf 132507192074449) (lf 132507192074449)) (lf 3277173)) (node (node (lf 1220629) (lf 16107044916) (lf 1220629) (lf 1220629)) (node (lf 131956429430990) (lf 122610042765400) (lf 131956429430990) (lf 131956429430990)) (lf 9187586568371679461560) (lf 1080971125435793466)) (node (node (lf 2214797329) (lf 9150593980134220103758) (lf 2214797329) (lf 2214797329)) (node (lf 104576584825608357357961242) (lf 81367887331348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050873) (lf 963870381587218448)) (node (node (lf 92487031319405306755432466) (lf 81371108990996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443547845) (lf 1044950569250865194) (lf 16443547845) (lf 16443547845)) (lf 3178821) (lf 1117005965339246616))) (node (node (node (lf 4765048839) (lf 819750793317351470) (lf 4765048839) (lf 4765048839)) (node (lf 1630279) (lf 122608700588100) (lf 1630279) (lf 1630279)) (lf 16443662547) (lf 3506559)) (node (node (lf 13745439023113) (lf 8855446061760190873654) (lf 13745439023113) (lf 13745439023113)) (node (lf 16443449555) (lf 828743704423596040) (lf 16443449555) (lf 16443449555)) (lf 9298289549712696230074) (lf 1135030264486920288)) (node (node (lf 100617059377319) (lf 9298276029010826690656) (lf 100617059377319) (lf 100617059377319)) (node (lf 778331) (lf 909808493555843092) (lf 778331) (lf 778331)) (lf 3318163) (lf 16107044880)) (node (node (lf 11437512784544503578646) (lf 972868785353195558) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1908841) (lf 1044932977064902706) (lf 1908841) (lf 1908841)) (lf 3359055) (lf 864786790262095900))) (node (node (node (lf 11275411590) (lf 9297996778346138517550) (lf 11275411590) (lf 11275411590)) (node (lf 12175256455500754599946) (lf 936859779543466058) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712114405) (lf 1597468)) (node (node (lf 14698373275) (lf 136352327729216) (lf 14698373275) (lf 14698373275)) (node (lf 48934106488855) (lf 7231925392399170682888) (lf 48934106488855) (lf 48934106488855)) (lf 1056891) (lf 102258473926672)) (node (node (lf 15637749927) (lf 891787499385962504) (lf 15637749927) (lf 15637749927)) (node (lf 1013431976446263456) (lf 801731997163995174) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522845) (lf 105557411463192)) (node (node (lf 136352328261800) (lf 14966030378) (lf 136352328261800) (lf 136352328261800)) (node (lf 1117020816129425576) (lf 114361558073424) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211609) (lf 1135007169977434140))) (node (node (node (lf 113261375774854) (lf 9150593962542034059310) (lf 113261375774854) (lf 113261375774854)) (node (lf 100949364644900102929432590) (lf 114355585384528) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528306077785) (lf 1597492)) (node (node (lf 1319063) (lf 136353804124246) (lf 1319063) (lf 1319063)) (node (lf 66526963769369) (lf 909801898767892488) (lf 66526963769369) (lf 66526963769369)) (lf 2023647) (lf 819750793317302288)) (node (node (lf 130854635823246) (lf 1004393986301149204) (lf 130854635823246) (lf 130854635823246)) (node (lf 1876163) (lf 972868786225610790) (lf 1876163) (lf 1876163)) (lf 3424565) (lf 12214255640)) (node (node (lf 35738221977629) (lf 108863999959110) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584211023) (lf 114356457701436) (lf 7584211023) (lf 7584211023)) (lf 3539297) (lf 1008919572671741980)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (node (lf 614467) (lf 127558314950716) (lf 614467) (lf 614467)) (lf 132507124957392) (lf 3424633)) (node (node (lf 10182728842672787832836) (lf 1080977167783411764) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12470404365078690807826) (lf 1098997064119607384) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8389615707) (lf 13826023502)) (node (node (lf 6509830161) (lf 8265123247394833252438) (lf 6509830161) (lf 6509830161)) (node (lf 1126021967331803290) (lf 882806691967041556) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249018097) (lf 1135007169977434128)) (node (node (lf 133053390700723) (lf 1004400584578973734) (lf 133053390700723) (lf 133053390700723)) (node (lf 7449944167) (lf 101167015624754) (lf 7449944167) (lf 7449944167)) (lf 3293509) (lf 1135026961187029016))) (node (node (node (lf 11208417415) (lf 1008901980485484590) (lf 11208417415) (lf 11208417415)) (node (lf 12027736546106338197510) (lf 122608700719172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16309182643) (lf 13086654488)) (node (node (lf 10330573015638421454868) (lf 123157785346106) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16443400341) (lf 9002677715489687502856) (lf 16443400341) (lf 16443400341)) (lf 68727329366077) (lf 100059182202896)) (node (node (lf 819750800968704134) (lf 127558314950719) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1827035) (lf 1044916484390223892) (lf 1827035) (lf 1827035)) (lf 3326217) (lf 1135020364117164048)) (node (node (lf 135802102669479) (lf 1044957720237375526) (lf 135802102669479) (lf 135802102669479)) (node (lf 108807751488355205487820840) (lf 111063023042620) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244369) (lf 1135002771930857500))) (node (node (node (lf 2885804043) (lf 113261375242286) (lf 2885804043) (lf 2885804043)) (node (lf 14698537163) (lf 1004421477716131914) (lf 14698537163) (lf 14698537163)) (lf 8121147479) (lf 131954482479132)) (node (node (lf 10478020867438799962132) (lf 9150593972437638709312) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103367511432038939215052822) (lf 101164197052424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007711) (lf 119852807454736)) (node (node (lf 12416524425) (lf 1004417075240370184) (lf 12416524425) (lf 12416524425)) (node (lf 843877) (lf 801732000385220646) (lf 843877) (lf 843877)) (lf 3490079) (lf 136347495137304)) (node (node (lf 94905178124558541550600218) (lf 134148203995178) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742795) (lf 1044953873154637912) (lf 7315742795) (lf 7315742795)) (lf 3440987) (lf 1116994970222805020))) (node (node (node (lf 5436088337) (lf 9298276001523035996206) (lf 5436088337) (lf 5436088337)) (node (lf 8781650092566125297806) (lf 114356457824336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710259417176) (lf 138551552344116)) (node (node (lf 1269911) (lf 131956428636256) (lf 1269911) (lf 1269911)) (node (lf 15101272279) (lf 945830695786921992) (lf 15101272279) (lf 15101272279)) (lf 1827007) (lf 1080959575597105168)) (node (node (lf 7583686697) (lf 122607895740436) (lf 7583686697) (lf 7583686697)) (node (lf 1925315) (lf 9003056034351061729318) (lf 1925315) (lf 1925315)) (lf 3506487) (lf 1135009369000722456)) (node (node (lf 532543) (lf 122609640865874) (lf 532543) (lf 532543)) (node (lf 16175194319) (lf 1044953867785797692) (lf 16175194319) (lf 16175194319)) (lf 3342691) (lf 1080987063388209180)))) (node (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (node (lf 1663171) (lf 891820484734795844) (lf 1663171) (lf 1663171)) (lf 1990771) (lf 3187075)) (node (node (lf 3691192343) (lf 1080987063388209204) (lf 3691192343) (lf 3691192343)) (node (lf 14698602707) (lf 134155384815708) (lf 14698602707) (lf 14698602707)) (lf 16980599019) (lf 16107724912)) (node (node (lf 319523) (lf 9298167937122211463254) (lf 319523) (lf 319523)) (node (lf 68725718605853) (lf 945857086750343188) (lf 68725718605853) (lf 68725718605853)) (lf 17248952513) (lf 12885426192)) (node (node (lf 64325524299827) (lf 1004410480183771174) (lf 64325524299827) (lf 64325524299827)) (node (lf 6912794663) (lf 936846584397135922) (lf 6912794663) (lf 6912794663)) (lf 3227975) (lf 1117024657037197336))) (node (node (node (lf 13745036271623) (lf 100067235512366) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035945575865442498) (lf 1004421477447696454) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13724936103172250681444) (lf 117660831105048)) (node (node (lf 1269787) (lf 8855446063959214129210) (lf 1269787) (lf 1269787)) (node (lf 16443285653) (lf 747672308961034248) (lf 16443285653) (lf 16443285653)) (lf 114852675792889672658288700) (lf 117653515730960)) (node (node (lf 1035927981531652230) (lf 74773166374920) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53332555800657) (lf 9002920916466635718676) (lf 53332555800657) (lf 53332555800657)) (lf 3326229) (lf 1135026961187029008)) (node (node (lf 9076653868811560468630) (lf 1099000915765919782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136905372803303) (lf 12348784700) (lf 136905372803303) (lf 136905372803303)) (lf 3162451) (lf 426012))) (node (node (node (lf 3154255887) (lf 136351119769646) (lf 3154255887) (lf 3154255887)) (node (lf 1663173) (lf 1044957722653294666) (lf 1663173) (lf 1663173)) (lf 16712130743) (lf 13087604776)) (node (node (lf 10478164998020239958036) (lf 119860592590926) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8191327264458147414166) (lf 101164197314568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105591) (lf 138546786828304)) (node (node (lf 1044936279962468488) (lf 122604674056200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 942183) (lf 1044936279760633894) (lf 942183) (lf 942183)) (lf 3162411) (lf 837765192095219736)) (node (node (lf 1126004372998078618) (lf 1004418177570586674) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 137454927306954) (lf 134152767570012) (lf 137454927306954) (lf 137454927306954)) (lf 3277149) (lf 1135012667535654940))) (node (node (node (lf 5570453523) (lf 927843783054671924) (lf 5570453523) (lf 5570453523)) (node (lf 53331750412305) (lf 1004421478253002834) (lf 53331750412305) (lf 53331750412305)) (lf 141303956283625) (lf 1008913531129298998)) (node (node (lf 1826967) (lf 138554572243056) (lf 1826967) (lf 1826967)) (node (lf 136354476007638) (lf 1044909887589253128) (lf 136354476007638) (lf 136354476007638)) (lf 8658067553) (lf 102258474123280)) (node (node (lf 4362412049) (lf 1004411578487455764) (lf 4362412049) (lf 4362412049)) (node (lf 7315726437) (lf 114361557975082) (lf 7315726437) (lf 7315726437)) (lf 3522875) (lf 1116998268757737496)) (node (node (lf 1581247) (lf 14966784092) (lf 1581247) (lf 1581247)) (node (lf 16040714415) (lf 127550597431356) (lf 16040714415) (lf 16040714415)) (lf 3178861) (lf 783718697629237288))))) (node (node (node (node (node (lf 286725) (lf 9297942731852075089960) (lf 286725) (lf 286725)) (node (lf 11806492703664705601568) (lf 134155385372788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584194665) (lf 972885278900027460) (lf 7584194665) (lf 7584194665)) (lf 3285391)) (node (node (lf 12013756563) (lf 13825065012) (lf 12013756563) (lf 12013756563)) (node (lf 15101206735) (lf 122609640243282) (lf 15101206735) (lf 15101206735)) (lf 136904835801273) (lf 927848738104918074)) (node (node (lf 2214830097) (lf 9150548944137946316878) (lf 2214830097) (lf 2214830097)) (node (lf 51133398212635) (lf 8560036929110215540756) (lf 51133398212635) (lf 51133398212635)) (lf 8657969249) (lf 138546787024912)) (node (node (lf 1466419) (lf 122605479362580) (lf 1466419) (lf 1466419)) (node (lf 16443580645) (lf 107758314094634) (lf 16443580645) (lf 16443580645)) (lf 3506497) (lf 16107044888))) (node (node (node (lf 4764803079) (lf 138549740404776) (lf 4764803079) (lf 4764803079)) (node (lf 1459221259480481796) (lf 945863680263340100) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7718199347) (lf 3359103)) (node (node (lf 12282159239) (lf 131953610063926) (lf 12282159239) (lf 12282159239)) (node (lf 133605092909203) (lf 134148204101727) (lf 133605092909203) (lf 133605092909203)) (lf 16846250203) (lf 1117012567442522202)) (node (node (lf 1368103) (lf 9298276025712291807322) (lf 1368103) (lf 1368103)) (node (lf 1567320846489067548) (lf 1098979474081218580) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3252619) (lf 14362001424)) (node (node (lf 1499191) (lf 1004417077253636134) (lf 1499191) (lf 1499191)) (node (lf 16040911015) (lf 8560172053591711318066) (lf 16040911015) (lf 16040911015)) (lf 3244363) (lf 95661001654300))) (node (node (node (lf 9740061023700435124228) (lf 8264979110216524578862) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1663051) (lf 122608834936902) (lf 1663051) (lf 1663051)) (lf 16980549875) (lf 13086654492)) (node (node (lf 6107389979) (lf 119859653066816) (lf 6107389979) (lf 6107389979)) (node (lf 1761367) (lf 1044909887320309768) (lf 1761367) (lf 1761367)) (lf 17181942010) (lf 95660598853648)) (node (node (lf 7046766601) (lf 122604673794056) (lf 7046766601) (lf 7046766601)) (node (lf 106390194929471083827036192) (lf 9003056024455457079316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3391773) (lf 1135039055815114768)) (node (node (lf 105565532897448) (lf 111057050353706) (lf 105565532897448) (lf 105565532897448)) (node (lf 136905372803241) (lf 972886383511928902) (lf 136905372803241) (lf 136905372803241)) (lf 3424599) (lf 837769590141796380))) (node (node (node (lf 11745222791) (lf 8855419035764380090414) (lf 11745222791) (lf 11745222791)) (node (lf 61028197556295) (lf 1004418179583852624) (lf 61028197556295) (lf 61028197556295)) (lf 16577650871) (lf 1008913530592428078)) (node (node (lf 778263) (lf 119861129461846) (lf 778263) (lf 778263)) (node (lf 66526963769431) (lf 1044909887320457224) (lf 66526963769431) (lf 66526963769431)) (lf 2056431) (lf 1116985074618007568)) (node (node (lf 3154468903) (lf 1098953083654496264) (lf 3154468903) (lf 3154468903)) (node (lf 1892581) (lf 882796792604295206) (lf 1892581) (lf 1892581)) (lf 3309875) (lf 1116988373152940056)) (node (node (lf 33539064504349) (lf 14966784060) (lf 33539064504349) (lf 33539064504349)) (node (lf 1639378441399517284) (lf 108857825738812) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440993) (lf 16107044892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080956277062271016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1153027620231119008) (lf 118753631862844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141303419314385) (lf 127550597431388) (lf 141303419314385) (lf 141303419314385)) (lf 3309941)) (node (node (lf 15944596496403) (lf 16643981364) (lf 15944596496403) (lf 15944596496403)) (node (lf 1728595) (lf 1044953867785855064) (lf 1728595) (lf 1728595)) (lf 9445854497302006923448) (lf 1116999922454822970)) (node (node (lf 4362346521) (lf 9298167932724164952142) (lf 4362346521) (lf 4362346521)) (node (lf 1126021967331868874) (lf 1098959680723828756) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249050865) (lf 1008906378532012048)) (node (node (lf 133602945163411) (lf 122605479493652) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007269) (lf 118753430536234) (lf 2007269) (lf 2007269)) (lf 3195205) (lf 1080981565829988376))) (node (node (node (lf 11208302727) (lf 837765192095268910) (lf 11208302727) (lf 11208302727)) (node (lf 47834057990151) (lf 1044942872669577284) (lf 47834057990151) (lf 47834057990151)) (lf 16443662515) (lf 13086457872)) (node (node (lf 18143619751945) (lf 9298239977124063477814) (lf 18143619751945) (lf 18143619751945)) (node (lf 14564352149) (lf 666607515668217864) (lf 14564352149) (lf 14564352149)) (lf 2072701) (lf 1879244816)) (node (node (lf 96218610196615) (lf 122606687084582) (lf 96218610196615) (lf 96218610196615)) (node (lf 778327) (lf 936830091722719252) (lf 778327) (lf 778327)) (lf 3326211) (lf 16643981328)) (node (node (lf 11437512784544503480342) (lf 1004421475300212774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 62129454243881) (lf 1044932977333436466) (lf 62129454243881) (lf 62129454243881)) (lf 3490127) (lf 11677319196))) (node (node (node (lf 1122438) (lf 105564793733166) (lf 1122438) (lf 1122438)) (node (lf 12175328513094792527882) (lf 1004417079669555274) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980549861) (lf 113262784528412)) (node (node (lf 51129237069845) (lf 138551351017536) (lf 51129237069845) (lf 51129237069845)) (node (lf 65426781003847) (lf 801715506637062152) (lf 65426781003847) (lf 65426781003847)) (lf 1056887) (lf 105557411463184)) (node (node (lf 101716168335497) (lf 1004411577682149384) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153045214564909216) (lf 7231925408891845099558) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359007) (lf 229400)) (node (node (lf 33539064487979) (lf 127558314950698) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117024664621465768) (lf 1098992670636671056) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3277145) (lf 864793387331960860))) (node (node (node (lf 1140973577) (lf 9298167915131978907694) (lf 1140973577) (lf 1140973577)) (node (lf 114912858300615) (lf 122609505894480) (lf 114912858300615) (lf 114912858300615)) (lf 13872528070710259515496) (lf 113262784528436)) (node (node (lf 1319055) (lf 123159932829786) (lf 1319055) (lf 1319055)) (node (lf 1549304248956297302) (lf 9002920909869565952008) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 2023615) (lf 837765192095219728)) (node (node (lf 1071961176664227982) (lf 81370236141588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990887) (lf 1044926379995136038) (lf 1990887) (lf 1990887)) (lf 3359031) (lf 1135007169977434136)) (node (node (lf 68723839311925) (lf 122608835559494) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449731119) (lf 1098992666072973372) (lf 7449731119) (lf 7449731119)) (lf 3162467) (lf 1080977167783411740)))) (node (node (node (node (lf 13020315782) (lf 8855274917277769089064) (lf 13020315782) (lf 13020315782)) (node (lf 680003) (lf 7248535612) (lf 680003) (lf 680003)) (lf 140753663541456) (lf 3449251)) (node (node (lf 10182836929063844724740) (lf 1008923970718318644) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12470512451469747699730) (lf 127558314950748) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8389615675) (lf 14362894422)) (node (node (lf 6510092321) (lf 8855419057754612645974) (lf 6510092321) (lf 6510092321)) (node (lf 9224371956382669815962) (lf 891813891221798932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018081) (lf 12482723856)) (node (node (lf 133053122240658) (lf 122607895887910) (lf 133053122240658) (lf 133053122240658)) (node (lf 7986815079) (lf 972878686527881266) (lf 7986815079) (lf 7986815079)) (lf 3342661) (lf 1080987063388209176))) (node (node (node (lf 13356032135) (lf 1080959575597154350) (lf 13356032135) (lf 13356032135)) (node (lf 12027736550504384708614) (lf 1098986069003329604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9224480056519836713138) (lf 107214866432024)) (node (node (lf 10330573011789929414664) (lf 131953878499386) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443449541) (lf 747672307753074696) (lf 16443449541) (lf 16443449541)) (lf 68727329235005) (lf 102258473893904)) (node (node (lf 1035927981531660455) (lf 666607518017028104) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1827031) (lf 81371108704276) (lf 1827031) (lf 1827031)) (lf 3178773) (lf 1008923970718318608)) (node (node (lf 9076653869361651925158) (lf 91266713640998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13282160193960349040680) (lf 114361557975100) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260753) (lf 100059182432284))) (node (node (node (lf 5033385995) (lf 117659421818926) (lf 5033385995) (lf 5033385995)) (node (lf 15772278987) (lf 111057050501194) (lf 15772278987) (lf 15772278987)) (lf 8121147447) (lf 136352529055772)) (node (node (lf 10478164982626875818004) (lf 9150666030031676768320) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 119311441748167) (lf 909828288926007304) (lf 119311441748167) (lf 119311441748167)) (lf 974943) (lf 123151744991248)) (node (node (lf 15637881001) (lf 945830694914506760) (lf 15637881001) (lf 15637881001)) (node (lf 876645) (lf 101166210318374) (lf 876645) (lf 876645)) (lf 3522847) (lf 138546786828312)) (node (node (lf 138001260109979) (lf 122607895986226) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742763) (lf 118759604715608) (lf 7315742763) (lf 7315742763)) (lf 3539291) (lf 1135009369000722460))) (node (node (node (lf 1204243) (lf 12214255668) (lf 1204243) (lf 1204243)) (node (lf 8781650092016033906830) (lf 122609506025552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872528070710125199448) (lf 878304194132918326)) (node (node (lf 1269903) (lf 136354475212896) (lf 1269903) (lf 1269903)) (node (lf 16711885015) (lf 9002956938666584981512) (lf 16711885015) (lf 16711885015)) (lf 9445859000902036996286) (lf 1116988373152940048)) (node (node (lf 4362461201) (lf 122605479100436) (lf 4362461201) (lf 4362461201)) (node (lf 1990851) (lf 882803388063301674) (lf 1990851) (lf 1990851)) (lf 3359035) (lf 12885426200)) (node (node (lf 516155) (lf 118760075100248) (lf 516155) (lf 516155)) (node (lf 16175194287) (lf 118754504278076) (lf 16175194287) (lf 16175194287)) (lf 3178857) (lf 1117015860944044060)))) (node (node (node (node (lf 1105927) (lf 119858042454056) (lf 1105927) (lf 1105927)) (node (lf 1728707) (lf 1004411581708681284) (lf 1728707) (lf 1728707)) (lf 7852679251) (lf 3219847)) (node (node (lf 5838675991) (lf 1135039055815114804) (lf 5838675991) (lf 5838675991)) (node (lf 16309215443) (lf 127550597431391) (lf 16309215443) (lf 16309215443)) (lf 16980599003) (lf 16644595832)) (node (node (lf 352291) (lf 9150666042126304673878) (lf 352291) (lf 352291)) (node (lf 68725987057693) (lf 972878684514615316) (lf 68725987057693) (lf 68725987057693)) (lf 17248821441) (lf 1008911876090232848)) (node (node (lf 64324987412501) (lf 1004411579695415334) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040927463) (lf 97862709379122) (lf 16040927463) (lf 16040927463)) (lf 3260743) (lf 1135043453861691416))) (node (node (node (lf 22541666164743) (lf 8264961095818015064110) (lf 22541666164743) (lf 22541666164743)) (node (lf 963883583311200390) (lf 108858027245638) (lf 963883583311200390) (lf 963883583311200390)) (lf 13724918087124272316468) (lf 119859854393368)) (node (node (lf 1946378251) (lf 9298239979323086733370) (lf 1946378251) (lf 1946378251)) (node (lf 134154915823812) (lf 7231871349203642138632) (lf 134154915823812) (lf 134154915823812)) (lf 114852675792889672121417788) (lf 123151744958480)) (node (node (lf 1384489) (lf 1004400582565707784) (lf 1384489) (lf 1384489)) (node (lf 70925010313305) (lf 9002947938064399990804) (lf 70925010313305) (lf 70925010313305)) (lf 3375385) (lf 1080987063388209168)) (node (node (lf 106115288719529) (lf 14966784042) (lf 106115288719529) (lf 106115288719529)) (node (lf 132506789404841) (lf 127555697705020) (lf 132506789404841) (lf 132506789404841)) (lf 3195219) (lf 119852807651356))) (node (node (node (lf 5301739535) (lf 138550143057966) (lf 5301739535) (lf 5301739535)) (node (lf 1712325) (lf 111057922941002) (lf 1712325) (lf 1712325)) (lf 16577880279) (lf 1008913530189774888)) (node (node (lf 270359) (lf 123159127523406) (lf 270359) (lf 270359)) (node (lf 9076798002144061571222) (lf 1044936277747367944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105583) (lf 92362466721808)) (node (node (lf 10994736881380318601250) (lf 1044909887320743944) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 843843) (lf 936839987327369254) (lf 843843) (lf 843843)) (lf 3309867) (lf 864786790262095896)) (node (node (lf 137451705688218) (lf 122607492628530) (lf 137451705688218) (lf 137451705688218)) (node (lf 13429788193594314408036) (lf 134152767570028) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293533) (lf 13825064988))) (node (node (node (lf 10134659219) (lf 1080966172666970164) (lf 10134659219) (lf 10134659219)) (node (lf 62127843434513) (lf 122609640112210) (lf 62127843434513) (lf 62127843434513)) (lf 136905641238745) (lf 1080971125167358006)) (node (node (lf 1826959) (lf 138555109113976) (lf 1826959) (lf 1826959)) (node (lf 1794139) (lf 9003056017858387312648) (lf 1794139) (lf 1794139)) (lf 8658067521) (lf 105557411659792)) (node (node (lf 7583834153) (lf 909808494965243924) (lf 7583834153) (lf 7583834153)) (node (lf 7047258181) (lf 118759604551722) (lf 7047258181) (lf 7047258181)) (lf 3350935) (lf 13825064984)) (node (node (lf 1564859) (lf 127555697705055) (lf 1564859) (lf 1564859)) (node (lf 8855513644349823500462) (lf 7969903274725300846660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245) (lf 6715398561528040243240))))))
set_option maxRecDepth 524288 in
private def p16918 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x81a10bc217052d08ce10982328473084c11c4293842e0a4a14dc21705350a5610b829486170cb4185426b866209aa2a9c58b0aa516262c585888afb162c2be40e98bd603a22a5c5eb0a9515fe2f585ae8a8717ac2a1400f8afe003a29ac57f0a6914ae2f0852a8bbf17842ef45b98bc216e22b6c6170ad9171e30b85c68c0f188c31045798c4615e22b5c6230ad517c631485f08a5f18a429745c58c5217122d6c6290b5915de31485768adf18a42b745f58c0e18322eec6070bb9173e30385ce8bb718442ed45b58c2216d22d3c6110b4d173630f85cc8b67187c2d945578c3a155a290c61d0a4116f630e85bc89b318b426c45f38c5613622f8c62709b10d962f983648bdf17c41b245578bde0d922aac5f506c903a62aa80e88aa7155c074454f8aa603a2297c54f01d1003e297800e8a5714ac00745218a42003a2a3c10b06560d142f286230a8e030406c8621092e12f42f186290aee067c0e9c1f703a507560fb81d4861b0cb418642d3865e0b4a16ac32f05a909b6198826c849b08541264251842a0942125c21504950a6610b829886870cac1a14c83822e320a64cc14b0099083e08c820e98b7045462d4c6d87b231b2629c43518a530be1088c2e818f07dc0634237842608da5e3c335178d106e101841a82d7080c0b54277867209da187c335061d096610e825884e70ce41394271867209c20dbc201036d06ee10081ba837b08040de4c9783fe076a0ecc1ff03b10aa610f82a88487086c12142e3866e0b8a170c33705c10b7e19b82de837308040dc424584360912120c21b048108f610d823c847f086c11f42db866e0b6a16ec33705b9082e0fe820a841307f41044317866a0c5a189c33506250c4619a8310862b0cd418a434d86660d321a5c33306950d461998350990f086c6434c95871e049261ac2011869324e05a8c918bce150630b8540991f00741154c8d86de11422b9c6170ae5322e1fb841299130d9c092460f887e08ac2ca860e8a7714ec3074c87806e0eac1224c8580ce005a641c32b0a160d0a640c10b0bda03642a6c58b0a990d1e195834698ff0e8c1e64c6787e60fc41bc46158bce08a630b8614812f084400e809718ce08a20eec1ff03b90136017804c8ac315fc2b043a9805e04ea1d3c3a9074e13da0c5c121031521460bd88508b33143c2cc45338bc214ca63ec21b074209020efc1ff03bd31ee0ff84a103bd31e627d843b097905be101816e87730dfc1dc43fb82d60fe61fd83f906f131de17582e911ed083e28f820e98eb0dfc1144c73829206e409e4c7185d631be42e88cd02ee1cba560cac102862bf2636c11f00b2058a2cac5e10b2931ae1c8812498d30e3c228453b8bc214ea633c5970a7b15fc29e4c658a26131a631c51f18c304641064c5f8a26083262ec4ff040d316e195850705020d12113c2110706089a62ccc430a1a13da62bc21b06720cdc12243538a3e0d4a62ac05902c1159630e856486a70ccc08c835298a7022415441ad83f206b2628c5230b1d313e00d8226989b086c019806b0489312e00b80a3031e06e206bc32b068a035c624c5e5188f188c2a34c43893a126c1bc43ff87b60ffa619c1fd041d09d619c806b04e92f1e25182a3062517a62c384998bd617a2063c499018e074a300c1ff095216661f884f6869f0ccc1a74531886a02240cb4527833e01e404c4237873a00b411b45238c3e14c2248c3f7082d08d611a838b17a908d65e38adb07222f142918235179208541bd8bd7044e1644293860107aa30c2246c49109ba1232291c01b186508d611a821118650bfe28784c0846b30cc5e38adb071e2f641b68369188e16342c885230a4e16643008bd305fe096411a8bcb17ae12cc20283e485ff0e3c11082c505fe0e3c5ec8c470b1a148c2de809b00ee310c042829917a1311e1bd8226988b30a42c642238422088a621c41f08422f440448b9698831014611c3d507c52f1e5e3838f17b20db45eb8017080e0e445e28bd706f62eec5bf84b507ae0f842fe86010a46149c2b28591042230bc1158b1f1846020c5cb422b842208aa61fc3d707c530f625a83e4978f2dfc0178b5b17ae00c45e38399003e0e3c5ec837b07ae04745dd84b5080e050c0b383e1025230842fe4c3b844e0f9c61cc591186f18443004c3387222f122aecc330ab908d6131826f178e0e6401382348a5314a43068440986b119c05581b88b47168c619c61d0b1930c620383e2985f0e1400e822a8ba701ec04c4551821603a41a1854f0c52178a23ec0e90ba6188c2a8447988f211f427b4c278a8617ac30c4559851212161fa841688f703bc076816f09d606ea20dc3f702dd0fa623d848509ed06ce0d9803502750f961f4835707c9105620a84df0835132e613855884eb0ff413a416d840605b2264c4c909b6132a616c33904e916862f085a0985718742d14c298a461662003c00700020e6c0944c23800e00140ce8c22984f18742fb4c258c3a15722fcc00700060f5c0b045c38a52170a292c5250bf1308e0e784210319166e292859a8abf169c30885c08a5b14b42af45ab8b4618742fe4169840605a2296c52d0b55308630e8558983f13f428383de983b029405480168147029c0518016841b07f41064c1b8106065a60cc083182f10bc0cb4bfd8812102c5fe4c1582f2060c37b422584220892609c117040d) (q (ReplayFast.packedGroup 6 0x164c2fa858d0aca165c6a88935066e0ca419a8a83043e314c4f08421001e262c1578a91152e033c6a9843c819f2a946a884e909c20ccc19b82eb05da033c21d812189822472067c333066e225a007c4210a7a0e14108819f0a4e01e4220843f020a030c212818d03160c7418681eb013a17542eb85730afa154c0d7800f03a9028655283850456164c2fa85970a7a16342b282111aa224d419b83351ab22a0c10f8c5313c204842108a9712320abc4c5819f0a4e01e421f8105019e062c050831f08810286199833706520cd419c89151216028416980610a9f171c2a749199aa21384199833709da0cd454884891a3e347448c4d1f86660cdc19a82eb1a3d356654b8aa5070a08ac2c985f5051e107c550838504420ccc19b84b3087a350c15f4d578b46089a6aac03118ad33c61ea8301049521a619b833919e114a6294859285a305e443442cf85a20b3c134826709b1018e00f823e80c3018403185208b0717d421e44bb8b0612ea6a9c4b31541354654b879106660cd43a8479b866e0cd46a3479189d21384263453b8a7611023a8c7510f361e4418f87948f370c6c18e879a9a9f0bf45484d4d89160bf248bc2f10b9b17342c7490186660cdc19a8339122a245c13d89009a9702141544d498106026a6a3c21f18a535160d3818a8b130edc2c480469a8711a417e4cf1806208fa3a9c3831a611096212849703191d463a88cf10ea5350628a848e9a7f33041db4d1b828e348239ccd1b0e7134f601681288af315e40e94d3b893e0c3a69cc1b10275130e25084c282570e6c0954d378362065a679c46719e534d62828207005211c230dc00d031916260bd81288053162430d400f823a0154014800e9a670c0414c4d2f9a5e18141f34d31845630e41f14d2f8b2a30ba0c2c167030934b61cc83b69a570df41cc8405076e316c1f14c6d82f6060c427475f82f6060c3af4c51803608ac62880468aab0f642aa8c6c9a5314d4024455d8aba08aa693c09f19d2349661380b49a47009c0244d21880e0eda127c3d9049d32960a481248aeb32942ba4d1f85da24522cfc5c30b3d347617489229a370bac17687368e731ce436182e90e81346623687889a2f0eac01b813c9a2b0e641184d1380b20f641284d11986e0f9a440c88502ee20da3e2c1e311011eee3dd87b903ca1f12687c46d111d34361cc83b89a17109c03e821685a70bac16941f783ee125c2f84d099a12220c0f2887a9a1307a40f788b09a0f341c68488df04fe1caa684c28104f61c92683c72d11c209f447a4d058f7a22440f5887a854f0dbc12082a705c510ce28a83c7082510c62198430897f125c25f4d0389ba0b82135c06504d5340626e84eb082512f618c849509fa042c64e81f30979158627e856099ff030467ec49703a533e60e28cf899f70c7c06d42d3813e11541694cf98a3230ca67bc0bd062906be04e8457035d33d63c28c7711d133ce05582e299e30c643ab4cef822202e2676cceb11da0bb43c04ceb85ce0ba43c44ce988aa11c262ec09d0a0604441768c5c99cf05441e64ce5821e16be0f785ae922314742ac47338e6624a43a2827d12211cce399828104fe2432399c74104f61cca22cc0a108b10f46397827d11c50f3e1e7836707a1152614e82de816703040fb810701aa15242a285410a5e01bc059412b804a04aa66bc3fd19ad338e049810501b133860c480c699bf06240e94cdd81560b822b0c343097b158425e4cdb990a05ba66accd5053a13941894cd9843e08741884cd780d605ba22cc4590359335614e8c1d05bd334e008809a99a3095426d84df062a333e07b8c2c998f06fc61984dd09be331a666c5410a9d332e1bf822a8a8f0c7c2a34cc981ee0c52662c12d02d605a42758cc4998f04b40b78cc581f606ea661c3ab006e090a30fc06b0c3d3306292858e997f00ec09383ad02b932ae0ff8caa997b15841a14cbb819a077265cc54b0b0d124628d8490996f0e2c0ab812498eb326c10680eb01de31d265ac4e702d932ce077820c996317142f18346995f0e2c1e64cad89ba139426343ef88be13da135c3ef04d532ae25281dd086310c427b4ca98a3a0832653c587194b12641a34ca38062013a254c4a903bd32860b680f718f5327e0838c9d0c4b07ac3124c9d863e13f41a24c9b89b6137c0ef80f702d931d60b684e703bd0756060849703a914c629883168b07181c2c14c73825a06ec07d841a98bb0d1c64880b898b714942ff4c5580ca09b2627c4ab062d18ae29882e28c4b030418f810b0c55064625280c903220772298c53103b915362a68624989700bc09c4c3b874604e2316c10b0c59304e12a80cd09560c52316cc5b0c57312406d46298bd20d12313c3870799188e2a185868c430fdc0b6461f87fa05b230ec5c30b25158630385e4841f07f410745558ac2155230bc38b0249136607484d88c230fdc0b54089811210d40cc460d98e604e2100c2011895154619585508bd7084461d43fb84060fea06bc10b01ad178600d8c748b3312742cc41db8406076a2d7c1f518b9162e1088c4e88f70f6462a40f181e211ea293c01d0a4d057e08f815e82c7047c0b14161823e0582129c21504a50d1619583448463084c11841af83f206ba095c11d025504a608e8128849f085412741ab83f206aa0d4c1f903510636090818c852f07d4609420783ea) (ReplayFast.packedGroup 6 0x17146aa812107360e6401085c50316267c02582af03422832025c14b192900860a3839307360e64435839b073214ec01083ad024205240588758807f00440cb402389123462010c3ad02420e641cd804b055e149c165801b03160ea41cb835506ba0d6c194819f045616342cb85910b7a14f429a8c3700aa1e6c2ea802100f6085c04a82990186008c1d783e3087900861cd839900960abc0c5819f00aa1e6c2ea85270596006c1aa822b0b1a16f41ae8091053202bc1cc839b0a4e0b2c02582af031606840488021075202b4194839706ba006c1aa822b0b1a16f40cf80550f36175410b82d50b92154c2e3858f0a4a0e541af8361018a0c2429085f3007e11ac21e84030775015619b83390c15008600d8355045616341af83610042148402a89c080970e641cd83230a4e0b2c00d83a9072e0d541ae835f06c20cdc194833905760c1c156822b03aa17542c6807b0b7a085c14c8303009602bc05682d50b92154c010852100aa1362025c39b07320c8c15685d503aa0d742eb82bb060e01ec29382cb00360d54115858d0b7a0a6418182170b2e14d429e848307520e5c1998329012a0c6c01183b10f31008e0258049020e008c010854f05a9149e1cc839b0a760e4c2aa839907360e320c5c39b0732175c0c582cb072615541c6c1ab133d00ae06984b7005506ae0a48c6a8317175c1cc839b071a0c8c0c582af09060e641cd838d047e0c8a026c99f02aa01320c5c5d3003a0e641cd85d7072e0e541aa835d07260cdc19c860f08d60ec4293801d0456164c2fa84410c1e0ea419b83290672321c0a4857d0be615cc0c589db035606c4404418b803a08ac2c6856500f2062c0d780968afb052419a849510190ea619b83391262321c497438d87320e6c1c682af05ca15f20a7c869133e053c0178d38871b175c1cc839b06aa0d741c98337066a0e342ea821f18a60ad4158842d060e0b2c154801d00ee0044115809718ae1634058899f129e276c2b283a8871b21141c685d707320e6c1c98125029221ae2aa899e875335141d44867941a321c4cc4845851e0b941d682c10c470234090460b93b6321c4ca45d787360e6429d45d5866e0ce44d58c871475174e1d681208b8b0cdc19c894f190e24ea2bec43907320e6c27084ed075a122468783228aab0cdc19c823c8a770cdc19c89ef190e265a293c23d133d0ea60a783a8860b29ac1828a3c883b0c041824341866a0ce412c42d186722a1c5338a511476101413288e0824313a427084c70a4e003c27884e901fe138419980f9066a0b4420e841302da077c1a0853b071e04846528555153626e450c89d313c6059c0e788450632211a2aac0f909d2077c07f84f102da15544ef8a13139a26c420381cf02ce21222aac0ff09e205b41998335097226644e08167080e219c18c886a8a772aa454e84b91435107650189fd0972279a1a0c341096612dc50c4341953612d450942d18a4e003c27884e909c203cc07c841305a20d0454d8407041a284c0ef88d9117e078444f42d189e203fc27080f3066a2494106816d05a2234a1a0c337066a0d04203840b087a29dc12d8a1913a6298429d811f042a087c62982b30522278c51a841d039e0dfc2aa434186660d022b5c0b50c46081a1a0c3410ff114ee5308301150d109621287f88a4f261c4c7800f09e213a407f84e101e625dc263816d0826083425c840711b221cc0bb8746877333041dc44d9938a321c4c9443f8ad6069221ec33706720e6c1cc830c884b24941a0c31b12550cfe1eb8c30864f0e6c012814502510c1e19b833907360e644b68c8712f90c1619a833904ca2372165c33706720e6c1cc8269933a321c50f426786660cdc19483350672238c47b88f111da09a41338341067e0c1c18282cd05961362191c337067226bc6438a3c861b26e46438a46855f0cdc19c89bd190e292a148c337066a352a11fc333066e0bf20eac33706720e6c1cc89b1190e29020ccc01f066e0ce411f4121885e020c0cc40cf8b2230dc2c985dd019e0c8c190810509620b3a067c111183e0b3a050c333066e23a413d88ea801f2a5c0508591186e003c5188a15139e2a8425c83d707060f9a050c00f1462088c1c18aa0801f003c6a884f109c20ac415b82bd152e2a0c548898b016225844348a430592097412f8a5d082229cc18089008057107c29d85d2801f2a9427484e1066a003c518802b15222a5c1558a8304ba297455084c1060212cc479402b801e28c455284e909c20ccc19b80a104be00aa050c4ed09c20b942448d51066631da015ca9714e62a84260833d09662472007caa5070a003c00e898b01422a441578a83083e280401584691542285425a89cf087a0f5c688860a8143003c27084ed05ca1224500802b8036258427080f302aa08340e6400f954a0e1411585930bea003c20f802b087a033c552402b954a003c0158333066e3544234841f070a08ac2c685bd00f6085c1758d4e80572a94007841f070a08ac2c985f50056033c220402b83aa2a94007828f01420e1411585930bba163411082111aa224d427484e106660cdc194843b152e0c0c4e7830d064e041415f82e50242047c04f8455052202d429f85c50a5e0b5402a802b0a410c362348d5106660cdc1768d4e83ab2a94007841f070a08ac2c985f5087a033e6a98a96801f028455283850456))) (q (q (ReplayFast.packedGroup 6 0x2423bfcd2508e118f622b81f68c7306fc23884570d69037604980dc8c530bb428183468c1f0a2c20a40d781260bb428180d7082102ae05581bc81bb07cc06e460b99020d122f5c1c1091517a662483428bc302742808c5d19de102c2ebc5430c320ec21edc31f03e20f6a06bc0e301ad175604e82a6852f142c31482968aeb04442ba45d383da10722bac1af05da15d22e4c2ed1199171e66680b48b8b12e425a8bdc8b430a7417e439d873a08e22cac2ed0a06162605c8c2708e115f62fb8c21017506ee039872c81bf02ac0dd40bb873a34f205bc0bb01be02da295c0e301b102fe05f852a81bb0c7c1688c4901b9155627e830880cf090403381688a9f24a43ce82e9123d10f644a870504fa2272094c39d005a10f409445478a8e2b7c0a18aba8a8f051c0a08b5c8a77202c3ac80930f4514e642c885d0ec220cc293c4b11079148e01b813889b30bb436044cb87360c9c26583b6897b081c0148474896304441768457013a140c1a385e708fb15042b98229054e02d40cf847088f713ec21d847088d7140c08882ed068d10f62ad85a1046d10d60de81c68847006c191441d822e0eea1fcc10f07f110466498346880702d407180d487f30bb41dd43db990617a414b43bb8a16329c14b43b3828e2b021d8c45708e90ebe622858a875301dc04d439796ea050457f439588762f0a003c39b076e17dc2fd8c210b2a001c115438d9a7e08aa1b9c39b076d00fe0d8803f1a710d8616680250b1a165c2c78c210a6a14942c4435f85d6349a194c3f902d908061bb820086470e0c2f5430d86fa346a185c10b19f50c260f48546860f0e0c11140d182160342031c31b00c501161738044860b0dfc64742d586fa3102099c0a7026504ae0a2812a85a707ac67f42d182163272167c11f08f50a5e285829681430a1c050402b805626d2166c37f0b150b2e1c2822a855f119c66e42a788ae06b2134c38b02b9099e477872904fa2372052c011014a0a9a124c3db04b108be0ad805284270e941204133826606ea0eac15500a5062e1cd8128829f056430b40d186360d0a067c63d06f103160848113021e1aba056c46919e9018617380608143095404bccd106a203ac077831509ce30b2048c4df09ce1302031c0c30216036a030c50319d10126199833511de1f8c18f88f2808b140c0888cb105a5008e02282b10046012412e84f109c20cdc19c83ad04be10440308a6f14fe296454d840504ca0b24482406180c213c427083ad082208b419b833905a20b2418088db0142293a030c337066a018416488e680c313c427083ad08220ccc19a8a8714ce101419e8920809301240228a8d04ba29541588a7d0602008c116825d14aa097c182405780f634ca022c3ad008a0482025c42d0551011602580490056011402b805513f5015e0588055128501160248023075a015c1bf801d0456165c29a853d0b1a00ac2708333066e13b419a83390f021e0c3bf87850c7208bc031804500c201dc03d807914fa2774675842f1a6e123a030c22f0426025403085210216030c124809112b6051c691409186520b34164893308fa0c2a022c3330f0a0ce43bf83350f060cdc3c0801d0456165c29a853d087210b41548a8d12ba01dc6758045012e0254225827d097a1e2a031c08d066e0cd418d82c1012a10b403b82a88097012c0154049856e012402bc02b00aa27aa024c0490056280c02ac38f1949012605780490056051c025894280930dfc01083ad02420074115858f0a4a3482015c3ad024226c4024802b011a0b0c0118049133a0eb402a837f0456164461b85970a7a16342de8c2b005626ac048892f0652018c4d18301052a0a641b1842304a2092c02b89b9019e025406882cf080612c41ef406380920eb44ce805506fe08ac2c88c370b1e1494010825b0682269c4dc83d306d20dcc20283df076612bc23484508093097c01589ab1362008c4d3841d009100ae01589af075a0aac4ce837f00aa0aac4ce8337066a087c629899506660ab44de819f0842053a015c06300562672031c3ad0242018c4d84091866e0cd403d80791356351c4ca406386660cdc19a806311ce23a418d87e080c70eb402a802306fe08ac2cb853d011a08841728337066a0b244d5821f18a62654162842d0552004403180d31331018e03c80950162265c49d815500a1015600e8120809b0004115402b8056012612e89a28057008c49789b1009200ac4de404985ca138427683ad087211b42448266805709744d18337066a26c415889ab05920c04473402380460df40624023809a17141d6812100320cdc19c809100920abc01183230556175429d838d190e26c405681a10055008e02482af075a048402685c509c213b417280b100450126048804918d6052429d4049809a17141d6812101220adc19180b1003226c402a85390a4631ac4cf804d0b8a0eb409080b100320cdc19c813f00c601220a7cd430c1d02460488211009a17142f0858f0a4a00840a7405580aa025406980ac829f346c062c33706720c32057c483047d024619b833904d1015603d80790122175421a8054815b0cdc19c8866809b21a40264091866e0cd403b807b05521752026c99f009a0d9c0a58124809b013402a814f0a7501366aa899f005e03f42768187009a06e40a5813a809b35540264021875a0e4c1cd83990042) (ReplayFast.packedGroup 6 0x20e206ac6b102220bb4281817901aa25dc36788ab0e4509ae01a84e706161b0c36087670efa0fd41cf878d04d631943cf426b89be1d5444784e709fa07cc18482d10ee6178c2f285ad188e082c106826b00c606fc07582470a621e4a185c30b07320e762738c64873300d41cc839d073f09e420a439d911e1fa408880dd11fd0e664ca872e86171cbc49a854f101a1722100c4eb05ca253c31d861305bd06de41a817b113900d626f803502ae082a099c6c506121ada062c5030d661b2437e870705da0c2a03ac2ed0d7500d60db84eb02ae00d409983c3018a13ac4188074836f1dec062c15709d600d40998765078613ac31880758402319a01ac39f0dea0f0c01a82e500ea1364062877707ea13ac6388831036d03160bb839d0ec101d603a872f11c21aea03ac6bb11c61cba01ac9350dea10340ab803500ea05640a6839900e62b140628aba87332d645be80c582ce213a03ac03510a20eb4378403580ea1ae401a807502ae0eb44cf80c508ea0bd45dd40758e421b0c44787130e92027427f886b0db500d637a83f5081a0f0c0ab83ad0e120f4401a807511461ed4464407580ea05dc1cc43d18dea0fd420683c302ae1e741e88035979600d45ac8b7d02ce14e2384c6f507ea0eb4440898f0d731b3c44187090d720b6c39147ad8fb605ec3d6483991b205ec429439d98e2234a109c02d073900d61fa8213006a1dfa3dac5030762230c30c84990a991bc60bb883d07b71ed448e43998f5e0e6422b883f07b621021ccc6f110720e624cfc99f03de07c4364499f8dba07b4383498f931e1cc4368810907b60e6422b870e931f263c39883db03de1b22440c721111e1b6c3a083d10ba520f608981770732115c41e44758a0a22140148474906319940bb86928ddf140c1958111080617a436e417982f21baa376c881030605ec41841798e0a05e437f4403820a024c20146c78d8e1bbc37686eb0df20624169499d91161ec441f82db10dd2666436817b1251265647d817b10b9262e3a186bf0e061c3c16d86d692ef25dc0bc83db0db125de37c81790e8d235e0bb8776836f06dc46248d387ea13ac33288d28deb1dec3b246f18212262a06ac6f10dea1b1c3758509012621ac07180d48ecb1c743b2872c90cf1bd436386ed031a1baa26cc39f09b20f0c431c3f509d6253c422886690a32334406c17710b91e76436817711a91df63be81770ecd13663af84d90ef731b44bb44d98ef6136439f477b8e3a1d960bc86f28ebf1d7c3b288d702ee21c23b2cc1510a11d7e43187448d831e743b3817b0d851ac6360875f0d7205e4358470d822e203223ac4750762115438646c18ef61b040bb87648f2f1d8c3cb817b0d7d264e35d878702f61d824c7c98f02ee1ed441a498f8e0607b436b498b83da0e62431cc150e410ba6174886290c30bb41758860930f07a43e8497d90b205dc395497790b605dc465496d8db21d1c38882db0e09219639d892102f62192476c1e71161225648981f7112912fe18f84be916723e43f282db114916560888594910b141410341a9813a06a22a7c8ff0fd20f6c46643a58a9e1e3c1d287968f1f0bb4175891a874b0b9c3c74245874a09123e9cbed080e2faa25ec7d3110a22cc0f387da8733141425e430b81820c2a186c399061900d601a88ec92c3045c3a6c10b02221d324aecb8f02ce2daa44bc387112d1e561d2823c8edf1dbc3ba8ce10f29256e04980d4842700dc109494f99da33d23ebc1e103da07bc3eb477f85fa13ac171877f043e319a49dc09f10d524d627384df098d24ce282850911f5215e17388569263220c3ec88cf03ee2322497c1ed0fd5247e1c18c50872b07bc1ca40d5821207b42eb8cb901a924763d3883983e220e23e9c7d30f86078c43f47d383da07843e947b583da07bc3da48ed89e6139c27884df11d92466349864d03da19b248ac42f18d12406019824091db0e9c09e486790ce319a475c2ed03ed238e17680ac91c30fcc1fa84eb05d618c40db872691a706dc42b42db8126041427d843b027102b61f983f509d60b9405682db0d36184e14f8c6681b3125418e80c301b110fe21f86128c0f10ec28186068bd31b34365849708ae17a22a8c31b0186154243ac09d08ae044421d84b100e616522f4c47d0be50c2e18f85e906151dfe14f82e28c2b1f2c25887c288fb027422b847c8baf04240f682068a9b045413e8346836f21d463340d981b2153463c4139813a115c3bf40a7837206dc05381388acf111c048452b89fa024c18f852a87ff139c14e8cf3061e0e9412a83fe88ef0444314861508ed14ce0f380b288ef0bb4281847689270a7c16f41f789f6042c455418d85da044404e85010962024c20585d70169023e17681110656115c04e81f90a0222ac18f83430bce178c2a0857303ee17c405a82a7035e124c0478019031a009402385330acd22ae0f988aa8a5704141a185e70bca1504623852b016922ae18f843b0c0f181c1a14897873e0f2243ac2f510cd046608c8cf890d7043c04981ed0ad5219e14f82db85be0b6c0548240908b087c10d82da81e306fc663812d01e111de2ba8c5d197e0ec2239c477099e11ca036c06d0201203608586ce8c0f179c2f282290c0e11c42698c78901312c445547e190de21d441c84b1108112fe65e84be8f3315cc0d6478185fa0a74679444f889e)) (q (ReplayFast.packedGroup 6 0x1734177428586f60a14198832b0446163c2d9815a850b0e2c54f424f865a0cbc20f8292845f0cb419584b30641009e0138a0482b710241414027849e28dc01385b118562a9c023825d14c5011e198832d07aa092a013c02708fa2a8a013c2b31322056c4b3801906620cac013813f02a226ec0398025050a011c29a85ba804f056c4b383310656009c2ce85b500e60a12013c24f146e0e240ad896705662644198832f0656009c20082830b6e173c117839f079a26ec1d08237149108be197832b08d2121c54a80b105e5009e01383cb074229220adc22f0b6230a421583b71546056c02843b7845e16c4614842b0b7217ec2d985ff154e10141be8531076e04fc0284531954e0df41ad83e28a470cc41978d14845f11f41178aa2804f0cc41978231046608dc1c9802713760f2c0a9896689b3187422744958abe113e196832f00f60a521d4cc2b0bb10ace553824f146e113c5318331065a0f5412585a90b860cbc1598a8907520a52249c405050511f6198832b08160a0a23ac3310656237a16ec0ed05b9117e28d834a889f093c12e8a36887b009c119442b86620cbc00f803104662922127c3310656275455383d708120e0c1f1824f050510a6289820a84a30f5412843ff824a0d9c6254297822e0a5a120c037075609021f5c46305c10f6e10f82a119090f461458416877731f41d08901006e106a1d8c42b085213da1cfc15118fd04064fd89f702010e761fb84328733116c170406f80de209a025c2c500960b02121c36f120101be405881d104a1b9403788188067090c0198c2c86bf139c26d84128687139c26d8416864f0efc1e18c428047008c007431588be124a052c45f0149037e23380de86170eac291430999b2335216dc2e305f90a9e281834284d730e4111424f8b6617fa116c01100a1080607a831282f308ac19081398bb61642099cbd5028e2b6a08ac059049d040e412882105da1d62071c2e1129d036617688c881ab02c458940d185420bf2062c085086d02fe15380e303a502e64418177106502b6175893a80e3024c04e8070811f05ec41940718312030429985d509aa15e42b8404182f6216201ec1e703d21f7201ac041006a183c01e8785008200d420a828b007a23dc01e84df00e200d402084150516139c632820b037e222c09180ad116501c6020803d006a105414588c9007a01c40208035082a0a2c0bb885880eb113c2b38c6680e3010401e8035082a0a2c395406f887613ec08985af005233a2020c041073a1bd2020c03d00e201046318796808301c40378c63021a00f402084eb036e01d4172808f02f61aa43fa892b0f1e024c0f98c1d01b21524490408f85ca218433387b110de307404981f30a9203644324075807a06dc020810d00ea1fd4495809303e613ec21d82db06be0364456891b07fe248203ac4df02f626740df820a80e31dec037c03d00821d9463184eb0f2e1cfc31986d70e861c0c2808105012607cc06c843b06be219439b83ff053a30744c582e505bd01063af804118c62662020cc630e8100f601a803d073e137c020820b09be010401e826b0676048c10680ed00de0bb4100406f89ce137c020820d01d6077c076803d006a105449a825b024605240df8071022a09ac28183470bce178c1148577062a01bc03a88ab08f6115c3e4407590121dd43ab81e70edd01be08a8503068e178c2d683f506760cac1f5889100de01d418f895d0efe08b462a862510f901d63db863d0f7101c601e8035073e137c020820b09be0104135850309ce083449a810301d6077c038807505da04cc357407580e206fc28183eb02720d1c2f385e30bca15042bb8c470d8e07ec25886ef0d9607cc38a40718d921bf438381eb0189010601a803d073e0102037c7a7193e20ba020c03d07e60cec02082e50246218a020c04104d60cec27384df098e24c408a817707b60eea020c03d006a0e7c135807504d6139c26f84c70e1a140c02087230d9e22ac37f4041933e0eea01ec4df01aa082c06a808f037e264c08a826b0a06139c176803d00e601c4140827d008201bc3e5887518ca1fe2037c2ed0a06024c05b85410bce034463281150a060bb44558093065622544578925013a304c29988be80830cec195883710f210f43e181fb013a02e42a8853f113614bc12a8cf6807b0bb408a8503007a12c4020817b0f9622ac63288ae808312c417681150a060cec3d488ab18ca1f8201ec1150c52179c2b985e3065600f441b88790c2a07ec02e809d0baa14bc0c380c1192e21fa01ec1150c52179c11485730bc60bb4281832b02f6198c33087a7105a07e404e85e10aea17541d8841100de00f4020832700f214bc05f855a811f0354135808f0d7504e6357810b0d66140c45583470d8a179c114863908720242047c1bf0a0604fc176811110ce07ec0bc808f061225b436c87110122024c21c81388613139c1f5827b18ca0444176850306560c2436986cb0dba115c23e85e90be6125460986d48613044417685031156063438a408f85da139c1f586c90df61c142f0808f18ca1c1a0bcc11105da06fc28184e702f212c436588ab18ca1c520bcc1110c52179c11482ed037e140c09f83eb0d921bec382845718ba11c4047843901221c1a06ac26b126a1ac408882ed0a0603543768179030605dc3d988ab10e505e628187ad1156) (ReplayFast.packedGroup 6 0xe0c2c543fd988a08aa1f4c38307c630e42c543d18d4a0ede10e821f090d0ea61448345843608742a942f7802a026c10c821f05850b4e275816a819b087410f8685019a1a62031c0630c61041e17b83fc81af0a3413040638d2619340318c630ade035c0358107051a0b4610c821d04c1041e08386a10896132206bc55118ea080c1bb83750432087c25784ad0ac200b406b83f70a3a322c083847907d20afa083c36d06e214741db40d7820e035c1e8865b03021a3206bcc470bca0b4432f81810d51018e63180f1020e31d4035855105a6018c343867700be0d14348827701ae0c6c344434586560b442f6856f0c6e1a2406183a881af10a43358637038a035c34740638aa203c408380c10ace116c0f384f90636018c3168545188e15dc2f28ce1068a19fc28183f708661a0227cc32b09f214cc34144f984ee10a433d863f038a12c4353445b88b60c6c33a82770ce1116e060832b01e2041c035845b068a17b4334866f0c6a017c1d4445b89f2140c10581c5111d0b4e078810718ea1a2c33e854f0d5a116c1e885450aee0b4c0c486728a9f005410e821f04ee026c33986a50c82024c0f3854e8aa3086410e85508ae30db4092456f843a087c66c830f01d615a626d820c8acf189416845338cea1964321809d012614ca22dcc7508b515862b0831d063e1a922b0c6530632194222dc0f108b6194c323864b0c920c6405f86510cae33640758cf888b70c7418f86a50d1619f43398cd9017e03ac67c86aa87fb116c4224277843a087c69d406b87fa086c10e806b04ed156e009804e8aaf086c10e83f504ed154e1fa82708aa309e4130454f965a2ccc1808b308a7f070410543bd86ce0dbc1de811e8a7317243bb403d83e200f229ac03d0fae1f12290c88b05da1da228fc1750de5135640c8177100501463d18555102900c60188050889303bc26f816c8887110c224837889a724a4456892b017e22f2261cbfd0fa512f6402817b0dcd12ee28984c28317088c1cd8d3e82c3059c1eb818b00120582253c155192911d65ad816716fd001e1bf800688cf0fdc01a4163839e186c0b140ab88ce02aa1dcc3b9059910ae288834e87df09bc12043d986de0dac1e443d1818207ac06d43c581a600f63dd87d7007a1f3a0afc1cf02ce057a1e0c33707dd0ede1e68c8a86230dbc1b583cc854b146c1e840cb81960a9418843a983f202742a941d389a6074a1cfc51d041502fe0f480be85670f1c20a42af87820f141bc4211855e0c2c06f41998406146c1fb84f6823f319c209407988fe189a02cc10f02261afa016c02d073e003c20584f109c209e420c84e901e603e450981df041a12f2016ca6f04be28b41cf800f06fe048400e822b0b1a096c52c89cd00b2097c516839f0242007403c800f00420dfc108811f07b214842ab81990566290454e802d00450e7e1c5812502ae27f211bc2c9046d0d4e19b833901c90a7e13282c911b501e603d8079053d0ace210841f053f277c3cd8a7e853313c427084128347107c14c40bf8312125c21d80bf0ad2068a12bc51d082502fe2b78577017d093e185806b048108f618f810b0ac1025e226844506f1009e013809704ad03961d0823c804f0394198832d11ba09e412b824f053e03ac1cf829d004d0a7e13c834d04ad093e07283310fbd009e13c8257049e0d4c07280270872135419880e109a20cbc468890903e20d2c159851b053e24121cfc31309b60d2a12bc47501cb09e412b8cd101c90a7e20484bb11090396196832b11de095c28f832d01ca134446388890fc6256c3c1425784ae10ac14f827904aa0a741cf429f8752095e13c825705ea0d2a12bc0a1076d08ee2fe8c3e804f09e40138257069609e4013823b04ae129c26e829f0a91129e198832f11b6095c050823a8927032c00b425786620cac46f823b04ae0a741d4c32f065623a212bc23b04aa09e41cf823b86560ea4197832d11ce095c013827904760b7c14fc0ed0699095e013827909ba0d2a127c511069508ee2158027049e09e4249834b069a137426f80ed043e0cc4196832f11ce237414f82e1185a08ec12b4493804e09e4077834c84af095c1bc4487893e0c5a23ec27104e6139c664439f861e0c442738cce819b03346274027812e121c198832f0656009c23e839f1206243c14e8d3a873f0e7c17b8279049e121c23e84a708fa025c2d0848709ce0c3a23ec0970855009e04b8027065a0cac1cf849305ee11f44914493812e0e7c0138331065614d417b8493121914d613c824f090e0e7c29a84a784e2086c2534535890e0e7c273829d061d0e7e197832b11d2025e17a83b7090e09e404b82f5073d129e1388c2d05ae08ec07b83170947128c25383788a630fd46164487865e0cc4243825511b60bd4198832b090e095446f44938876224a243c3b705ea10aa23ec43b113110ae196832b11dd0ea619688ee86f712cc1f2400386620cb400142b386620cbc195890712060a1628b834a8507011c1d4822e849f0e441278a33004e0cc4195838b145e101414185b30bfe30f4504424f804e0dec14282b30446163421585bd049d10ae13c858d0b1e30a42d9852308562a145228a9305ae0edc1308255073d10ae198832b09250ede196832f11cd0e7e198832f11b50bce2c982228007167461485a70b1a0934001822a85670cbc195846d0446)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc024802301fe03f42708333066e03cc07c84ed091e040211bc2b71a9902ee43489ee809308fc05d8049046e008c12e89f08093012405d82b70046280c2598a06847f012405d8023055627d211bc04901760adc27084e909820cd418088f2817702ec11f41ab87fe0c7c18c87be83470e2c0a681248177008c05d814f128502ee02481a30576008c50383850356162c2c68c210716049409f814d132e02ec0b389be834708fc0118237058625d43cd8023140e275c1c281a2847f008c4f54237809211fc11f41ab86a6008c4f7416f859208dc2cf8d0a8093008c0b7804905220f1c092416f835603fc278816f09c203cc0118c330de90a4607f80fd06660cdc07980f90203253c08041ab829a0494024c38706d60e24148402b87460f2a011c02b024e13d427484e1004600ac0d58049058a32dc3114251867a1caa011c3a700460e1c2408ce682a306c40e540498056054427484e1098201220d1c2230b2617d40cf8421088212bc0244151824e13d427484e1074e008c0a8807880930ccc19a806100920c6c18c87ea815f094400681a280571384015815709e20554057812105320aa400c8323082611e2191c4f109c21064199833904c20d041e98d0714f6289453b84b306450aa631182c30f3604844b4894b127e00740cf84210822259214cc00f053213a427083330672097c2608d0714f629dc259840711f908b636e86d506321b5a057c791005605540798157015e138410680f9024213a419983350ea208b40ef83c4845b251c0588a10815b13a427084c7122900ae64a802b09da03f430b8623086a0cdc19a8d4718d60b0a015c61709d203f419b84ed066a188c01581c1037a31ac6a38c65122a0b0a015c02b0c4631ac64a82c3066e0cd40568125045a0dac15440ad8532003c010833306720a3468381cb144a255423480ac88f30ccc19c828c87f7043c1fd4291858a0a4415f4437886e074a238c4eb0865110e287841682c710841c084b507ae11043048c250aca058a208c385096614a411343ff8f820c7444c43fb813e15aa0d6c0c30359033614580cd05490e9e09383a70746008a034c069002d00d604e803487a313ac26f848a8027004c22143bd80260ef21dbc01319b50abe00982ae812f004c04b43a98026128a08fc013023d0e760098492864f004c1934075802601d2194c01306510de60098c6686ef004c1fd4375802631621b8c0131885028e00980a286db004c60e40178026005a0e9c01306f102f62c285810ae615dc05e410b8216074a01ec20500790d3e24f84c0819f145c06741178a3214fa02cc11700b10d160a583fe83330ccc0cc4027804e2602181c02714450bee013895285ef009c53842dd804e29b216bc02713490b4601389f28583009c4e442a7804e29d214dc027149909de0138a64843f009c53c421b804e28e210cc02714d107ee0098c8483eb042c305407183ce01c20e9c4fd097d04160f9852a81bb041406e41ad863a338a083c1c508b503a626f8cb2819f0bec1a540cd8566119a05ec1d3035901ae0ec80eb0ad2325a032c2ed0c0d018e16b8cc280c323e43f2831d11dd005627584df0911004e3368013020e0052009c4f9019a004c00a82fb0d361a5c31d850700c6027c14d8034808b071421440138c761a74067804500260dc409e80150ae20f1c0308693038a01aa030c0450cf2027433684f900c21a8427f886b0c99018608780610d2a0cc40228679013a1a74067866500ca19b405e864c80cb016c03285570d2902f60fa84f90126171c05e80c3076e1a62067c69d002a0e742b840b78a2a322a035c04f02b9011600a8045038615c2022c06b008a19740be8630815b05141dc406b8d3a005422e8c73008a19940bb8630808b1a4c22d80158d3e01ac34d801505a218ec13c846b0bce08a410d821f19e6140c27c82190cf2027401a808d08ae011201ac1110821005603584f9006a0dd41b8801506da0ddc067806b0d3613e410c821f00760b4413c846b0bce150417e82c1011a02da035c01505ee144434b821b043e0bd416e834e80c718c413e82810d2a01861d4869c80bb324415340158cda005431d404587a211c200ac0150d261414056864c802b005404d82f70a2611e403580930c5e14cc049805d008a09e4140827d068a195202ec20500c6024c322805d03f6027c19784f90432087c1618277087219440308619093203a418182a680d711e400a809b013e0cbc27c8219043e02d42a1861918c601ac03083d188720b0a035c47909f214d4243863300d6171c05e80c307a114d6289853398c2194a23cc105021a18ba17bc37706da114417b4345868a193a0fac1f503f611e2035c05f00ba01aa01ac2fd006913e600a8219043e0b9404d82c0895b1e642bd42258b9a0892243c1f503f6018c333406b8d4601ac333429b8126193210ec32f065a0a6a066c55b006900f601e8534806b087c10c8035180208745ff80cd04ee121c34c40cd8cda033434f803506ee0db410c86a108a210ec60440cd8ae2087c10c8035180208745ff8377002a19b45e281c3032e19e45d18189019a121e1808c0288f3018c332403586da049423c863112320814031866502f61a7428e839f02ae071401a841288f32b8c00d821d17d22fdc5c1838307aa162c191858d185619345f9831d1a25116e28c820a8897) (ReplayFast.packedGroup 6 0xddc0b484eb09ce07ec04180c4831f0ddc0b480fb031e07ea11fcd05047e261c3f5423f83e6079c45d41e583e607a43d041d38dca208c1408820834b09f421d8732833307843e8419384f61b4a051c0a3037904ce23986d704fe1fb207cc4e509d613bc1d840f387520c5a05dc193084100e605d81d2805300e43078028807303cc01c406f864e0bfa01cc0290a360d2c145826105ea01bc1e183bf082e12143ca803880df00a4145851b06960bd4172813301f2105c03a806e826700a4145813f00520c4428d841707160de207cc20f005300a411b80f90a2a3404245841307e2025a082c5c517be12dc5ed40f9805203ce1e386168097059c23040298052057407a4029873e00a407a8269077e0ce4206840f0802096c02580f281eb0e7c308817081bf096c5e44029873e0d0c014813f085a0d4c25282da805300a41f582c9073e0bf41b6817119ae106c1dd83db05c500e620b8291049208fc07a80f7007103561eb875281530c74491402985ca02a40ae833905ca02a40ae83c7073e0364199894f01be119c02c83ad027e00a408281ef19ca0d4c06a89e51782161413c840f011a15b407c81a5072a12cc14b88f6820b23fc17688f880531db43c4878b08ae16bc01483bc8153185c680835f0152083c0cc8170815302a430b841504f20414645851d0a1e04cc1e08c9b03c90416099810502e102a630b84150516185c6808d410616253c054824f05c203ec310424f87ee093c0b6430b8c2e183c30b8d011a8210042a3810317aa2b6c5eb8b5b06fa11d4230417182e20c2a1a5c51b05160d2a1f5c43115b62d6c01283ea86a72edc5ab8ad517620d4c5e04105885204121f5cbc517ae0d361a68bca8617135437241ff871631fa019c03301c903ce01e830a809707fc02584e5002a03cc64b430b88822ec211ec23d10410846180846483a712a40e94135863a1cea054c211026a0c2c09b80a907d512f63c280430e55036629c80d88957079c0f988c0894b129446781f30fb10796413881903ca2052252c1ef125d128e46788c90632231a13ec27d09461d0c13f890e894709ec140873486cb13ac1b2449786ce3232249c4dd041509f63a3892b04fa244a248c1f303ce22fa247c407180d063e0c781bc82eb05d440786df02f61ff20bac17502e6060441b41758e0a05d4375446f88ae02742ca42a385460b9a236c46f08d9121e0bd87fe88f311e40ba81810df111e63a3817310e511ce3f786d904fa1fd2237c46f02ea060437b446f90e205cc3a2446d897a20a2232c2cf0a5a344a1dcc33b0771058e0ce816287a714041e9446385161242230c145099511065bd826b178105c60b8817302fa213a045c42f011500f601e844088bb028c0dc44419a12233a21ac77701261f62071c2e501c502b61e380ac88632d6c0a08ada8843108441082971031064e3d1882703e22062052c193014a0652208c86f107e21b441a80bf108d0ef627d843b08dd0e9e1d388f886730c9c2164013878e004a16fc36d05bd00561bc84108027143c1de841307e2004c00a42db8f7a220c0f8889080930c9c02440ad8a1e0b6c68083bd067202b400943b18762012211bc515077907ae1d68327046e11ca085c1eb021510b628784c6811710b4045423f847e074a11bc43905fd018603082370fd60c6c4794421904e208418f87a2820b1e8c3ac8827101604144104419812e122201cc039073903663bc80d911a9013e027872a88230f740e943ff8ec6218443643d38a0613ec49540f9870e03e422843b9884a0c7c18c87f08133024404c404b83fe012402583b886cb13941ee836487a312ac65d43c58a1e104a032c11100c90e9e45a88a5074e222a07fc51901fd0f0640c841d10410ee625281d286eb23e41ba88fe87630f0423181d286eb2244404878a809f0dd438040118022013a1d3c0bf11ed0e363b880bf0ed90dd636887310d7623ac39741af914623340d7877686cb119423081d280431ce401043618e921d0408286da866b051c19a42db89c613cc20940d181a20b6a1a9c025069b01cc48f434197862efc2368bba86730f4421940d595aa03545dd433789ca136c245400782ce001a19ac37f071909ae1eb838304d60f8a076cb1f163a2c8458b80ed16310cce290888e86470e7418942e787520c3a164c4dd09d6105a161c15918d50aa615c82ab16390a7e2ef860481db099413c829f067a03b446f429988120dea148c3f1082d08fe5e3825882e31bcc38e81710dc908f6372827d1035085639888e504fa23e2057c38107aa0854180841f0bde0d942d385c3015d08de18f83190fc50486064801681db0d341a580ed1a0504060e18cc481ff11742f540fd892e07ac11e40cf8516033a036c1c5073d003e007806c81f3003c1d840f3801e10c205dc00f195502b600785988133003c1ba404b801e1802024c00f09ed00be0178153187500b60f882968047050c1b040218d7e1af417386c2801f00b402486230092048401184e1066e13b419a80f3001e123c162804b00ee0262007c0490242003c01180f313d60c142c7852506660cdc01082fc8133008c024800f01e627ac18285970a7a00744f380d30132066c05689d68043012401184e109da11a4245844d004204fc0924021804603cc4f58049001e00841dc89431a1a02ea079c04900461384199833709da)) (q (ReplayFast.packedGroup 6 0x33a019c02900220afc172800f18c6041c264806b011a00d4019809b00ba0ccc0518083009d028e1dc80cb04aa124409981e881070a040bd81e903e6082202ec00f0052004408384c918c601ac15f82e5011a00d4019805d00c200a4008809b010213240838c63001e0c4c065825509b6096c1058cb7029205540f18073034a2ba202ec2e10672017436c81f70e8d01762048bfd196e2f02019c4110066134a01ac4c900ba020c44783d304c2028c01a836081471c1c37e810b0d9212cc07e403582f60a0401a882c80bb223c1b0808300ba027441686fb02f621e2041c1b70e0500ce0bd82f4802300a400881490246003c37a83db0c3e0684062837702d603dc60c8445178e09240de4011801e1bd4008861f0052048c00782690066132422382bb065203bc2158d07051a06645db4033814e00a404d80851a92048c01981a301060aec15e80a280670b8c01982b9057a12341a088fe814f00a404d8081010a01fc6698d490c3e05940918c9901060ddc0b582bb088e2f1c18a8249048a0b8c5da827316f608445dc40118052003c37a8105057a0aec257809b056a331460c8011014700a404d807f05c6048c01981a306ee05a40b7836f062a3132014c12506d600a460d836718d6185c0298c95001e09a4669813b0992028c1a880a9014e03a40ba83a501a206245a683e71742008c5cd40d186161b82053c053014d02a6029835301d2029e0e380328147132413482e301d20d4c0ba824303c900a630b8053192a003c0148117014603a413484c9014e05d4236835303ca10ec05240a78052028c0c784e508a63254264809b010a334c074811718c631ac30b8053001e02341a982c50646033c17280a9035611ec21d843e814707f40148117024a0d9c0518151036a06cc669860d01a20834077816d09ce187c04d808518c60da4635800f014d03460fe8029022e04941b380a302a206d40d98cd30c1a187c04d808518c60da4635800f09b6029a067cbe517f22b940cb8bfa814f0c8c12c80d68147082c0c98d4909ba029a019c2e3177e2ec45e0819715a900a60bf800f81460e7c6a481fd0136334c03f80850102033c06886110052003c08d851b05160d2c15282c90686105414882bb07e60e2c21b4029813602141cf83f50512110c164841505c6053c30b8029077e0ae412e82a1006605ba068c09b00fe0e7c0d1841506be340414581b906da10b407180d105c62eea067c09b010201fc66980a3073e07f428a80cf0ab2046c00781458c22068c05b40a39a9207f465b841506be340413c8c9705160a2412d809b19a60754216807f0102032c101825707d60fcc30680a3049e071411f8061028a0e72127c4670395080e08d800f0c2202dc12741bd8136072403f81bc82df2eec5ca8b57177205bc5d941fd83fa080c1cb86f48777073c426439789e6138c209861709e6138c20b835b84be0cda18bc3d7076504160828bc3177a12cc5e04121824231ea0a6ccb503b500ae0a6802a82a7054c02941978036101c1be819706b634c2052c317072d02260448cf301490dc61b884c6866f055c1dd42af89820cdc24e849b055d04e609c822a866f0cdc26043eb8a3a322a1f3cad1159612d4569403f86d60d9c01f40b5880a34c202ec2ed0222017405a43bb829a056401443b389720f9a1d8c76111ae1aea1b2c3b307610d461a8814702862af20dec3650379078e5f58be116be008c570419983c60eec0f6819887b705240b443c187ae0ea20b1cb9917022f740b18bda810f10bc04343bd891e30121ddc8ed0fb10ec657e814116e50ea61c08d2e828b2fe4572814516c10e76028880a821b208440f831b0f45016602c839d021a1c7a1d2c817100205ec371439d80b21d343bc42df981a2e946058163170d0a8615082de86f304b466b402386fe008a1a8cae702822d8a19acae3028e2fd2139cbf3173e2fc45f3816f16c108260f3884c8047006c011416182860582011c39b0045065e00d8334815302a43fb87fb06321fca0c9c20b08920822099c47302660a042398193026502a6054831f0636249a043c197032a021c63d40f989ba03e2138c27104e6137c1a842e9825e005a047c701011e2232079c39d01e50086174802102f60e92171c269007907a617181e90e9612c43e3436d80ce345a1b0c76b0d6605ec3ad435388f2201c415817b0dd1019e30f806685b70ddc0c881fa848707a40f982db0d99019e121824106ce019a1a8c0ef06a103a60b480e902d5042e38187070d92042c37e42e185c20d4c3a042e987fe0ba442b876685d30ffc43082e880a3209c028882086a71b6c3a485550e350b8e3ab84b10f990b8617082e309621b2c475871483f707ec0b4433986c21b0a0cdc19b165e2fbc0cf8b9c866712ac3fd81e90fa902a6054892c85b7060416d43178286051c561431196a206745b8430b890e204a17ac74105c71d0c38780bf0e310b8635a86c30d6e02fc36242db8f6605cc3d242c5858a0afc13fc0850135093e0a481cc82ff09fc127872d02fe1c72169c183114d09fe37288190306208a13ec88d1106060c38042698136352404081d884c3227c18f87c283c721ec44181e30f79093e0c0817d1195090e30f824106ee090c0b441a1994a020a0cdc19b162206845d5419b8336067459f418f9a92026c03f81bc818b0b4c0c7408382d6) (ReplayFast.packedGroup 6 0x4ec0b1ca3314560a0c0b0c25b144104ee09d8161001e26120b0ca99029a00740aa81628277042c0b7801d0272258c085801d027204ec54f8153136e328c5228161028d04ee085801d027204ec6518a4482df05bc007898c82df042c1c2822f0bba0bca0b1c25b14ad04e61c2813882c331146174139827208ba0afc01b003a24da0aacd57008d053608582a705ba0534181822f0bba164c6178151801e009a0a6c2dd054e042c12e82830535051e198832f0425050e14e88dc82770b2c08dcc450a45042e553811b0216298a08dc21f0236011c09a8c2b080e1634551844b029e259a09ac0470b56028a099c37d014a348208fc331065e10f208dc25f146d044e2d180468217096c10f40fd88ce105a07cc093013502660fe809881d3152414e820081c7052409182da81a3079c20140cf85d20eda016c31f0059012668081fd0a1e0124209405d827e01740c0851e814b04fc02980a5027e033c0a3814118d62da2067c13f019e050c6358abe819f04fc6358aea814b04fc0678351014a03440148ab081a304fc0a1802915550296067813f01a20d9464a80a5096a0f0456340d1819e0dfc0a183050b2230dc1b2833f156d033e09f814702822d8c5b98c95014a2d2c25a83d700520ea458340cd829200fc092409b8136033c59a409b819a2cbc04d825f1651033604d8b290722049406680d1160a2cdc203837d155e012c58640d1875a09e420a8b37080e32640dd8aae813703445578c99013503762ae82ce81b717dc06bcc251842058204dc0d1155e2c1406b8b350136328c595409b966e101c0a1809b02ce2c3206bc0d1029e2aba068cb37019e065c59a40cf996e2c4a066c1551625026e2be809a81870c7406181090b0e152c06d40cb83b203dc0a640c983be032400b812f03f5031624088968173119c12b40a987ae02a2056c157195d02a62048752814f09ec23540a38706308a04dc37f1a5901961b780648107081400940818a220d3a02cc96100b101961b582a28027019437a81710026119c637808105ca026c15288c90fb2020c0fb88ce8107143c2098327098d004e37a81710146004c37a81710fb2026c1598279119e03741d840138dea05c405684330026120c0484081810605c437a808101470334464408198de0cec05186f502e2119c1d880d9010211ac46785e70a1e08a40f5841281471bd40b8846704f2110c467808180ca020c63780811192026c1d888eb0fb1020e0b886f50a2a11c41e38489089a111408f408182e2033437a406582e21bd4051809b02e21bd4040846718de020c053873103de02a403283b081530c7c36840a781061bd42218279014e1b42041c6f502ee020c42f844304f21ebc053c1ed07f20ec2041c17701060bb41d8408383ee1eba040c09b02e21bd428a84710102026c0b886f501061cc400982b305ca1b4413c85d281071bd40b883c708e2145404d81ef046e10cc15983f104f2020c20e409b81721c02040c1710dea10cc08981770dea05c4040885f0b5e161c24c84ff078e0fcc1f883f510aa026c051c0cd12f9026e2a6808385ca1062040c3c7015a004c1af8483098101fe405883302e61c02035c06b0a061414464406b91ee142c466405d8e5a216c0b98822806700cc02e8b3b16920e0c1158591186e2c3c59c83d707662d12019c05d1676006c019402b871600aa02ec05d0c2e055c593405d80ba00ce0198ab480bb0174039806a80bb2d1c5a4840700ba1cb2035c25f167d01760198ab500d6097c59f8073168a01741558b430696094202ec06b04be0d0c17f8b4500662ad459f807300ba2cf45a48b41061e0c0439e84b9167101ae5a4805d167a0f540198ab508020fa459d405d969200cc55a840104ba2cec1c1801b00b900ce0198b3b18d605545934033829e2d1c1bf8b49080e00ca02ecd3107ae2c3a01ac13f00a500ce5878c3f0bfa3094610816119322c22010c2f90731004618f8134801f00cc00782b9005200440838c630246026c12e8021129d00ce008800f057a132415c8c63013609a412e80cb047e01845f9400f84fe003a010c2a109ca13ac1ee80f8801f004401480350066306403581070576318c091813f001e026c03f805d196e05240aa80e90152008405180830102029c5b640a397c62fdc0518bf4815301fc1508315195a31a2053c0a701522b240118b928153073c0b38849108e20ec3d5884b0eba063441740a7819e2e2a040c08100ee029c06280cf170a2e1c0548b88819f073c0b38849108e212c3ae82ed077903160408b6516ce2da4054c0210972101c1508309195a1092053c3830146088c2c68591184a16f461b80a907ae029c1d98b6e81532e345c88427042e0b1c01040a787ae057a051c383080e065c0c5826b156d020e0418ab916a62d540cb8b4e8107020c5d78ad100462ea2041c083159a2e9c5bb808d880e0df402540838706088c2c785910a4a30dc041840706e5020e1c18bad062e2de202eccd3183201ac15d8c63032610a424b8451027a0c540108bd317762f5c5bf8b9708ea12e41dd40359a9200d2019c0290246004402e8d49006501760d08192806b06fc249845c80670afc172801100d600a40838c63001e023401a803300ba058c65b814902aa0c4416f808315f2008c6074083810606745d68197159d020e608819715f501765de8cb702aa))) (q (q (ReplayFast.packedGroup 6 0x29400a861f026d005e00a85190ab201740158cd6802b146409f8015046e005c0528413191604dc1f8809701fd005e09f8616802b116c00b80a5027e04940148c63002a0e3c01f8d07033622340c08700802f32dc22d401598c60a32008c33704ba00640ab82c3078e0d6c07e850f0686002c1e183bf002e00540328bd315b62f2c039801080330f1c1ad80fd0a3a0b240058467002e253c15080cf0025005e19b80190ab2143c14483431222005c1e183bf04ba14c40348157002a064401e8bbc8033097c00b82b702ae01bc1e38bcd0016041410a4017878e097c00c8017055610e4037825d04be0d0c18780608033146c07e401784be005c00c82b700e6055c5e7401982b20ae415b825f04ba0aac0ab801d00322ab200ec343061e05641e38af715e62bbc07e83010a3a146c1338275002500661e3815905720adc12f825d055600640ab840115b20dec2fe85bd083e015c56b401986860c3c5598b0115e22bb457a80fd083e0c0428d805704ce170413185a7022a2b2200bc2b7077e0f1c1e182ab00de097c12e80fd05ce146c008c22d00221cf418d87428017146c14580fc800300040594009800214ba002c0010be1000e28682ae8003042c002838700020e84001801f056e11fc18183c902e2002a001c00300122a2c00180091526000c00482190706096c529804707aa30ac2fe83b3141d002e002840f00020e84085838706620cb4195825b05161564173890a80130884002800102160e1c1d0847f07920cdc03c40018002086c12f8a1d148a003c505897b001628fa002c0050012007c0bb89e88013001400189f9000a0b44002800113da002401d800506620cb41958067002e02940ae881f1042028440d401782160e3c196832b00c60eac661803707de04f40798c3511de10bc1a482f906e21142005c4b90299002600482f7001e096c4c48a5b003a055454f400980020024005894d05f624e400783ef02be25440aa89628017002464c82d7136e096c4d084070269002600482c113a2096c2038135138d0026196816700120a9c12d846514bd00261bf80d7080e08ea002c10b000610e426b80e101ce13442538c9500aa04fc002895912be25140138939127a258c15682bb02ee0e6c29b85630bee17f41be83d7080e255c49b8949030a0ed41f0807b003a16240f88094800b042c02a80030012001454789ad1396005c54940058012002c0858055055a00144d9804b1351001600c8023153e2a0422785c30009012e26c82cc8013042c02a8009003e012c0bb89c3011a28ca025c99b04be0b5a00fc0030432097c514400b821601540a8800f001626244b5896f131a005e1bf84070095002e0078016801328bc12f82f68007042c197832b0006002400e800b003e013403b895f0162015405282f1136617440128d2880ef013408581571929013600589410006002400e832f065604ea00fc00b0006002400e8ccb003e16340588941004f042c02a8939127a035c4b1401f8006002400e832f0656245c665400b99460004005894d0216129c4f6400b8002000c004801d065e0cac05882f10b9e164c11583831489002600080090016007c6518948803f007c0338012803f000c058832b001b318c3c2400b8006097c16e833104ba002c153829b092a33c2001c003001a013200bc25f12f10036001810b057a0c0c08582b51a92289c4ec818b0271002650e825f0435000e0018163001224dc006800306620cb40a1800112f6009c137897f131a044c225400d804e0cc4197832b02f100260008ca312f5000e000800f12f6328c0078983000225ec197832b02be00244c4800307420bbc4b98469015900260078937130625cc085832d065e0b342c68c210b7a0a5403e807712e2305c0d381b1025500162c9822680070cb419785cb0b9e16f42c9819305250006000800502de30a42c6800900060bdc16682fa80070004002800302dd0016000800506620cbc006811b15022624042811f0466007c00b411f8002046c00182f682370034002810b023609dc15a80268237148c001c00904b6000a006c0090002042c08d84a713fd00260008161060628bc0ba8522800305840c78001027216942cd800c8003063c12d8001000730a42c680090b3a169c198832d00060d5c1254009860e297a000c18f04b60cc4196832f023e051c1198231001200041aa822b0b1a30ac126895102a626820c7c2a7029e058418182fb07060ebc08f41758b3a169c09cc25b027228ca0b8c2ad02150586002800b8216097c0ba4005801617042d385bf0b360014198800d04be0a9c16e825d19e20a6a006c52302e228ba005c00502160cc4196832f089e0a54149800d00160d8c1ae82390b3a169c129804d057a0584181412b825625aa026c97904be009a002c331065a0cbc0268295052600140c7404d86620cbc2df85c30b36164c118823306aa01320c9c3590455063e005835907fa08ca0c5c55f00f905e6474828711b505de15b810a82eb0ac413b4171828e047c4cd8153129105be291811f12bd01f6213807d0439058e15a810a829b0cb4195801d070605e208dc11b060904ee058822505e1042e085825f029904e60238a208217058c09d801b029a096c0858a9902aa295a085c10b070a08ac2c985dd065a0cac09c8321096e285a0b1c14d02c6042a09dc14d0216) (ReplayFast.packedGroup 6 0x3600588cb000a208c00a805d079e31d405288b70c3e003447e8011041e23d468385670fcd004641183cf014a318c1468d07001e0154066819b111900362148c5f01de05b402a809080170814017820504fa002c00c817f001a020c0088101003a1cc42d785870afe152c2c285730e16187c09f801f030e0f4401480250e51007e396872507da019c0b2845903521c9c093812902d2016c07d826d0042341a008c00b00210066102810f005d002e102827d003e060c006817f0106040400587e6801b007c1028019001a09f44998029005e03044ad4019840a09f449980830046004400e873103de00641e880290e52030c2eb4019840a020c0bf801101c6081400c802304fa020c008801d0e6224541ca4011840a008c008827c8047081413e817f01060024662401f8106032c102808302fe032464d84e703ae05ac09881230071007665084a109be076c04384c480130074009817f0e3a00240718716803b00140e086e500ba31d438b801d03ce1b4200ec005079e318c39786bb000a1b94029872b05da1b4402780930136132415d833480131cb410280830a1207840bf812d06f2070c3928019005e008c2c38581093215dc053872b003a002406086d0803b043c0c380ab0e4e0bac22a83fb033e34d2004c0c719fa1ca4398816b00120314040401b800a001c00980e3002300a4005c02f0016003401d809d05a6228a006c8b1030622da005c70b0e3a006c38b4009800a004c091800f001207ec0b4816b06ee03dc07d808b012100260098067095e04bc64c8149024206645df8bc115aa2ecc20383e518b60c32003c00500260fdc003812d02d5001e002801307ee004402480b7001634041af841504f2004c0e48375003a00240068007074d00363c4838d0ed100260b680f701f6019c3154007839200741ba803d006e001c14b841d07f20c6417280e911e1001e44188a3017e2332002c00500da001400880b8800b001400f800918c600340188007000a1cac45288f7006622d2006c031000e001408c872b114a00343f2809d007622d2018c00501e206fc1078034803f318c006cc75006900260028c631115001e006800580620cec1468d07020e001400f80f118ea00243c3876d0ee206243a781e70986001c5ce4009800a007c63a80f1020e00c419d8d07001200fc45482ed08d6179c2f28541188e03443e4403f80620cec6838107000a007c0788c7500120274258872f0fd200ee04981e70001002645c84b1114100160838031011e1da463a8111007607e404e88870e02223443d888f00be029c1f6850708ae179c2f18573000a00240e885d4807703c443b403380e21f92018c61f003f264c047803b003e10a46318045006606fc01a803f11f61cb4453804100e210e425d8030807f00fc385818d0e5d00fe0bd82810a4e217201dc03b18c600d201dc03f038a00ea020c72d114e12c4039846e80770cec257808f132600cc475803a807f264c19d84af011e00cc475845b0077265402740378ee222e423b88a0806b23d4020872a80671b443f3817b0f5d00c645b871702f6210a017c7770f0e060c35d402b886a220a014c7e70da2060c3ec401b818204240f6809d031202f410384cd099e12b400d402783e603e200dc1e7003500960f981ac8047043c442401f91fa1cc40bd885e803b253c17e80168037030466f40198e5e23ec0c188cc802f005c56d8c9900322f545ad839b17ae2dfc06d81328033005c56d823502b2049200bc01717aa00645e2801d00562d6c012814117ae0d3406f8bd716fe007400b8bd5005611d400c8bc50706006c06e401d80322f1400d840117ae03545bf4019802e2f5412f8bcb00e631ac0088bd717a6102400c8bd9096613243a3401997ae097c5e5825d179210245e9800f05622eec0018bd10972034c18083e5053e0c9200bcbd700322f2c20283ad002d006600c825f178900660cb8bd6800f0f640ca4003800e2c545908b2500322c8c0018b1b04b62c641ea814f155a108c25c8b128033001c58a8b250706088c2c88c3700062c6c203801c800f000c12f8b1a8007001c58a800304ba2c62001c007162a000c58e82b100662c8459284b304f200641c482a9003e2c7c19e802304c6099458b83a101ca0f2416c8285013223e2011c007162a000c58e82b100662c8459280230b6617fc14c4023800e2c54590800305522c7c19e815b1649000e5908007162a00640018033056e2c7c19e8301051e091c1c48279164a007c01183a107920a1417384091241008e5908b1f067a091c13c80ed04e211f4477401f96422c7c19e8019000e2c5413c801108be0b0c55684bd1041000e5908301051e091c0038b1500320e2421c841f164a0f541c084b3003e0b9c001840100220f7c1e6860308d2160a001c3cb0792000c479401f8032001c58a83930746007c08e8b028033001c58a82790031001e59284091616008c5568b2507060f5c1f185fd184a001c59187530bf205940b3802f1605001e59283d70706088400380b50bf205941a24023803602a45924007962a2c0c20283ad014a001c585401f84ba2c840578b18803b028c12d8b1880330064556803500322ab4591825d164a0df458d840b16320f5416a8d2b0bfe2c5c292803106e6052c581401996462c6c205801780e610543964015822e04fc644813f002e)) (q (ReplayFast.packedGroup 4 0x772007c51d196e003a006c0010016000c28e8c63196e0034007c0750825003600180150002001c002807f009e05cc42e876110b21ebc475885e801700041cf80028013014413c8485047900160008003073e32dc1f540038002001c0098003028a0732001c0010006001c07a40038002004c003800b0012000c00240098002001c00581ff095e00240068001082a09e4007871d005a1b42007c001000e105413c8009001a002c02c8053024e003c1208011002e040c0be80d8802301ac17283470bce15cc05d817d0eee06bc021878109462b72007c00105121052006c001000e1cac410817d1191002e0098145000100260008463002500160008007104e233c0be873080070fdc0ff83c48003003c002827d02fe000400d8005001600ac0014001800a004c0bf812d06f2002c38e8029001222c401781990056000404f88c50156019c0444009800a004c0bf80e319890016006800500121b940bd8803002200644128c6303a614040bd880318ea202c41088150f4603040f3839d18ca14ec24f810d03e9006663a81c11016083c21481d300a100460028009001a1b940bd880318ea205440887a30eb2202c04e803a8013001400a801103960044006818100121c02008c00d0302017436884290e62083c3958c750e2e187c68385550e01) (ReplayFast.packedGroup 1 0x40038003000a002c03f800d0eb21e8c28e8c63195232dc075835f001e209c00480271a92)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16918 : (runProg 6 (evenMask 217) (s16918,get4 s16918 0) p16918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h28 h36 h70 h76 h82 h86 h88 h90 h100 h102 h106 h110 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u86 (R u82 (R u70 Z1108 70) 82) 86)
  have u94 := (R u86 (R u82 (R u70 Z1119 70) 82) 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s16918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5210,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6484 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2859,Z7754,Z2859,Z2859⟩,Z3813⟩,⟨⟨(R u65 Z437 65),(R Z5531 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2050,Z6663,Z2050,Z2050⟩,Z3112,Z4464⟩,⟨⟨(R u79 Z757 79),Z5823,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2300,(R Z6883 u118 118),Z2300,Z2300⟩,(R u63 Z3269 63),(R (R (R (R Z4816 u36 36) u72 72) u90 90) u100 100)⟩,⟨⟨(R u24 Z1201 24),Z6143,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u49 Z2546 49),(R (R (R Z7430 u28 28) u85 85) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3614,(R (R (R Z5015 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5273 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1712,Z6539,Z1712,Z1712⟩,(R u49 Z2921 49),Z3874⟩,⟨⟨(R u15 Z531 15),(R (R Z5588 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z2113 106),(R Z6704 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3154 127),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5863,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7114 u28 28) u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3317,(R Z4857 u72 72)⟩,⟨⟨Z1307,Z6263,Z1307,Z1307⟩,⟨(R u113 Z2623 113),(R Z7585 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3649,(R Z5061 u78 78)⟩⟩,⟨⟨⟨Z152,Z5442,Z152,Z152⟩,⟨(R Z1814 u100 100),(R Z6588 u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2990 u42 42),(R Z4108 u76 76)⟩,⟨⟨(R u15 Z621 15),Z5707,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6777 u118 118),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R (R Z3224 u110 110) u118 118),(R (R Z4748 u72 72) u76 76)⟩,⟨⟨(R u24 Z976 24),(R Z5983 u28 28),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2467,Z7162,Z2467,Z2467⟩,Z3434,(R Z4899 u72 72)⟩,⟨⟨Z1427,(R (R Z6308 u85 85) u94 94),Z1427,Z1427⟩,⟨Z2682,(R (R (R Z7641 u28 28) u94 94) u118 118),Z2682,Z2682⟩,Z3701,(R (R Z5111 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z5495,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6624 u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u127 Z3057 127),(R Z4313 u90 90)⟩,⟨⟨(R u15 Z730 15),(R (R Z5765 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2240,(R Z6832 u94 94),Z2240,Z2240⟩,(R u127 Z3251 127),(R Z4771 u72 72)⟩,⟨⟨(R Z1046 u22 22),Z6020,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2517 49),(R (R Z7349 u94 94) u110 110),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3525,(R (R (R Z4956 u36 36) u76 76) u100 100)⟩,⟨⟨Z1501,Z6440,Z1501,Z1501⟩,⟨(R Z2775 u22 22),(R Z7690 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3756,(R (R (R Z5151 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5222 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6495 u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u24 Z2875 24),Z7762,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3842⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z2059 102),Z6671,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3118,Z4496⟩,⟨⟨(R u15 Z761 15),Z5827,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2314,Z7067,Z2314,Z2314⟩,(R u63 Z3273 63),(R Z4827 u72 72)⟩,⟨⟨Z1236,Z6159,Z1236,Z1236⟩,⟨(R u113 Z2570 113),(R Z7450 u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3619,(R (R (R Z5019 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5310,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6551,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2940 113),Z3881⟩,⟨⟨(R u79 Z556 79),(R (R Z5615 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2135,(R Z6712 u118 118),Z2135,Z2135⟩,(R u127 Z3165 127),Z4712⟩,⟨⟨Z940,Z5869,Z940,Z940⟩,⟨Z2401,(R Z7118 u94 94),Z2401,Z2401⟩,Z3324,(R (R (R Z4863 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1362 u28 28),Z6271,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2635 113),(R Z7595 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666,(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5451,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1886,Z6599,Z1886,Z1886⟩,Z3002,(R Z4140 u78 78)⟩,⟨⟨(R u79 Z656 79),(R (R Z5713 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2191,(R (R Z6791 u85 85) u118 118),Z2191,Z2191⟩,(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z4754 u72 72) u78 78) u90 90)⟩,⟨⟨(R u82 Z998 82),Z5991,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2497,(R Z7172 u118 118),Z2497,Z2497⟩,Z3454,(R Z4903 u72 72)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R Z6323 u85 85),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2694 u100 100),(R Z7662 u28 28),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3724,(R (R (R Z5117 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z5502,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1990,Z6635,Z1990,Z1990⟩,Z3071,(R Z4372 u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z5775 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2249,(R Z6838 u94 94),Z2249,Z2249⟩,(R u127 Z3255 127),(R Z4783 u72 72)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),Z6028,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u113 Z2526 113),Z7359,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3563,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100)⟩,⟨⟨Z1507,(R Z6455 u28 28),Z1507,Z1507⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7707 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3762,(R (R (R Z5155 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5237 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6516 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2906 u118 118),(R Z7850 u110 110),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3854⟩,⟨⟨Z462,(R (R (R Z5550 u36 36) u90 90) u100 100),Z462,Z462⟩,⟨Z2096,Z6680,Z2096,Z2096⟩,Z3123,Z4512⟩,⟨⟨(R u15 Z765 15),Z5835,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2343 u110 110),Z7100,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3293 127),(R Z4835 u72 72)⟩,⟨⟨Z1280,Z6167,Z1280,Z1280⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7480 u85 85),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3635,(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5420 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1786 u36 36),Z6560,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2953 113),(R (R (R Z4012 u36 36) u72 72) u100 100)⟩,⟨⟨Z580,(R (R Z5653 u36 36) u100 100),Z580,Z580⟩,⟨(R u106 Z2170 106),Z6745,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3191,(R (R Z4736 u72 72) u76 76)⟩,⟨⟨Z950,Z5918,Z950,Z950⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7122 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352,(R (R (R Z4867 u36 36) u72 72) u100 100)⟩,⟨⟨Z1369,(R Z6280 u110 110),Z1369,Z1369⟩,⟨Z2656,(R (R Z7633 u28 28) u94 94),Z2656,Z2656⟩,Z3689,(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z5462,(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R Z1896 u38 38),Z6608,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3013 u90 90),(R Z4172 u78 78)⟩,⟨⟨Z684,Z5726,Z684,Z684⟩,⟨Z2204,(R Z6816 u118 118),Z2204,Z2204⟩,(R u63 Z3235 63),(R (R (R (R Z4758 u36 36) u72 72) u78 78) u100 100)⟩,⟨⟨Z1005,Z5999,Z1005,Z1005⟩,⟨(R Z2504 u110 110),(R Z7328 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3462,(R (R Z4916 u76 76) u78 78)⟩,⟨⟨Z1466,(R (R Z6343 u85 85) u118 118),Z1466,Z1466⟩,⟨(R Z2699 u100 100),(R Z7673 u28 28),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3732,(R (R (R Z5128 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u24 Z363 24),Z5506,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z2024,Z6643,Z2024,Z2024⟩,(R Z3094 u28 28),(R Z4404 u90 90)⟩,⟨⟨(R u79 Z745 79),(R (R Z5781 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6867 u118 118),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u127 Z3260 127),(R Z4802 u72 72)⟩,⟨⟨(R u24 Z1187 24),Z6119,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u113 Z2532 113),(R Z7394 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3574,(R (R (R Z4992 u36 36) u76 76) u100 100)⟩,⟨⟨Z1516,(R Z6464 u28 28),Z1516,Z1516⟩,⟨(R u127 Z2834 127),(R (R Z7719 u94 94) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3769,(R Z5184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5258 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6528 u94 94) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2910 u88 88),Z3863⟩,⟨⟨(R Z484 u42 42),(R Z5577 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z2108 u42 42),(R (R Z6695 u110 110) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3140 63),(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u79 Z794 79),Z5855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2351,(R Z7110 u28 28),Z2351,Z2351⟩,(R u127 Z3297 127),(R Z4845 u72 72)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z6252 u94 94),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2597 49),(R (R Z7574 u28 28) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3642,(R Z5052 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5430 u90 90),Z139,Z139⟩,⟨Z1791,Z6575,Z1791,Z1791⟩,Z2965,(R (R (R Z4081 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z590 u28 28),(R (R Z5670 u36 36) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u106 Z2177 106),Z6766,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3197,(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R Z966 u81 81),Z5967,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7127 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3413,(R Z4892 u72 72)⟩,⟨⟨Z1390,(R Z6288 u118 118),Z1390,Z1390⟩,⟨(R Z2671 u36 36),(R (R Z7637 u28 28) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3694,(R (R Z5103 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5469 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1923 u69 69),(R Z6616 u110 110),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u63 Z3037 63),(R Z4188 u78 78)⟩,⟨⟨Z694,Z5751,Z694,Z694⟩,⟨Z2229,(R Z6823 u28 28),Z2229,Z2229⟩,(R u63 Z3247 63),(R (R Z4765 u72 72) u78 78)⟩,⟨⟨(R u82 Z1012 82),Z6011,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u49 Z2511 49),(R Z7336 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3498,(R (R (R Z4927 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z1494 u85 85) u94 94),Z6411,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2719 49),(R Z7681 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3742,(R (R (R Z5138 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5518 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2030,Z6651,Z2030,Z2030⟩,Z3099,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R u79 Z750 79),(R (R Z5785 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2274,(R (R Z6879 u110 110) u118 118),Z2274,Z2274⟩,Z3264,(R Z4812 u72 72)⟩,⟨⟨(R u24 Z1191 24),Z6131,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7420 u85 85),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3591,(R Z5008 u76 76)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R Z6475 u28 28),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2847 127),(R (R Z7727 u94 94) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3794,(R Z5191 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5212 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6488 u28 28) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2870,(R Z7759 u110 110),Z2870,Z2870⟩,Z3814⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6664,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z3113,Z4468⟩,⟨⟨Z758,Z5824,Z758,Z758⟩,⟨Z2302,(R Z7056 u28 28),Z2302,Z2302⟩,(R u63 Z3270 63),(R (R Z4822 u72 72) u90 90)⟩,⟨⟨(R u24 Z1202 24),Z6147,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u49 Z2547 49),(R (R Z7439 u85 85) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3615,(R (R (R Z5016 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5274 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6543,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u49 Z2929 49),Z3875⟩,⟨⟨(R u79 Z550 79),(R (R Z5598 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z2115 106),Z6707,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3162 127),Z4636⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5864,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7115 u28 28),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3318,(R Z4858 u72 72)⟩,⟨⟨(R (R Z1310 u18 18) u28 28),Z6264,(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R u113 Z2624 113),Z7592,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3661,(R (R (R Z5063 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5444 u36 36) u100 100),Z158,Z158⟩,⟨(R Z1815 u100 100),Z6592,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2992,(R Z4120 u76 76)⟩,⟨⟨(R u15 Z622 15),(R (R Z5709 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6778,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R (R Z3225 u94 94) u118 118),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R u24 Z977 24),(R Z5984 u28 28),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2477,Z7166,Z2477,Z2477⟩,Z3437,(R Z4900 u72 72)⟩,⟨⟨Z1429,(R Z6311 u85 85),Z1429,Z1429⟩,⟨Z2686,(R (R Z7642 u28 28) u94 94),Z2686,Z2686⟩,Z3703,(R (R Z5112 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z5497,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1977,Z6627,Z1977,Z1977⟩,(R u127 Z3061 127),(R Z4315 u90 90)⟩,⟨⟨(R u15 Z731 15),(R (R Z5766 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2241,(R Z6834 u94 94),Z2241,Z2241⟩,(R u127 Z3252 127),(R Z4772 u72 72)⟩,⟨⟨(R Z1048 u22 22),(R Z6023 u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u49 Z2518 49),(R Z7350 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3545,(R Z4962 u76 76)⟩,⟨⟨Z1503,(R Z6444 u118 118),Z1503,Z1503⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7692 u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3758,(R (R (R Z5152 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6499 u94 94),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u24 Z2878 24),(R (R Z7764 u110 110) u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3845⟩,⟨⟨Z455,(R (R (R Z5547 u36 36) u90 90) u100 100),Z455,Z455⟩,⟨(R u102 Z2070 102),(R Z6675 u110 110),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3119,Z4500⟩,⟨⟨(R u15 Z762 15),Z5828,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2317,(R (R Z7070 u28 28) u85 85),Z2317,Z2317⟩,(R u63 Z3274 63),(R (R (R Z4828 u36 36) u72 72) u100 100)⟩,⟨⟨Z1259,Z6160,Z1259,Z1259⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7451 u85 85) u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3620,(R (R (R Z5020 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5311,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6555 u110 110),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2943 113),Z3883⟩,⟨⟨(R u79 Z557 79),(R (R Z5616 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 Z2164 106),Z6732,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u127 Z3166 127),Z4716⟩,⟨⟨Z941,Z5870,Z941,Z941⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7119 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3325,(R (R (R Z4864 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1363 u28 28),Z6272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2636 113),Z7617,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3668,(R Z5090 u78 78)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5452,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1892 u38 38),Z6600,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u106 Z3003 106),(R Z4144 u78 78)⟩,⟨⟨(R u79 Z657 79),(R (R Z5714 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2197,(R Z6807 u94 94),Z2197,Z2197⟩,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R Z4755 u72 72) u78 78)⟩,⟨⟨(R u82 Z999 82),Z5992,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2501 u110 110),(R Z7304 u85 85),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3456,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨(R (R Z1444 u76 76) u90 90),(R Z6331 u85 85),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2696 u100 100),(R Z7668 u28 28),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3725,(R Z5124 u78 78)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5503,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z2001,Z6636,Z2001,Z2001⟩,Z3082,(R Z4376 u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z5776 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2252,Z6845,Z2252,Z2252⟩,(R u127 Z3257 127),(R (R Z4799 u72 72) u90 90)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),Z6107,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u113 Z2527 113),(R Z7388 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3564,(R (R Z4976 u76 76) u90 90)⟩,⟨⟨Z1510,(R Z6456 u28 28),Z1510,Z1510⟩,⟨Z2806,(R Z7715 u94 94),Z2806,Z2806⟩,Z3763,(R (R (R Z5156 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6520 u94 94) u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2907 u88 88) u118 118),Z3859⟩,⟨⟨Z471,(R Z5562 u90 90),Z471,Z471⟩,⟨(R Z2104 u42 42),(R Z6683 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3125 63),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u15 Z766 15),Z5836,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2344 u110 110),(R (R Z7107 u28 28) u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3294 127),(R Z4836 u72 72)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z6236 u85 85),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2594,(R (R Z7486 u85 85) u118 118),Z2594,Z2594⟩,Z3637,(R Z5049 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1787 u36 36),(R Z6563 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2956 113),(R Z4036 u72 72)⟩,⟨⟨(R Z586 u28 28),Z5660,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u106 Z2171 106),(R Z6746 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3194,(R (R (R Z4737 u72 72) u76 76) u90 90)⟩,⟨⟨Z951,Z5930,Z951,Z951⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7124 u94 94) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3357,(R Z4881 u72 72)⟩,⟨⟨Z1375,Z6283,Z1375,Z1375⟩,⟨(R Z2668 u36 36),(R (R Z7634 u28 28) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3690,(R Z5099 u78 78)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),Z5463,(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100)⟩,⟨Z1897,Z6611,Z1897,Z1897⟩,Z3018,(R Z4176 u78 78)⟩,⟨⟨Z690,Z5746,Z690,Z690⟩,⟨Z2212,Z6817,Z2212,Z2212⟩,(R u63 Z3237 63),(R (R Z4760 u72 72) u78 78)⟩,⟨⟨Z1006,Z6003,Z1006,Z1006⟩,⟨Z2505,Z7329,Z2505,Z2505⟩,Z3463,(R (R Z4917 u76 76) u78 78)⟩,⟨⟨Z1470,(R (R Z6344 u85 85) u118 118),Z1470,Z1470⟩,⟨Z2700,(R (R Z7678 u28 28) u110 110),Z2700,Z2700⟩,Z3735,(R Z5135 u78 78)⟩⟩,⟨⟨⟨(R u24 Z372 24),Z5507,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z2025,Z6644,Z2025,Z2025⟩,(R Z3095 u28 28),(R Z4408 u90 90)⟩,⟨⟨(R u79 Z746 79),(R (R Z5782 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2267 u36 36),Z6868,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u127 Z3261 127),(R (R (R Z4803 u36 36) u72 72) u100 100)⟩,⟨⟨(R u24 Z1188 24),(R Z6123 u28 28),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u113 Z2534 113),(R Z7395 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575,(R Z5000 u76 76)⟩,⟨⟨Z1519,(R Z6467 u28 28),Z1519,Z1519⟩,⟨(R u127 Z2837 127),(R (R Z7723 u94 94) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3771,(R Z5185 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5269 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6532 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2911 u88 88) u118 118),Z3864⟩,⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R Z5578 u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨Z2109,(R (R Z6696 u110 110) u118 118),Z2109,Z2109⟩,(R u127 Z3151 127),(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),Z5857,(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z2352,(R Z7111 u28 28),Z2352,Z2352⟩,(R u127 Z3298 127),(R Z4847 u72 72)⟩,⟨⟨Z1294,Z6255,Z1294,Z1294⟩,⟨(R u49 Z2598 49),(R Z7578 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644,(R Z5053 u76 76)⟩⟩,⟨⟨⟨Z141,Z5431,Z141,Z141⟩,⟨Z1808,Z6580,Z1808,Z1808⟩,Z2978,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z591 u28 28),(R (R Z5671 u36 36) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u106 Z2178 106),(R Z6767 u28 28),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3199,(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100)⟩,⟨⟨(R Z967 u81 81),Z5968,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2454,Z7136,Z2454,Z2454⟩,Z3418,(R Z4894 u72 72)⟩,⟨⟨Z1392,Z6291,Z1392,Z1392⟩,⟨(R Z2673 u36 36),(R (R Z7638 u28 28) u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3696,(R (R Z5104 u78 78) u90 90)⟩⟩,⟨⟨⟨Z300,(R (R Z5470 u36 36) u100 100),Z300,Z300⟩,⟨(R u102 (R u70 Z1954 70) 102),Z6619,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,(R u127 Z3050 127),Z4208⟩,⟨⟨(R Z695 u6 6),(R (R Z5762 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2236,(R Z6824 u28 28),Z2236,Z2236⟩,(R u127 Z3248 127),(R (R Z4766 u72 72) u78 78)⟩,⟨⟨Z1016,Z6012,Z1016,Z1016⟩,⟨(R u49 Z2514 49),(R Z7338 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3505,(R (R Z4952 u76 76) u90 90)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),Z6416,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2738 113),(R (R (R Z7683 u28 28) u110 110) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3745,(R Z5145 u78 78)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2038,Z6652,Z2038,Z2038⟩,Z3105,Z4452⟩,⟨⟨(R u79 Z751 79),(R (R Z5786 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2280 106),(R Z6880 u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u63 Z3265 63),(R (R Z4813 u72 72) u90 90)⟩,⟨⟨(R u24 Z1192 24),Z6135,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2541,(R (R (R Z7423 u28 28) u85 85) u94 94),Z2541,Z2541⟩,Z3593,(R Z5009 u76 76)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R Z6476 u28 28),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2850 127),(R (R (R Z7728 u94 94) u110 110) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799,(R Z5192 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5220,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1606,(R Z6491 u28 28),Z1606,Z1606⟩,⟨Z2871,Z7760,Z2871,Z2871⟩,Z3816⟩,⟨⟨(R u65 Z441 65),(R Z5539 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6667 u118 118),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3114,(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u15 Z759 15),Z5825,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2303,(R Z7057 u94 94),Z2303,Z2303⟩,(R u63 Z3271 63),(R (R Z4823 u72 72) u90 90)⟩,⟨⟨(R u24 (R Z1204 u22 22) 24),(R Z6155 u110 110),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u49 Z2549 49),(R Z7448 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3616,(R (R (R Z5017 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5275 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6544,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u49 Z2930 49),Z3879⟩,⟨⟨(R u79 Z551 79),(R (R Z5613 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z2116 106),Z6708,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3163 127),Z4696⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),Z5867,(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z7116 u28 28) u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3320,(R (R (R Z4860 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z1314 u18 18) u28 28),Z6267,(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u113 Z2632 113),(R Z7593 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3663,(R Z5070 u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5449,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1817,(R Z6595 u118 118),Z1817,Z1817⟩,(R u106 Z2994 106),(R Z4132 u78 78)⟩,⟨⟨(R u15 Z633 15),(R (R Z5711 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6781 u28 28) u85 85),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R (R Z3226 u94 94) u110 110),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨Z980,(R Z5987 u94 94),Z980,Z980⟩,⟨Z2478,(R Z7169 u110 110),Z2478,Z2478⟩,Z3451,(R Z4901 u72 72)⟩,⟨⟨Z1438,(R Z6316 u85 85),Z1438,Z1438⟩,⟨Z2688,(R Z7647 u28 28),Z2688,Z2688⟩,Z3716,(R (R Z5114 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5499,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1978,Z6631,Z1978,Z1978⟩,(R u127 Z3062 127),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u15 Z734 15),(R (R Z5767 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2242,(R (R Z6835 u94 94) u110 110),Z2242,Z2242⟩,(R u127 Z3253 127),(R (R (R Z4774 u36 36) u72 72) u100 100)⟩,⟨⟨Z1129,(R Z6024 u118 118),Z1129,Z1129⟩,⟨(R u49 Z2524 49),Z7357,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3553,(R Z4963 u76 76)⟩,⟨⟨Z1504,(R (R Z6450 u28 28) u94 94),Z1504,Z1504⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7693 u94 94) u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3759,(R (R (R Z5153 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5230 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6500 u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2891,(R Z7765 u110 110),Z2891,Z2891⟩,Z3847⟩,⟨⟨Z459,(R (R (R Z5548 u36 36) u90 90) u100 100),Z459,Z459⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6676 u110 110),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,Z3121,Z4504⟩,⟨⟨(R u15 Z763 15),Z5833,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2318,(R (R Z7071 u85 85) u94 94),Z2318,Z2318⟩,(R u127 Z3291 127),(R Z4832 u72 72)⟩,⟨⟨Z1260,(R Z6163 u118 118),Z1260,Z1260⟩,⟨(R u113 Z2575 113),(R Z7476 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3632,(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5418 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1765,(R Z6556 u110 110),Z1765,Z1765⟩,(R u113 Z2946 113),Z3885⟩,⟨⟨Z567,Z5647,Z567,Z567⟩,⟨(R u106 Z2165 106),(R Z6736 u28 28),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3175,Z4720⟩,⟨⟨Z948,Z5871,Z948,Z948⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7120 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3326,(R (R (R Z4865 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1364 u28 28),Z6275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2647,(R Z7627 u110 110),Z2647,Z2647⟩,Z3680,(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z5453,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R Z1893 u38 38),Z6603,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u106 Z3005 106),(R (R (R Z4152 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z660 79),(R (R Z5715 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2198,Z6808,Z2198,Z2198⟩,(R u63 Z3232 63),(R (R Z4756 u72 72) u78 78)⟩,⟨⟨(R u82 Z1000 82),Z5995,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2502 u110 110),(R Z7321 u94 94),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3458,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R (R Z1446 u76 76) u90 90),(R (R Z6336 u85 85) u110 110),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2697 u100 100),(R (R Z7669 u28 28) u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3726,(R Z5126 u78 78)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z5504,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z2002,(R Z6639 u110 110),Z2002,Z2002⟩,Z3085,(R (R (R Z4384 u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z743 79),(R (R Z5777 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2261,(R Z6861 u118 118),Z2261,Z2261⟩,(R u127 Z3258 127),(R Z4800 u72 72)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),Z6108,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u113 Z2528 113),(R Z7390 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3566,(R (R (R Z4981 u36 36) u76 76) u100 100)⟩,⟨⟨Z1512,(R Z6459 u28 28),Z1512,Z1512⟩,⟨(R u63 Z2814 63),(R (R Z7716 u94 94) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764,(R Z5168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5248 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6524 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2908 u88 88) u118 118),Z3860⟩,⟨⟨(R Z481 u42 42),(R Z5563 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z2105 u42 42),Z6687,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3127 63),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u15 Z767 15),Z5853,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2345 u110 110),(R Z7108 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3295 127),(R Z4837 u72 72)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z6244,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2595 49),(R (R Z7567 u28 28) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3639,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5427 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1788 u36 36),(R Z6564 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2958 113),(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R Z588 u28 28),(R (R Z5668 u36 36) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u106 Z2172 106),Z6747,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3195,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R Z964 u81 81),Z5942,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7125 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3359,(R Z4882 u72 72)⟩,⟨⟨Z1376,Z6284,Z1376,Z1376⟩,⟨Z2669,(R (R Z7635 u28 28) u94 94),Z2669,Z2669⟩,Z3691,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5465 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u102 Z1899 102),Z6612,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3024 63),(R Z4180 u78 78)⟩,⟨⟨(R Z692 u6 6),Z5748,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z2214,(R (R Z6818 u28 28) u94 94),Z2214,Z2214⟩,(R u63 Z3239 63),(R (R Z4763 u72 72) u78 78)⟩,⟨⟨(R u82 Z1010 82),Z6004,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u49 Z2509 49),(R Z7330 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3465,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨Z1471,(R Z6347 u85 85),Z1471,Z1471⟩,⟨(R u49 Z2706 49),(R Z7679 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3737,(R Z5136 u78 78)⟩⟩,⟨⟨⟨(R u24 Z373 24),Z5508,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z2027,(R Z6647 u118 118),Z2027,Z2027⟩,(R Z3096 u28 28),(R Z4420 u90 90)⟩,⟨⟨(R u79 Z747 79),(R (R Z5783 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2269 106),(R Z6872 u118 118),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u127 Z3262 127),(R Z4810 u72 72)⟩,⟨⟨(R u24 Z1189 24),(R Z6124 u28 28),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2535 113),Z7396,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3578,(R Z5001 u76 76)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R Z6472 u28 28),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7724 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774,(R Z5187 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5271 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2912,Z3866⟩,⟨⟨(R u15 Z518 15),(R Z5581 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u106 Z2110 106),(R Z6700 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3152 127),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5859,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2358,(R Z7112 u28 28),Z2358,Z2358⟩,(R u127 Z3299 127),(R (R (R Z4849 u36 36) u72 72) u100 100)⟩,⟨⟨Z1295,Z6256,Z1295,Z1295⟩,⟨(R u49 Z2610 49),(R Z7581 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3645,(R Z5054 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R Z5433 u36 36) u100 100),Z146,Z146⟩,⟨(R Z1812 u100 100),Z6584,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2986 u42 42),(R Z4100 u76 76)⟩,⟨⟨Z618,Z5702,Z618,Z618⟩,⟨(R u106 Z2182 106),(R Z6768 u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3200,(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R Z969 u81 81),(R Z5971 u85 85),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2465,Z7151,Z2465,Z2465⟩,Z3420,(R Z4897 u72 72)⟩,⟨⟨Z1393,Z6292,Z1393,Z1393⟩,⟨Z2678,(R (R (R Z7639 u28 28) u94 94) u110 110),Z2678,Z2678⟩,Z3697,(R (R (R (R Z5105 u36 36) u78 78) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5471 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6620,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,(R u127 Z3051 127),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R Z697 u6 6),(R (R Z5763 u36 36) u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z2237,(R (R Z6825 u28 28) u110 110),Z2237,Z2237⟩,(R u127 Z3249 127),(R (R Z4767 u72 72) u78 78)⟩,⟨⟨(R Z1021 u88 88),(R Z6016 u110 110),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u49 Z2515 49),(R Z7340 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3517,(R Z4954 u76 76)⟩,⟨⟨(R Z1496 u94 94),Z6428,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7684 u28 28) u110 110),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3746,(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5524 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2039,Z6656,Z2039,Z2039⟩,Z3108,Z4456⟩,⟨⟨(R u79 Z753 79),(R (R Z5787 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6881 u118 118),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u63 Z3267 63),(R (R Z4814 u72 72) u90 90)⟩,⟨⟨(R u24 Z1199 24),Z6136,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u49 Z2542 49),(R (R Z7427 u28 28) u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3596,(R Z5010 u76 76)⟩,⟨⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6480 u28 28) u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2852 127),(R (R Z7730 u94 94) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810,(R Z5208 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5221,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1629 u28 28),(R Z6492 u28 28),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u24 Z2872 24),(R Z7761 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3823⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z2058 102),(R Z6668 u118 118),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3117,Z4484⟩,⟨⟨(R u15 Z760 15),Z5826,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2304,Z7065,Z2304,Z2304⟩,(R u63 Z3272 63),(R (R Z4825 u72 72) u90 90)⟩,⟨⟨Z1235,(R Z6156 u110 110),Z1235,Z1235⟩,⟨(R u113 Z2569 113),(R (R Z7449 u85 85) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3618,(R (R (R Z5018 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5276 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6547,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u49 Z2932 49),Z3880⟩,⟨⟨(R u79 Z555 79),(R (R Z5614 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2125,(R Z6711 u118 118),Z2125,Z2125⟩,(R u127 Z3164 127),Z4704⟩,⟨⟨Z917,Z5868,Z917,Z917⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7117 u28 28),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3322,(R (R (R Z4862 u36 36) u72 72) u100 100)⟩,⟨⟨Z1341,Z6268,Z1341,Z1341⟩,⟨(R u113 Z2633 113),Z7594,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3665,(R (R Z5088 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5450,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1871,(R Z6596 u118 118),Z1871,Z1871⟩,(R u106 Z2997 106),(R (R Z4136 u78 78) u90 90)⟩,⟨⟨(R u15 Z634 15),(R (R Z5712 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2189,(R Z6790 u85 85),Z2189,Z2189⟩,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R Z4753 u72 72) u78 78)⟩,⟨⟨(R u24 Z989 24),(R Z5988 u94 94),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2479,Z7171,Z2479,Z2479⟩,Z3452,(R Z4902 u72 72)⟩,⟨⟨(R (R Z1441 u76 76) u90 90),(R Z6319 u85 85),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2691,(R Z7655 u28 28),Z2691,Z2691⟩,Z3719,(R Z5115 u78 78)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5500,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1989,Z6632,Z1989,Z1989⟩,(R u127 Z3063 127),Z4356⟩,⟨⟨(R u15 Z737 15),(R (R Z5774 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2248,(R Z6836 u94 94),Z2248,Z2248⟩,(R u127 Z3254 127),(R Z4782 u72 72)⟩,⟨⟨(R u24 Z1130 24),Z6027,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u113 Z2525 113),(R Z7358 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3560,(R Z4964 u76 76)⟩,⟨⟨Z1506,(R (R Z6452 u28 28) u94 94),Z1506,Z1506⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7701 u94 94) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3760,(R (R (R Z5154 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5232 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1657 u88 88),(R Z6515 u94 94),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2902,(R (R Z7849 u110 110) u118 118),Z2902,Z2902⟩,Z3848⟩,⟨⟨Z460,(R (R (R Z5549 u36 36) u90 90) u100 100),Z460,Z460⟩,⟨Z2083,Z6679,Z2083,Z2083⟩,Z3122,Z4508⟩,⟨⟨(R u15 Z764 15),Z5834,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2342 u110 110),(R Z7081 u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3292 127),(R Z4834 u72 72)⟩,⟨⟨Z1277,(R Z6164 u118 118),Z1277,Z1277⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7479 u85 85) u110 110),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3633,(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5419 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1783,Z6559,Z1783,Z1783⟩,(R u113 Z2947 113),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨Z576,Z5651,Z576,Z576⟩,⟨(R u106 Z2166 106),(R Z6737 u94 94),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3177,(R (R (R Z4733 u72 72) u76 76) u78 78)⟩,⟨⟨Z949,Z5890,Z949,Z949⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7121 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3327,(R (R (R Z4866 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z1366 u28 28),Z6276,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2654,(R Z7630 u118 118),Z2654,Z2654⟩,Z3686,(R (R (R Z5092 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R Z5454 u36 36) u100 100),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100)⟩,⟨(R Z1894 u38 38),Z6604,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u106 Z3008 106),(R Z4160 u78 78)⟩,⟨⟨Z678,(R (R Z5716 u36 36) u100 100),Z678,Z678⟩,⟨Z2203,(R Z6814 u110 110),Z2203,Z2203⟩,(R u63 Z3233 63),(R (R Z4757 u72 72) u78 78)⟩,⟨⟨Z1004,Z5996,Z1004,Z1004⟩,⟨(R Z2503 u110 110),Z7322,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3460,(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100)⟩,⟨⟨Z1452,(R Z6340 u85 85),Z1452,Z1452⟩,⟨(R Z2698 u100 100),(R Z7672 u28 28),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3729,(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R u24 Z359 24),Z5505,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z2004,(R Z6640 u110 110),Z2004,Z2004⟩,(R Z3093 u28 28),(R Z4392 u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R Z5779 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6862,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u127 Z3259 127),(R Z4801 u72 72)⟩,⟨⟨(R Z1180 u88 88),(R Z6111 u85 85),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2531 113),(R Z7392 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572,(R Z4990 u76 76)⟩,⟨⟨Z1513,(R Z6460 u28 28),Z1513,Z1513⟩,⟨(R u63 Z2826 63),(R Z7717 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765,(R Z5169 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z5255,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6527 u94 94) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2909 u88 88) u118 118),Z3861⟩,⟨⟨(R Z483 u42 42),(R Z5573 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z2107 u42 42),(R Z6692 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3128 63),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u15 Z768 15),Z5854,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2347,(R Z7109 u28 28),Z2347,Z2347⟩,(R u127 Z3296 127),(R (R (R Z4839 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z6248 u28 28),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2596 49),(R Z7573 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3641,(R Z5051 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5428 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1789 u36 36),Z6567,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2961,(R Z4076 u76 76)⟩,⟨⟨(R Z589 u28 28),(R (R Z5669 u36 36) u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u106 Z2176 106),(R Z6764 u85 85),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3196,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R Z965 u81 81),Z5959,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7126 u94 94) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3412,(R Z4890 u72 72)⟩,⟨⟨Z1389,(R Z6287 u118 118),Z1389,Z1389⟩,⟨(R Z2670 u36 36),(R (R Z7636 u28 28) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3692,(R (R Z5102 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5467 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u102 Z1900 102),(R Z6615 u110 110),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3025 63),(R Z4184 u78 78)⟩,⟨⟨(R Z693 u6 6),Z5750,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z2217,(R Z6821 u28 28),Z2217,Z2217⟩,(R u63 Z3242 63),(R (R Z4764 u72 72) u78 78)⟩,⟨⟨(R u82 Z1011 82),Z6007,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u49 Z2510 49),(R (R Z7332 u28 28) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3467,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z1492,(R Z6404 u28 28),Z1492,Z1492⟩,⟨(R u49 Z2707 49),(R (R Z7680 u28 28) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3741,(R Z5137 u78 78)⟩⟩,⟨⟨⟨Z406,(R (R (R Z5511 u36 36) u90 90) u100 100),Z406,Z406⟩,⟨Z2029,(R Z6648 u118 118),Z2029,Z2029⟩,(R Z3097 u28 28),Z4424⟩,⟨⟨(R u79 Z748 79),(R (R Z5784 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2271 106),Z6873,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u127 Z3263 127),(R Z4811 u72 72)⟩,⟨⟨(R u24 Z1190 24),(R Z6128 u94 94),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u113 Z2537 113),(R Z7413 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3589,(R (R (R Z5002 u36 36) u76 76) u100 100)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R Z6474 u28 28),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2841 127),(R (R Z7725 u94 94) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793,(R Z5188 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5272 u36 36) u100 100),Z88,Z88⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6536,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2920 49),Z3868⟩,⟨⟨(R u15 Z519 15),(R Z5585 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u106 Z2112 106),(R Z6703 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3153 127),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5860,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2364,(R Z7113 u28 28),Z2364,Z2364⟩,(R u127 Z3300 127),(R Z4855 u72 72)⟩,⟨⟨Z1298,Z6260,Z1298,Z1298⟩,⟨(R u113 Z2621 113),(R (R Z7584 u94 94) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3647,(R Z5056 u76 76)⟩⟩,⟨⟨⟨Z149,Z5439,Z149,Z149⟩,⟨(R Z1813 u100 100),(R Z6587 u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2989 u42 42),(R Z4104 u76 76)⟩,⟨⟨(R u15 Z620 15),Z5706,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6769,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3201,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨Z970,Z5980,Z970,Z970⟩,⟨Z2466,Z7157,Z2466,Z2466⟩,Z3432,(R Z4898 u72 72)⟩,⟨⟨Z1425,(R (R Z6304 u28 28) u85 85),Z1425,Z1425⟩,⟨Z2680,(R (R Z7640 u28 28) u94 94),Z2680,Z2680⟩,Z3699,(R (R Z5110 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5472 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z6623 u118 118),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,(R u127 Z3056 127),Z4240⟩,⟨⟨(R u15 Z727 15),(R (R Z5764 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2238,(R Z6826 u28 28),Z2238,Z2238⟩,(R u127 Z3250 127),(R (R Z4770 u72 72) u90 90)⟩,⟨⟨(R Z1045 u22 22),Z6019,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u49 Z2516 49),(R Z7346 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3524,(R Z4955 u76 76)⟩,⟨⟨(R (R Z1497 u85 85) u94 94),(R Z6436 u110 110),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2774 u38 38),(R (R Z7687 u28 28) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3747,(R (R (R Z5149 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5529 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2040,(R Z6660 u110 110),Z2040,Z2040⟩,Z3111,Z4460⟩,⟨⟨(R u79 Z755 79),(R (R Z5788 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2295,Z6882,Z2295,Z2295⟩,(R u63 Z3268 63),(R (R Z4815 u72 72) u90 90)⟩,⟨⟨(R u24 Z1200 24),Z6139,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u49 Z2544 49),(R (R Z7429 u28 28) u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613,(R (R (R Z5013 u36 36) u76 76) u100 100)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R Z6483 u28 28),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2855,Z7743,Z2855,Z2855⟩,Z3811,Z5209⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16918 ok16918)
