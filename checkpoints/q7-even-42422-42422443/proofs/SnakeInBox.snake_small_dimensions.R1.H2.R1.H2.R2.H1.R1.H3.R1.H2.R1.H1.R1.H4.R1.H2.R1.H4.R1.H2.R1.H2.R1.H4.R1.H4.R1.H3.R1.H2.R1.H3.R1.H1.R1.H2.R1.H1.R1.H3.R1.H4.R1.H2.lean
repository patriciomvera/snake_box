import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s36267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 9003001991155533185062) (lf 57349)) (node (lf 88859811120685952352403462) (lf 963877534855512118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716465226540220432) (lf 1135020364117164072) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856946281) (lf 14966161488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187977) (lf 3506545) (lf 8117540277710028996676) (lf 1187977)) (node (lf 102816619602099) (lf 8043483056850111528976) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 7600977388355065577518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 8560036924712169029644) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 1134996725959720976) (lf 9731956877) (lf 9731956877)) (node (lf 516155) (lf 1080943082922999824) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 9150512914241415659596) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619436) (lf 1098959680723943444) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6107389979) (lf 113260637044780) (lf 6107389979) (lf 6107389979)) (node (lf 120410282221707) (lf 8043708243428550230044) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129454243881) (lf 122605479264276) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473693) (lf 13556596792) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3391829) (lf 909834881834975288) (lf 1597575)) (node (lf 1400875) (lf 1080971125435793466) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 95663149137964) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 7231790284410349322248) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 3391869) (lf 9003002008747719229510) (lf 15944059559941)) (node (lf 12148170901) (lf 819734300642869264) (lf 12148170901) (lf 12148170901)) (node (lf 67626206978075) (lf 7896125296833490157620) (lf 67626206978075) (lf 67626206978075)) (node (lf 2039929) (lf 882782500026875916) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 918823944650850332) (lf 12013756563) (lf 12013756563)) (node (lf 11953868503918561476612) (lf 85767544438812) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 876647) (lf 1117005965339295822) (lf 876647) (lf 876647)) (node (lf 14093889000144529899582) (lf 1098959680724140052) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 51129237020685) (lf 138549404860460) (lf 51129237020685) (lf 51129237020685)) (node (lf 42336231399437) (lf 98959536521256) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 14967046232) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 134153572876356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 990907372917112888) (lf 13221568645)) (node (lf 1351139264859291660) (lf 963883583041880142) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 64327672078421) (lf 1080963973643681836) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306159701) (lf 134149546344456) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112710479126669) (lf 107214061027363) (lf 9003056054142271029322) (lf 112710479126669)) (node (lf 135252212498582) (lf 7527082309176361648144) (lf 135252212498582) (lf 135252212498582)) (node (lf 9224371956933029675210) (lf 9150548929844295155764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554777) (lf 9002956940865608237068) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12147925139) (lf 107214061027368) (lf 12147925139) (lf 12147925139)) (node (lf 13893165191) (lf 1116978477548273692) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1135039055815114836) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 14832345229) (lf 963877534318641198) (lf 14832345229) (lf 14832345229)) (node (lf 121509793849485) (lf 819754091852234792) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930661) (lf 1004418177570586674) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277107) (lf 15570108496) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 909834882237677636) (lf 13355786375)) (node (lf 131403384938639) (lf 1135024766928781398) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587159) (lf 117653516222508) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028083) (lf 91268860657676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 878300893047848976) (lf 9002984000946279481426) (lf 13892722831)) (node (lf 16845856947) (lf 9297996761853464100880) (lf 16845856947) (lf 16845856947)) (node (lf 8389369941) (lf 1116992771199762486) (lf 8389369941) (lf 8389369941)) (node (lf 8255266875) (lf 118757188632596) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429905047) (lf 131948912074792) (lf 14429905047) (lf 14429905047)) (node (lf 127556637982856) (lf 819740899725983772) (lf 127556637982856) (lf 127556637982856)) (node (lf 7047274567) (lf 14966423564) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 120957688315946) (lf 3178765) (lf 3178765))) (node (node (lf 122056126677134) (lf 107214463991860) (lf 122056126677134) (lf 122056126677134)) (node (lf 131405532717199) (lf 1116992771199516712) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 1099000917779185732) (lf 7584210991) (lf 7584210991)) (node (lf 3473723) (lf 134155988795496) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 9002956957358282653738) (lf 90119)) (node (lf 1035927981531652258) (lf 1080971125167358006) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026200147) (lf 136347495596072) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129722695761) (lf 122609640243282) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033517067) (lf 3309941) (lf 990899677409542212) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 79167790317584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882133) (lf 1116988373153251374) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 909804095509299212) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 85764860043292) (lf 1543675923) (lf 1543675923)) (node (lf 565315) (lf 9150548910053085855760) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1117004865827668044) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 7748515297854340235284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127515) (lf 5637693484) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478226456770) (lf 963856087936303132) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282196226605860044900) (lf 122605479493652) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 14764703800) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3408215) (lf 990899676335603768) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 927853684363739212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 837768490630152236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 93467615510536) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217707533) (lf 3506557) (lf 1044946171204337738) (lf 42334217707533)) (node (lf 134152566751380) (lf 79170474704912) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696388745191374874) (lf 9298077846437966217268) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 70926621122665) (lf 909804095912099852) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1220629) (lf 1220629)) (node (lf 15369609413) (lf 1116978477548240924) (lf 15369609413) (lf 15369609413)) (node (lf 1892581) (lf 8855419053356566134862) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 945837292856688660) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875817996) (lf 819750800632234030) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 51132727140421) (lf 113254932512808) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449960523) (lf 1826924) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 120959567364166) (lf 3326251) (lf 3326251)))) (node (node (node (lf 882786900221427845) (lf 3440993) (lf 120953527566392) (lf 882786900221427845)) (node (lf 11142328850567594852366) (lf 1080977173353726030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610133) (lf 102260219002924) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867109) (lf 74772159856648) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 918813498284261508) (lf 119859854393379) (lf 1098993765584617552) (lf 918813498284261508)) (node (lf 66524279136297) (lf 8043591143241168617488) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 9150666023434607001652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905708437736) (lf 990868891083964428) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 810733704834072708) (lf 107214597963816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 14564253893) (lf 783712102706954268) (lf 14564253893) (lf 14564253893)) (node (lf 7315726437) (lf 122605479125012) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 120957419880486) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 1080971124630487086) (lf 270351) (lf 270351)) (node (lf 112713499443340) (lf 98961684070440) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129722466349) (lf 122609103093816) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424565) (lf 120960372670546) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 909834884116725828) (lf 13355901063)) (node (lf 16174669969) (lf 1135026965952036954) (lf 16174669969) (lf 16174669969)) (node (lf 12618104419557713788950) (lf 138546787287084) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139104933028021) (lf 107761535320076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706439) (lf 878304191582781456) (lf 9003056058540317540434) (lf 13892706439)) (node (lf 1126002723126591642) (lf 8043699229632225706000) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 918836584202731578) (lf 8389369885) (lf 8389369885)) (node (lf 16980599003) (lf 134150351650836) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563844233) (lf 138551552344104) (lf 14563844233) (lf 14563844233)) (node (lf 1663051) (lf 7527109337371195686940) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1004413776973873164) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 107764085456946) (lf 3375377) (lf 3375377))) (node (node (lf 1335331) (lf 1080971125033140276) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 981886979388424232) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 1004421477447696454) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 891803990382542886) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 7748515314347014651954) (lf 1106053)) (node (lf 31338833174537) (lf 918841538850160698) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 1080983764853276712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209296) (lf 1099000919121363032) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624254603) (lf 3424633) (lf 945864778902536262) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 918813493921382416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885015) (lf 9150404814656219037748) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 76973062160396) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 783715955829489692) (lf 5570256915) (lf 5570256915)) (node (lf 1614019) (lf 9150666003643397701648) (lf 1614019) (lf 1614019)) (node (lf 1585337443753328720) (lf 8855419052257054507084) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 139105000128732) (lf 9002893894868871446548) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698111115) (lf 119857706909740) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478159274122) (lf 1134992876326518812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860028456) (lf 14966734898) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162407) (lf 108864805060676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3211609) (lf 990902974870536248) (lf 872488965)) (node (lf 837765199679471754) (lf 963882483530252364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369429) (lf 963869282075574316) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 108860778528776) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017453136398098442) (lf 3408255) (lf 945866979670638666) (lf 81000834017453136398098442)) (node (lf 93696104730989123407855638) (lf 1134986279256424464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 9150512901047276126260) (lf 121510733439131) (lf 121510733439131)) (node (lf 66527500640313) (lf 909804097791148044) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46731190509573) (lf 1116999920441557020) (lf 46731190509573) (lf 46731190509573)) (node (lf 1630279) (lf 819740897712635932) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 981902372551442516) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 9002983966861419020308) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361557) (lf 918841538044854318) (lf 10537361557) (lf 10537361557)) (node (lf 51132727140365) (lf 131948911886376) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 1099000915765919782) (lf 16040943787) (lf 16040943787)) (node (lf 3506477) (lf 118760812511306) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 134148204101688) (lf 2617319431)) (node (lf 11745452175) (lf 119859854393428) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 963882476215304236) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 9002893888271801679880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 107212047712272) (lf 1098997064119550032) (lf 1171471)) (node (lf 1405189058262892584) (lf 7527091316375616405520) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8389369947) (lf 7600977392753112088630) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 113260637044776) (lf 1237139) (lf 1237139)) (node (lf 14564253833) (lf 7600869292068403839004) (lf 14564253833) (lf 14564253833)) (node (lf 7315693637) (lf 14966390792) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 97867943788586) (lf 3350935) (lf 3350935))) (node (node (lf 516111) (lf 1135014320159031342) (lf 516111) (lf 516111)) (node (lf 44535523139655) (lf 1116991671687872552) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016382146554406048989228) (lf 14966161464) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506487) (lf 120960775323736) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188959098322862084) (lf 3260781) (lf 990899676335702084) (lf 1188959098322862084)) (node (lf 32439284441139) (lf 702640709391581200) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415315) (lf 1135026961187029036) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513076) (lf 115458116829196) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18143082815497) (lf 107212048072720) (lf 1098999263142969436) (lf 18143082815497)) (node (lf 12550840477) (lf 927820693713305616) (lf 12550840477) (lf 12550840477)) (node (lf 68725718491165) (lf 1135009369000935482) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250203) (lf 7231925398996240449556) (lf 16846250203) (lf 16846250203))) (node (node (lf 14496743560) (lf 98960543219756) (lf 14496743560) (lf 14496743560)) (node (lf 99740291233317385855918146) (lf 918820091528314908) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 122604942622732) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 115460666966066) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 44535523155985) (lf 112155823800360) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 1004421477716131914) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 1098969576328593446) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 990889780731052082) (lf 1597573)) (node (lf 1333096278779019272) (lf 107214866645050) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 102158438020456222074355730) (lf 1135043453861691432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 6124949611188743929864) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 3539321) (lf 8117513257211776352326) (lf 13624369291)) (node (lf 64324987412501) (lf 1116971880478474256) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 9150422829054728552500) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 882782498147827724) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 810733698323644444) (lf 1613893) (lf 1613893)) (node (lf 1585337443484827680) (lf 9298276018015710412876) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1007735) (lf 9002920916466635718676) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 131948912074796) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928820162635) (lf 9150666010240467468316) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803301) (lf 14966931530) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375401) (lf 118760409858116) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 127550328799288) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1117004870861127756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 1135006070465789996) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 118756383326216) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 3539327) (lf 9002983996548232970314) (lf 112709673787531)) (node (lf 135801968320663) (lf 783705505637187600) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 1080962874132299828) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643491687329514818043960) (lf 76973062357004) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182981059645553156114) (lf 10939105320) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12027736546106338197510) (lf 85767544471580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892515) (lf 1080983764853276756) (lf 1892515) (lf 1892515)) (node (lf 1056889) (lf 93469628776486) (lf 1056889) (lf 1056889))) (node (node (lf 14832345243) (lf 95668451049518) (lf 14832345243) (lf 14832345243)) (node (lf 59928551661581) (lf 918829986595848232) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126030764498567338) (lf 1004410480989077554) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457327) (lf 134153975529546) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 7969885260326791331908) (lf 4765048839)) (node (lf 16040452239) (lf 138551552344148) (lf 16040452239) (lf 16040452239)) (node (lf 102762974726246480931749908) (lf 1135019264605519916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434676557187077582258228) (lf 9003001974662858768392) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 127550597431376) (lf 5301985295)) (node (lf 11585104751532957909018) (lf 7527109330774125920272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398294557) (lf 9150503894947532996662) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 117660831105064) (lf 12282159251) (lf 12282159251)) (node (lf 15637979273) (lf 9150395794262824747036) (lf 15637979273) (lf 15637979273)) (node (lf 16443547845) (lf 1004418174752014344) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 111062083518506) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 878304193998700596) (lf 1826971) (lf 1826971)) (node (lf 12322920481182758551566) (lf 100061195714600) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 1004418178778546244) (lf 1957999) (lf 1957999)) (node (lf 3326265) (lf 127558113624156) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1188972292932182020) (lf 3375473) (lf 8117513256112264724548) (lf 1188972292932182020)) (node (lf 63225878437907) (lf 7526974222785304559632) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116066455) (lf 7527082325669036064814) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982748852) (lf 9396125708) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10035389073414974177288) (lf 981891930814890000) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2072757) (lf 9150512881256066826256) (lf 2072757) (lf 2072757)) (node (lf 139103053766813) (lf 927853679062138956) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 81369229623316) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 102265520603180) (lf 1946378251) (lf 1946378251)) (node (lf 120410416455883) (lf 9150503880653881835548) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 11946262578) (lf 3293461) (lf 3293461))) (node (node (lf 30239724216359) (lf 878304194132918326) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965261) (lf 1135019264605519912) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 122609640030288) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 891803991053746214) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1044926380263669798) (lf 90117)) (node (lf 100617059360903) (lf 981884785264377910) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 117653516222504) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 134155384815696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1138699) (lf 3539313) (lf 972885278900027460) (lf 1138699)) (node (lf 133602945179827) (lf 8855139796094808195088) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 918829987132964910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 6567806579146423091212) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 1135014318145765392) (lf 9731940489) (lf 9731940489)) (node (lf 516151) (lf 1116971880478834704) (lf 516151) (lf 516151)) (node (lf 1135028616763637916) (lf 963882476215369804) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14020102025499227619420) (lf 7305793440084505690132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361555) (lf 113262784528428) (lf 10537361555) (lf 10537361555)) (node (lf 129206375243915) (lf 8855364982673246896156) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528037642341) (lf 1004418175557320724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 655416) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3424597) (lf 107757508788280) (lf 1204363)) (node (lf 32438747504683) (lf 1116999922454822970) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380672499858) (lf 1080959575597105196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896979) (lf 7748299118475156291592) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740152582149) (lf 3416479) (lf 945866977925791818) (lf 24740152582149)) (node (lf 16443154611) (lf 837748699420786704) (lf 16443154611) (lf 16443154611)) (node (lf 67626072694859) (lf 8043699249423435006004) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393833) (lf 9002893890470824935436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 918841536836894748) (lf 14161240211) (lf 14161240211)) (node (lf 11953940561512599404548) (lf 963856087935942684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942183) (lf 1135020364117213262) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 7969939277134040809492) (lf 2056439) (lf 2056439))) (node (node (lf 10477894764999764770828) (lf 138551552344108) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59929625469003) (lf 100059182366760) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 14967079004) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 13288210502) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 1098993765584617528) (lf 10000375941)) (node (lf 164933992292364) (lf 981897981551394894) (lf 164933992292364) (lf 164933992292364)) (node (lf 51133264076821) (lf 1116992771199516716) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306159669) (lf 747672308692598792) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 112710479093893) (lf 107214866432035) (lf 1098989367538319434) (lf 112710479093893)) (node (lf 1107986125593821334) (lf 7600869285471334072336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191345281055680184474) (lf 8855419039062914973748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456473) (lf 8117540246923703418892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312389) (lf 98966985670696) (lf 10537312389) (lf 10537312389)) (node (lf 15503909063) (lf 1134992876326191132) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 1135043453861691476) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 11140726822) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 981880387217866798) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793800333) (lf 837768490630152232) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722662957) (lf 1099000916571226162) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309875) (lf 884816) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 7748542345840383574084) (lf 11208351879)) (node (lf 1071952929991475342) (lf 1080983770423492698) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 119852807913516) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641320629) (lf 93467883945996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 8560280157574954451026) (lf 11745222795)) (node (lf 12550758555) (lf 7600977371862391160848) (lf 12550758555) (lf 12550758555)) (node (lf 6241820701) (lf 9150666024534118629430) (lf 6241820701) (lf 6241820701)) (node (lf 8255135803) (lf 120956211920916) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659209) (lf 131954482479144) (lf 10134659209) (lf 10134659209)) (node (lf 1044953874094915720) (lf 8855256896282189807644) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7047274535) (lf 122604942196748) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 127554758180906) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 963877534721294388) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 1135007169977434152) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960527) (lf 1004413780866187334) (lf 7449960527) (lf 7449960527)) (node (lf 3506491) (lf 16375513196) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 8117540263416377835562) (lf 155655)) (node (lf 1035923583015338118) (lf 1116992774085738550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63227623530515) (lf 138546787287080) (lf 63227623530515) (lf 63227623530515)) (node (lf 70926084153425) (lf 1099000918718709842) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9597722763) (lf 3252619) (lf 9003002007648207601732) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 810727101253877776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901719) (lf 1135002771931168814) (lf 8120901719) (lf 8120901719)) (node (lf 113038991888536552793096246) (lf 76971183112204) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1812111379) (lf 89620667007004) (lf 1812111379) (lf 1812111379)) (node (lf 581699) (lf 9298122862643030704144) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 1135019264605585484) (lf 1827023) (lf 1827023)) (node (lf 16980599029) (lf 7969876226739257507860) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627475) (lf 13086916652) (lf 12550627475) (lf 12550627475)) (node (lf 8043708269824413548682) (lf 981870486714220572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282160193960349040680) (lf 1099000914557960212) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473695) (lf 15570108472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3424599) (lf 107759387836472) (lf 1597587)) (node (lf 102816082649227) (lf 927853686511222860) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076883) (lf 918833285130780716) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147))) (node (node (lf 42334217805837) (lf 3539325) (lf 111057922818122) (lf 42334217805837)) (node (lf 1499191) (lf 963849490866208784) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191309338) (lf 927840484922605620) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 66528306077785) (lf 7748542315054057996300) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29139004465171) (lf 981874339434151964) (lf 29139004465171) (lf 29139004465171)) (node (lf 13758931077) (lf 1134992876326158364) (lf 13758931077) (lf 13758931077)) (node (lf 1925349) (lf 9298140911126400680014) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 9002956945263654748180) (lf 2023647) (lf 2023647))) (node (node (lf 10478164980977407000588) (lf 878301994572759086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928820162629) (lf 5637505064) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266891) (lf 16376389748) (lf 8255266891) (lf 8255266891)) (node (lf 3375405) (lf 13288439878) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1098999263142838328) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1117005970372755534) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 1080966172666970156) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 1044909887320424456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918820095555379338) (lf 734172510832263184) (lf 990910671452045392) (lf 918820095555379338)) (node (lf 66524279119913) (lf 8855247882485865283600) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 9298239976024551850036) (lf 1810525) (lf 1810525)) (node (lf 136905708437720) (lf 9003001976861882023948) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 102265520603176) (lf 1237015) (lf 1237015)) (node (lf 15637995717) (lf 9297942725255005323292) (lf 15637995717) (lf 15637995717)) (node (lf 7852597349) (lf 122609103093823) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 1116988376039227438) (lf 221207) (lf 221207)) (node (lf 120960038027404) (lf 963869282075574312) (lf 120960038027404) (lf 120960038027404)) (node (lf 68726792429613) (lf 14965932088) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 127557442535506) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 9002920942854914785348) (lf 13356032135)) (node (lf 1974417) (lf 1117024662070427760) (lf 1974417) (lf 1974417)) (node (lf 12618104419557713690646) (lf 1080981565829988396) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905641205941) (lf 108861046964236) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 918841536031588368) (lf 1098993765584830546) (lf 13892968591)) (node (lf 1532085) (lf 8855355968876922372112) (lf 1532085) (lf 1532085)) (node (lf 68725718556749) (lf 8855355991966666555450) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980598971) (lf 7231871355800711905300) (lf 16980598971) (lf 16980598971))) (node (node (lf 10067542152) (lf 95668450738220) (lf 10067542152) (lf 10067542152)) (node (lf 50033081294923) (lf 837755298235498524) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 122604942393356) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 108863597101106) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 1116991674574110772) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 1080966172666970152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 1099000917913403462) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 91264834273318) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 9002893911361545863218) (lf 1138821)) (node (lf 57728185999399) (lf 927843788759089210) (lf 57728185999399) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 1117012562409111592) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132188991568) (lf 122610311331932) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11476787339) (lf 3449251) (lf 990900775847329862) (lf 11476787339)) (node (lf 1482805) (lf 927820693310341136) (lf 1482805) (lf 1482805)) (node (lf 1777879) (lf 9297978767246163886132) (lf 1777879) (lf 1777879)) (node (lf 16712130743) (lf 1098955282677432332) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 9298239956233342550032) (lf 1630403) (lf 1630403)) (node (lf 1585317652275527712) (lf 9298140910026889052236) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 1056891) (lf 7748524305053594992660) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 119859854393388) (lf 14698373275) (lf 14698373275)) (node (lf 1679437) (lf 9150548916650155622428) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1826872) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260711) (lf 111063828348996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 111057922768952) (lf 1409359877)) (node (lf 1053944579064422562) (lf 981896882039767116) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 981883680853491756) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 111059801817096) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017453136196747268) (lf 3441023) (lf 9002956974950468698186) (lf 81000834017453136196747268)) (node (lf 93696104730989123407757334) (lf 6641611572038928285712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 9298086853637220974644) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943320) (lf 9002920912068589207564) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630687948871) (lf 837755296490553372) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 1080981565829988436) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 8560280123490093989908) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 927837191689322542) (lf 121506572230805) (lf 121506572230805)) (node (lf 59928820162573) (lf 136347495268392) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250187) (lf 1004410480452206634) (lf 16846250187) (lf 16846250187)) (node (lf 3522861) (lf 120959835799626) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 7453376426261984362564) (lf 4764803079)) (node (lf 16040452267) (lf 131952334995540) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 981896874993221676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300533) (lf 945830694042075144) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3154255887) (lf 89619861700624) (lf 1044956066809086032) (lf 3154255887)) (node (lf 1531963) (lf 819734302656217104) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 918834385179476022) (lf 6241869853) (lf 6241869853)) (node (lf 8389615731) (lf 97866467393556) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237127) (lf 10939433000) (lf 1237127) (lf 1237127)) (node (lf 15637995657) (lf 810733700471226396) (lf 15637995657) (lf 15637995657)) (node (lf 7852564549) (lf 122604673761288) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 11408965674) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850932691550222) (lf 819754099167117364) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 61028331806791) (lf 1135006070465789992) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630434348) (lf 1004411581708681284) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522871) (lf 127557845188696) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 107759387934788) (lf 9740061023700435124228)) (node (lf 30240126951443) (lf 702640709660016656) (lf 30240126951443) (lf 30240126951443)) (node (lf 119311441748119) (lf 1117024657037197356) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863540) (lf 118756651761676) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 44531361882121) (lf 963859940119330832) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980074677) (lf 7896134284241535614992) (lf 16980074677) (lf 16980074677)) (node (lf 105181121517887267174711324) (lf 8855401027962940342330) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16846250171) (lf 7748434233061047418900) (lf 16846250171) (lf 16846250171))) (node (node (lf 14496727176) (lf 107214463729708) (lf 14496727176) (lf 14496727176)) (node (lf 99739700883462732043010058) (lf 7896125283639350624284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 1099000914021089292) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 118759201898546) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 1135006070465912884) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 963882476215304232) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 1004423676739420234) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 7748515307749944885286) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 9002956961756329164850) (lf 1138823)) (node (lf 1333122668064743462) (lf 963877535123947578) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 133605361377491) (lf 810743593928343596) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 630578718380752904) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624500363) (lf 3187075) (lf 9002956972751445442630) (lf 13624500363)) (node (lf 64325255864341) (lf 1134986279256391696) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 9297996781644673400884) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 7748515293456293724172) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 819740897712603164) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 963883575726997582) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 945837291111841812) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069845) (lf 131954482479148) (lf 51129237069845) (lf 51129237069845)) (node (lf 44535388921869) (lf 9298239962830412316700) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145189) (lf 655423) (lf 16175145189) (lf 16175145189)) (node (lf 3457321) (lf 120959433146436) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 7248412728) (lf 4630683653)) (node (lf 59926403964941) (lf 1135019264605519907) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 918834384642424876) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 120955406614536) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479093899) (lf 89619861889040) (lf 990902975944425546) (lf 112710479093899)) (node (lf 100617260679318) (lf 9297942718657935556624) (lf 100617260679318) (lf 100617260679318)) (node (lf 120410684874907) (lf 1116991671688134708) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445145505848) (lf 1098955282677628940) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981059645083369476) (lf 4496654376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12027736550504384708614) (lf 963856087935975452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 1117012562409111636) (lf 1990891) (lf 1990891)) (node (lf 1056881) (lf 97867675353126) (lf 1056881) (lf 1056881))) (node (node (lf 10537312397) (lf 95663149309998) (lf 10537312397) (lf 10537312397)) (node (lf 59929625468941) (lf 95663149137960) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930667) (lf 1004411580500721714) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 14093533264) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 8117459212916736180292) (lf 9597689991)) (node (lf 96218744414351) (lf 981902379597906006) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400518164) (lf 113255335444524) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434528969722038816768052) (lf 1044909887589253128) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 810727101253836816) (lf 1099005860212703312) (lf 9731956875)) (node (lf 11585104751532957843482) (lf 837748701165731856) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718605901) (lf 8855364996966898057270) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332443) (lf 111060607123476) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 119859854393384) (lf 14429642899) (lf 14429642899)) (node (lf 15638143113) (lf 9297969746852769595420) (lf 15638143113) (lf 15638143113)) (node (lf 134155989721284) (lf 1004423672310235144) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227913) (lf 11409162282) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 918841538447507508) (lf 1237135) (lf 1237135)) (node (lf 12322920481182758518798) (lf 963870381587218472) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211051) (lf 1004421477313478724) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 14764834908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9731907719) (lf 3408241) (lf 8560235113882099269700) (lf 9731907719)) (node (lf 92487031301390908245950482) (lf 7600761199080276983824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 810743596075876398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 134149814779916) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 1080953530431176720) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2072733) (lf 9298086833846011674640) (lf 2072733) (lf 2072733)) (node (lf 139103053652125) (lf 7896134317226884448332) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727732084845) (lf 945837291111645204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 107214866432044) (lf 3959660571) (lf 3959660571)) (node (lf 129206509478091) (lf 9298077833243826683932) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266164902) (lf 1004410478975811604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 134152364916786) (lf 3326229) (lf 3326229))) (node (node (lf 56628540137479) (lf 918841538581725238) (lf 56628540137479) (lf 56628540137479)) (node (lf 5436448785) (lf 113255335444520) (lf 5436448785) (lf 5436448785)) (node (lf 16040714415) (lf 122610042732624) (lf 16040714415) (lf 16040714415)) (node (lf 3227975) (lf 1098969576328790054) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 1098971775351849002) (lf 155653)) (node (lf 127005875364007) (lf 981891933365026870) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 119852807913512) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913489) (lf 1004421478253002834) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885787659) (lf 3178869) (lf 9002983993249698086980) (lf 2885787659)) (node (lf 133602945163411) (lf 9150287701274697891856) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 927837186387722286) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 765688906225369100) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724123619464) (lf 89620666974236) (lf 79724123619464) (lf 79724123619464)) (node (lf 516143) (lf 1134986279256752144) (lf 516143) (lf 516143)) (node (lf 138553297830044) (lf 981896874993287244) (lf 138553297830044) (lf 138553297830044)) (node (lf 14020102025499227553884) (lf 7453367392674450538516) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361547) (lf 5637505059) (lf 10537361547) (lf 10537361547)) (node (lf 129207314800843) (lf 9150512887853136592924) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454227497) (lf 1004421474092253204) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522845) (lf 14093533240) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3490133) (lf 945863679390810168) (lf 1335435)) (node (lf 58827831894059) (lf 1135009371618508858) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 1135002771930857516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 9002677715489687502856) (lf 7986896947) (lf 7986896947))) (node (node (lf 24740957921293) (lf 3441021) (lf 972888576092667978) (lf 24740957921293)) (node (lf 134702322573461) (lf 918813493921415184) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765696388745191374922) (lf 8855355988668131672116) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 66528440295513) (lf 7453376395475658784780) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 14161436819) (lf 14161436819)) (node (lf 11953940565910645915652) (lf 981870486713860124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942187) (lf 8855401038958056620110) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 810743601377476654) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132458688525) (lf 102258474057768) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 15571083368) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 115462009143366) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 990910671452045368) (lf 13221601413)) (node (lf 1433647) (lf 1080977167783411747) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 1135007169977434156) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 747672312182259720) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 702640716170477700) (lf 13086916643) (lf 972892974139195472) (lf 702640716170477700)) (node (lf 31339772813353) (lf 810727103401459728) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 9150566944242804670516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238745) (lf 972854492574449676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147990677) (lf 107214463729704) (lf 12147990677) (lf 12147990677)) (node (lf 14430036103) (lf 6641611578635998052380) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 9150666042126304673878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 115459861659686) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 981891932828155950) (lf 270363) (lf 270363)) (node (lf 120960038027460) (lf 918833285130780712) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727060930637) (lf 122608700391480) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 16375513168) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3260777) (lf 7969903274725300846660) (lf 13355835527)) (node (lf 1433745) (lf 1117012567442522202) (lf 1433745) (lf 1433745)) (node (lf 47834326425623) (lf 131948912214060) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 97865930522636) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 990907373990936658) (lf 13892706443)) (node (lf 16845856939) (lf 918813494458548240) (lf 16845856939) (lf 16845856939)) (node (lf 8389369933) (lf 9298239977124063477814) (lf 8389369933) (lf 8389369933)) (node (lf 16980599027) (lf 127553281785876) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563860629) (lf 136350381572136) (lf 14563860629) (lf 14563860629)) (node (lf 127557845958792) (lf 9150404801462079504412) (lf 127557845958792) (lf 127557845958792)) (node (lf 7986798663) (lf 1004410478438940684) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 134151828045866) (lf 3293453) (lf 3293453))) (node (node (lf 270365) (lf 981891933230809140) (lf 270365) (lf 270365)) (node (lf 999912930287337614) (lf 918836583665713192) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449927759) (lf 122608834707526) (lf 7449927759) (lf 7449927759)) (node (lf 3522875) (lf 801731996895559718) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 9003001993354556440618) (lf 155659)) (node (lf 1035927981061849222) (lf 1135007172595253302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026216531) (lf 1080981565829988392) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577312605488510992464) (lf 1004423677678944344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403029131) (lf 3277175) (lf 1098986069003436100) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 819734300642836496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901717) (lf 819754093865517108) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 990868890009927692) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 85766403620892) (lf 3422724115) (lf 3422724115)) (node (lf 614467) (lf 8855419019271705673744) (lf 614467) (lf 614467)) (node (lf 6241853521) (lf 8855401037858544992332) (lf 6241853521) (lf 6241853521)) (node (lf 16980599005) (lf 8117450179329202356244) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111123) (lf 117658683621420) (lf 14698111123) (lf 14698111123)) (node (lf 8634004080183119200394) (lf 1080949679992766492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757368004648) (lf 14966636582) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 884792) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 1098986069003108408) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 112161125466188) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369477) (lf 927840484519739436) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 9127264264) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 1098989367538090058) (lf 81000833945388945089052676)) (node (lf 31339772796967) (lf 1080943082922672144) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 8043708256622689763380) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 7969903243938975268876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190509587) (lf 981891931620196380) (lf 46731190509587) (lf 46731190509587)) (node (lf 15369543813) (lf 783712100156801052) (lf 15369543813) (lf 15369543813)) (node (lf 1990885) (lf 9150666037728258162766) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 8117540251321749930004) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875768844) (lf 837765199141748782) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535388872717) (lf 117653515894824) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 1004413778718703654) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 134153707094086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 127550597431352) (lf 1006706695)) (node (lf 91277957943849737030778894) (lf 1135020368882270286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 927853678659469356) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 1098953083654176776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918820095354028164) (lf 878287698908119056) (lf 1044953867785797712) (lf 918820095354028164)) (node (lf 1405189058262908980) (lf 9150395787665754980368) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6241869909) (lf 9298276004821570879540) (lf 6241869909) (lf 6241869909)) (node (lf 136905708339416) (lf 1098955282677858316) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5838659603) (lf 107214866432040) (lf 5838659603) (lf 5838659603)) (node (lf 13356277897) (lf 6862999529118679597084) (lf 13356277897) (lf 13356277897)) (node (lf 7047258181) (lf 1004379691844468744) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 11140956198) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 1116999921649516590) (lf 221199) (lf 221199)) (node (lf 990904631520952460) (lf 981883680853491752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 122609640030264) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 14093746258) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 945863679390908484) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 1135039060579942512) (lf 16107552912) (lf 16107552912)) (node (lf 12618104419007622332438) (lf 1117010363385823276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664461493) (lf 111060070252556) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 9003002018643323879512) (lf 7600842263877932630150)) (node (lf 1532061) (lf 9150503874056812068880) (lf 1532061) (lf 1532061)) (node (lf 51132995575837) (lf 8855364999165921312826) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315739) (lf 7748380189865518874644) (lf 16846315739) (lf 16846315739))) (node (node (lf 118757323341960) (lf 98959536521251) (lf 118757323341960) (lf 118757323341960)) (node (lf 58829979639883) (lf 8855274910680699322396) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257863) (lf 1004418175020449804) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 111062620389426) (lf 3440913) (lf 3440913))) (node (node (lf 352291) (lf 1116999922052169780) (lf 352291) (lf 352291)) (node (lf 5436465229) (lf 1116994970222805032) (lf 5436465229) (lf 5436465229)) (node (lf 16175194343) (lf 122609103142986) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 972868784883171366) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 8117459203021131530290) (lf 1204357)) (node (lf 57727112241161) (lf 927848738104918074) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 1117024657037197352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194345) (lf 134155384815724) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 3473785) (lf 1098987168514834502) (lf 13624270987)) (node (lf 31339638579221) (lf 79170474672144) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 7527109350565335220276) (lf 16711885015) (lf 16711885015)) (node (lf 16577880279) (lf 7305793435686459179020) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 9298275985030361579536) (lf 1663171) (lf 1663171)) (node (lf 1585337443753328672) (lf 9150666036628746534988) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1056887) (lf 9002902902068126203924) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 131948911886371) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535388921925) (lf 8855419025868775440412) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 14966882372) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 13153992772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 118753162035256) (lf 4630585349)) (node (lf 1053937981793255562) (lf 1080976071694614604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045651) (lf 1080962874132037676) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 9127460872) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 8117540281008563880010) (lf 81000834017453136398098436)) (node (lf 100617327796375) (lf 7527055287578597376016) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 963869282075836468) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950943288) (lf 972854491232206860) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931262867980292) (lf 1135014318951071772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 47834057990151) (lf 918820090991181852) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 1117010363385823316) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 9003001981259928535060) (lf 1056893) (lf 1056893))) (node (node (lf 10537361549) (lf 927848737299611694) (lf 10537361549) (lf 10537361549)) (node (lf 59929625468997) (lf 138546786959400) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 1004421475568648234) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 127556905664586) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 891820483728162884) (lf 4764852231)) (node (lf 11745419407) (lf 131954482479188) (lf 11745419407) (lf 11745419407)) (node (lf 102762089264516544363790356) (lf 1080976068271767596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 8117513223126915891208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301739535) (lf 107212047745040) (lf 120953527566416) (lf 5301739535)) (node (lf 11584834533905444192282) (lf 9150404794865009737744) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 51133398294605) (lf 7896125297933001785398) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615723) (lf 9932570644) (lf 8389615723) (lf 8389615723))) (node (node (lf 1499287) (lf 13086916648) (lf 1499287) (lf 1499287)) (node (lf 15638143173) (lf 8043591149838238384156) (lf 15638143173) (lf 15638143173)) (node (lf 16443580645) (lf 1004413776705437704) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 107763548586026) (lf 3383707) (lf 3383707))) (node (node (lf 1269911) (lf 878301994975412276) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 918834384642424872) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824868412175078228012) (lf 1004413780731969604) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178809) (lf 14496399448) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188972292462395396) (lf 3342701) (lf 1098986069003206724) (lf 1188972292462395396)) (node (lf 63225610018867) (lf 6641530507245635469328) (lf 63225610018867) (lf 63225610018867)) (node (lf 119311441649815) (lf 1135039055815114796) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117027414004498612) (lf 120955675049996) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035172900632860393480) (lf 963877532305375248) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980074653) (lf 8043708236831480463376) (lf 16980074653) (lf 16980074653)) (node (lf 139103053766861) (lf 8855419042361449857082) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846119099) (lf 9002812830075578630164) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 100066497314860) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 8043699236229295472668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 14966489108) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 120958225186866) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 1135014320561684532) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 1080976068271767592) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 122609103372362) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 8117450189224807006246) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 990889781804892210) (lf 1204359)) (node (lf 10920940896786378440712) (lf 981891933633462330) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410953375891) (lf 918829986595848236) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255348851) (lf 8559919828922833928200) (lf 8255348851) (lf 8255348851))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 8117540278809540624454) (lf 7453250302387237781643)) (node (lf 1387172460663054386) (lf 783705503087034384) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 51133398278171) (lf 7600977391653600460852) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577650871) (lf 7969876222341210996748) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 12013723795) (lf 12013723795)) (node (lf 46734412128261) (lf 837755296490520604) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 981897974504915022) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 972858889278717972) (lf 1007679) (lf 1007679))) (node (node (lf 51129505521685) (lf 136350381572140) (lf 51129505521685) (lf 51129505521685)) (node (lf 51132458688581) (lf 9298275991627431346204) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016101) (lf 1826896) (lf 16712016101) (lf 16712016101)) (node (lf 3506473) (lf 127556503011396) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 134148203872312) (lf 9463472261)) (node (lf 164929764409356) (lf 1135019269370642508) (lf 164929764409356) (lf 164929764409356)) (node (lf 64327135158293) (lf 100061195714604) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 13086588963) (lf 9003002010946742485066) (lf 86321394720901)) (node (lf 135252212596902) (lf 6715425569931664982032) (lf 135252212596902) (lf 135252212596902)) (node (lf 138003407855771) (lf 1135006070466052148) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955257345633878072) (lf 8117513225325939146764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981059645553156100) (lf 13086588968) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 14430101703) (lf 981870486713892892) (lf 14430101703) (lf 14430101703)) (node (lf 1925315) (lf 1135026961187029076) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 11140530214) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 107214061338670) (lf 121506572181645) (lf 121506572181645)) (node (lf 121509793849541) (lf 1116988373152940072) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722712109) (lf 1004413779524010034) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522863) (lf 14496235600) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 891820485607211076) (lf 10134560903)) (node (lf 131403384971431) (lf 1080981571400237142) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1080977167783411756) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 81373255860236) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956871) (lf 810737552788455440) (lf 134148204101712) (lf 9731956871)) (node (lf 12550824107) (lf 8855274904083629555728) (lf 12550824107) (lf 12550824107)) (node (lf 68725718605853) (lf 9298086854736732602422) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 9932767252) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 131948911853603) (lf 12282159239) (lf 12282159239)) (node (lf 127557845958852) (lf 7527091322972686172188) (lf 127557845958852) (lf 127557845958852)) (node (lf 1892455) (lf 122604674187272) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 115460130095146) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 927840490224205876) (lf 1826967) (lf 1826967)) (node (lf 12322920480632667160590) (lf 981884780365135912) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211047) (lf 122608700719172) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 134155183489116) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3457393) (lf 945863681135755332) (lf 1122439)) (node (lf 92487031319405306755432466) (lf 702640712344371216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 9150395804158429397038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147507) (lf 6272640659568023879692) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035389081661512728584) (lf 1080971122617221136) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16980025501) (lf 963849490866536464) (lf 16980025501) (lf 16980025501)) (node (lf 138553297944780) (lf 8043708269816829296716) (lf 138553297944780) (lf 138553297944780)) (node (lf 68727329366109) (lf 972858889278521364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 112161125400620) (lf 6107144219) (lf 6107144219)) (node (lf 113813212455051) (lf 927827290783072284) (lf 113813212455051) (lf 113813212455051)) (node (lf 1908841) (lf 1004411578487455764) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 13153894456) (lf 3375389) (lf 3375389))) (node (node (lf 88859811084653856798556166) (lf 927848737836482614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418129) (lf 1080977167783411752) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 122610311200848) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260743) (lf 9002956955159259398182) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 8117513241818613563434) (lf 286725)) (node (lf 819750800901554310) (lf 1080963977066709046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834460741651) (lf 131948912214056) (lf 47834460741651) (lf 47834460741651)) (node (lf 70926084186217) (lf 1004423677276291154) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033271307) (lf 3277173) (lf 8560280149878373056580) (lf 5033271307)) (node (lf 133603213598867) (lf 9297861653864642740240) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401685) (lf 963865983540953134) (lf 5973401685) (lf 5973401685)) (node (lf 7986798647) (lf 882782497342423052) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 107212853018652) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 8855401004873196158992) (lf 1597507) (lf 1597507)) (node (lf 1827035) (lf 1080976068271833164) (lf 1827035) (lf 1827035)) (node (lf 14020102025498824900700) (lf 882786896194338836) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550643867) (lf 10939433004) (lf 12550643867) (lf 12550643867)) (node (lf 129206509461643) (lf 9298086840443081441308) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528037642281) (lf 1004423673115541524) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 14496235576) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3359063) (lf 972885277557686328) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1135014320964337722) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 819754091852234796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 91268592222216) (lf 7718199347) (lf 7718199347))) (node (node (lf 42333143965709) (lf 3473789) (lf 990902974870585418) (lf 42333143965709)) (node (lf 16443154581) (lf 927820693310373904) (lf 16443154581) (lf 16443154581)) (node (lf 12765561280206010400794) (lf 9150503893848021368884) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 66528440295481) (lf 891789699281633292) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7748434236364146507923) (lf 107212853379100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115943859833552900) (lf 1080949679992406044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 9150548944137946316878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 8560235087493820203028) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875818004) (lf 878300895061114926) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 59928551710733) (lf 112155286667304) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 884799) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 118760544075846) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 1044956066809086008) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 1080977171206242382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972254741) (lf 918836583665713196) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415221) (lf 882780298319167496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7526974222789667537028) (lf 117660831105059) (lf 990907372917112912) (lf 7526974222789667537028)) (node (lf 66524279136309) (lf 7896017190651223769104) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 9298140896832749518900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933528) (lf 8560280119092047478796) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147925125) (lf 100066497314856) (lf 12147925125) (lf 12147925125)) (node (lf 8486466157489704943750) (lf 7527055294175667142684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 9298276037806919712880) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 118758396592166) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 1080959579020197934) (lf 270359) (lf 270359)) (node (lf 990904631520952460) (lf 927840484519739432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930605) (lf 122608834625592) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375413) (lf 118761349382226) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 8117477227315245695044) (lf 11208417415)) (node (lf 1974447) (lf 1135026963804553306) (lf 1974447) (lf 1974447)) (node (lf 12618104419557713788998) (lf 136347495596076) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139104933028069) (lf 9395699724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 9003002015344788996178) (lf 11745222791)) (node (lf 16845856923) (lf 7896125277042280857616) (lf 16845856923) (lf 16845856923)) (node (lf 6241755165) (lf 9298276005921082507318) (lf 6241755165) (lf 6241755165)) (node (lf 16980599019) (lf 9932996628) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563860617) (lf 138549404860456) (lf 14563860617) (lf 14563860617)) (node (lf 127557845942408) (lf 9297978754052024352796) (lf 127557845942408) (lf 127557845942408)) (node (lf 6912794663) (lf 1004411577950584844) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 11945836594) (lf 3326221) (lf 3326221))) (node (node (lf 270353) (lf 1080962877555081268) (lf 270353) (lf 270353)) (node (lf 1071978770998050958) (lf 102260219002920) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449927727) (lf 1004418178912763974) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 8117369124431514189862) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 97861904039986) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1135014320695902262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026183699) (lf 1117010363385823272) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242064) (lf 122610042896472) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476770955) (lf 3375481) (lf 909835983628353606) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 837748699420753936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248486510676) (lf 7896026217641687826484) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16712130791) (lf 1044912086343680012) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 107212853051420) (lf 5570207763) (lf 5570207763)) (node (lf 680003) (lf 9298140877041540218896) (lf 680003) (lf 680003)) (node (lf 6241787937) (lf 9150548943038434689100) (lf 6241787937) (lf 6241787937)) (node (lf 16980549853) (lf 8560172037099036901396) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550627467) (lf 117660831105068) (lf 12550627467) (lf 12550627467)) (node (lf 8634058123378647646346) (lf 1116978477548601372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196226605860044840) (lf 14966669354) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522847) (lf 16375513144) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3178841) (lf 111056043720760) (lf 1089541)) (node (lf 129204361715851) (lf 112163272949836) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327403610195) (lf 98961684070444) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 8117513259410799607882) (lf 81000834017446539126980612)) (node (lf 65424633258007) (lf 1116971880478507024) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 8855364995867386429492) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528305946681) (lf 8117477196528920117260) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 29139004465157) (lf 1080971123422527516) (lf 29139004465157) (lf 29139004465157)) (node (lf 1026932878448541828) (lf 810733698323677212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 9298239990318203011150) (lf 1876163) (lf 1876163)) (node (lf 137455464202462) (lf 8560262109091584475156) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 86322065875085) (lf 918829992434565166) (lf 86322065875085) (lf 86322065875085)) (node (lf 59929625501773) (lf 119852807585832) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943819) (lf 122606687223846) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 13556645962) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1099005860212703288) (lf 1543577607)) (node (lf 11745452199) (lf 117660831105108) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 112155823800364) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 7748515291257270468616) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 918820095555379332) (lf 89619861667856) (lf 118754504278096) (lf 918820095555379332)) (node (lf 11511308765289750364200) (lf 9297969740255699828752) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6241869901) (lf 8855274924974350483510) (lf 6241869901) (lf 6241869901)) (node (lf 136905574121688) (lf 91269397528596) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 5838921751) (lf 112163272884264) (lf 5838921751) (lf 5838921751)) (node (lf 15638143175) (lf 7527082315773431414812) (lf 15638143175) (lf 15638143175)) (node (lf 7852630117) (lf 1004384089891045384) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 134151559610406) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 1135002774548742190) (lf 188431) (lf 188431)) (node (lf 120960037978252) (lf 1080962874132037672) (lf 120960037978252) (lf 120960037978252)) (node (lf 110016824881924623630630988) (lf 122610042732600) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473719) (lf 134154512400466) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3244397) (lf 972885277557784644) (lf 1122313)) (node (lf 1466419) (lf 1135043458626453624) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1080983764853276716) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863588) (lf 9395896332) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 927848735286345744) (lf 9003056064037875679324) (lf 1187857)) (node (lf 2072763) (lf 9298077826646756917264) (lf 2072763) (lf 2072763)) (node (lf 68725718556701) (lf 1080966172667183162) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315707) (lf 9002758786880050085908) (lf 16846315707) (lf 16846315707))) (node (node (lf 14496743572) (lf 98966985670700) (lf 14496743572) (lf 14496743572)) (node (lf 50033081278475) (lf 7600977378459460927516) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257831) (lf 1004421473555382284) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 11946033202) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 1135006070465789987) (lf 417827) (lf 417827)) (node (lf 62127843434573) (lf 927853678659469352) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 1004418179181199434) (lf 16175194319) (lf 16175194319)) (node (lf 3227973) (lf 91266713321510) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 945853783786258482) (lf 1335429)) (node (lf 57728185999369) (lf 102265520816186) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 1135039055815114792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175186152) (lf 76974940848136) (lf 16175186152) (lf 16175186152))) (node (node (lf 11476885643) (lf 3506553) (lf 7969939304621831503942) (lf 11476885643)) (node (lf 64325255864371) (lf 1080943082922639376) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040025) (lf 8855274923874838855732) (lf 2040025) (lf 2040025)) (node (lf 16577880247) (lf 7453367388276404027404) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 878300893853155356) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 85764860084252) (lf 1728707) (lf 1728707)) (node (lf 1585337443753263136) (lf 9298239989218691383372) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 1056879) (lf 7748542319452104507412) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 131952334995500) (lf 1286173) (lf 1286173)) (node (lf 51132727140427) (lf 9298140883638609985564) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712016103) (lf 14966898758) (lf 16712016103) (lf 16712016103)) (node (lf 3326247) (lf 115461874925636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 120952453726264) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1080976073842098252) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995624981) (lf 1116991671687872556) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 115457848393736) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 3506559) (lf 972888577434910794) (lf 86321394720907)) (node (lf 135801968418983) (lf 7600842263873569800208) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 981883680853753908) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950812216) (lf 990868890010124300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046450943836164) (lf 2953117731) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12027736550504854511682) (lf 927827290380140572) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892547) (lf 1135024762163740756) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 9003056024455457079316) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 95663149137955) (lf 121506572230797) (lf 121506572230797)) (node (lf 51132458639373) (lf 810743593928343592) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 1099000916034355242) (lf 15772246187) (lf 15772246187)) (node (lf 3408175) (lf 13556875338) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 7748524331441874059332) (lf 4764917767)) (node (lf 16040452263) (lf 136352529055828) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 1117004865827602476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389332) (lf 9002956938666584981512) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723147) (lf 783715955024183312) (lf 1098999263142838352) (lf 5301723147)) (node (lf 11585104751532957909034) (lf 9297978747454954586128) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718605909) (lf 8855355989767643299894) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 107762072190996) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 117658683621416) (lf 1761431) (lf 1761431)) (node (lf 14564237449) (lf 8855247889082935050268) (lf 14564237449) (lf 14564237449)) (node (lf 15638241477) (lf 122604673957896) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 108863060230186) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 837768497676632116) (lf 1269903) (lf 1269903)) (node (lf 12322785372643846045710) (lf 927841584031383592) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 110016824881924623227781164) (lf 122608700489796) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3309881) (lf 134154915053656) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1188972292932182022) (lf 3285391) (lf 7969939303522319876164) (lf 1188972292932182022)) (node (lf 63225878470707) (lf 6862891436130552741904) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 1135043453861691436) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 127552744914956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 82209907356971112272592904) (lf 981874338628845584) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1482909) (lf 8855364976076177129488) (lf 1482909) (lf 1482909)) (node (lf 121510733389981) (lf 9298239979323086733370) (lf 121510733389981) (lf 121510733389981)) (node (lf 9298289549712696230074) (lf 882786895388934164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 107214597963820) (lf 1946378259) (lf 1946378259)) (node (lf 99740291233316286277107722) (lf 8855355975473992138780) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 1004393986301149204) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 127555295051826) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 837769597188259894) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 1117004865827602472) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 1099000918181838922) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 9002893904764476096550) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3293523) (lf 9003001997752602951730) (lf 1335431)) (node (lf 1333122668064743432) (lf 1080966176089964602) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605092909203) (lf 927837185984806956) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 3375485) (lf 9002983994349209714758) (lf 1155085)) (node (lf 1387172460461703188) (lf 810727101253910544) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 67626206978123) (lf 918833285667848244) (lf 67626206978123) (lf 67626206978123)) (node (lf 9150697582724241866934) (lf 8117450174931155845132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565911115702338) (lf 918820090991149084) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942181) (lf 1080977167783460942) (lf 942181) (lf 942181)) (node (lf 974959) (lf 1044916484390387732) (lf 974959) (lf 974959))) (node (node (lf 51129505521677) (lf 136352529055788) (lf 51129505521677) (lf 51129505521677)) (node (lf 59928551710789) (lf 95660598984744) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712081641) (lf 14966997074) (lf 16712081641) (lf 16712081641)) (node (lf 3522857) (lf 13154222148) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 972892974139195448) (lf 10000343173)) (node (lf 164933992292394) (lf 113262784577614) (lf 164933992292394) (lf 164933992292394)) (node (lf 51133264076869) (lf 963870381587218476) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867123) (lf 9127690248) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112709673787525) (lf 10939293740) (lf 1044946171472969802) (lf 112709673787525)) (node (lf 135252212596886) (lf 6862999522521609830416) (lf 135252212596886) (lf 135252212596886)) (node (lf 138003407790235) (lf 8855401024664405458996) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554793) (lf 945832894810177548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 95668450738216) (lf 10537312403) (lf 10537312403)) (node (lf 15503843527) (lf 1080949679992438812) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1117024657037197396) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 963865988708352046) (lf 14832345237) (lf 14832345237)) (node (lf 112713566560397) (lf 1135002771930857512) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 122607492530226) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162419) (lf 14764703824) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 9002902928456405270596) (lf 11208302727)) (node (lf 131403384971407) (lf 1117010368419266646) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 1117005965339246636) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187076642734132) (lf 9002677717688710758412) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745239183) (lf 810727102260609040) (lf 8117540285406610391122) (lf 11745239183)) (node (lf 12550824091) (lf 9150422809263519252496) (lf 12550824091) (lf 12550824091)) (node (lf 6241820749) (lf 1080963973643927606) (lf 6241820749) (lf 6241820749)) (node (lf 8255266907) (lf 115458653700116) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642887) (lf 131952334995496) (lf 14429642887) (lf 14429642887)) (node (lf 118760544960648) (lf 7600878299267658596380) (lf 118760544960648) (lf 118760544960648)) (node (lf 7986815079) (lf 1099000913752653832) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 118758665027626) (lf 3326217) (lf 3326217))) (node (node (lf 1826959) (lf 927848737702264884) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 1080963973643681832) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 1098986069003108415) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 15570141288) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122437) (lf 3482023) (lf 9002956971651933814852) (lf 1122437)) (node (lf 92487031319406406267060242) (lf 7895909104260166680592) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571222) (lf 837765193840148526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 747674507715854348) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035389081661512712200) (lf 1116999919636250640) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 138550948823196) (lf 981863889644453904) (lf 138550948823196) (lf 138550948823196)) (node (lf 121510666272924) (lf 8855365009061525962828) (lf 121510666272924) (lf 121510666272924)) (node (lf 114852675792889672658419804) (lf 990873288056438804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 112163272884268) (lf 3959644179) (lf 3959644179)) (node (lf 129207314784459) (lf 7896134290838605381660) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642343) (lf 1004413777510744084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 13288128568) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120682653817520134) (lf 107214598209590) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965201) (lf 1117005965339246632) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 7248412735) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 8117540261217354580006) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82a91bc6932323055415f4ff387f24642785cc7307e6317a776ceed085e11242228f089ddb3bb421e84391e153bb6791845120ed109618b84249dd73bac77684511fe53bae21e84391dd548d60ab9208a46705ec0d35231887a41e2917c451087a41ea916c739244e101441c883b115e228c42288292366071c234522b8e72123427192152453079442881a70f0b1fa43c2522783021b8c912c4050951488e040816aa44347ac7cb8ed7086e3e6a90fc5ed0bd6151290ec1550575486e0f284e324331ce48d986b3242f2124448c893112148560f284e30a29484e2b785a0a4231efc3f550859e224214218907ea41f3cd4845843b21cd48363918710a4170c2401d813b23720c92212c639084948262848699068612027fec5091d7247cc34c84809fef3bbc7fe843b1fed10960928424a40f138c26f8b78a40b05f420284a6a4070c542db8544a403010c89a5141808a45028ffc1d502d51ea62d380850a4e089c42e87e70f510cbe1de832ea3fb07740b551fb8236109a8fcd1ef23e547de218843b1b420d5c6ca51f5a3ea10cc2158f98a3eb3f1c21f8f96a3e7017c10651f18a0e142421051ef8aee15cc397427b83de09ea8f6c317023610928f5d1eb1dbe10cc77151eb889a10ec7e451e9862e10928f3c56100a616348f2c07523c7219c3aec8430eb947860aa82c0a0bf417c83583d120e9477e0f8856f041144b606983030bc21cec1ff917f0c221ed689687b4a3bb034c12551db8b6e026c11b51d98e62193438151d78a9a16328eac5f90bea15128e9c45f091d0c861848320a3a307b404282288f4308ec3d04eaf9d5e474474f839f1d91474675791d1073a3a828e8c3a31d5f3ac475783b51d2d473e39186cca39b1ccc38151c582ae11fa890c30d0b5a44848e251cb874a0e8484451c98072470a8e3c1d502d947160f680890451470e2a883268f430ee42a885a7061207b4042803904521e8419347f390861fca8e0c1d502e146fe4218778a37b185439751bb8e1e19ca8dcc7f50ef71f9c3bd51b78a6614d437b4eb98af23ae28dac133034d46ce2468514a363178418280d3049121ee45088a310f546be2f085c70c1d46b639d83ff0a2d46ae18483ab0aa20c8a437c08510dd46a6855872ea34f0c4c2858509068d1efe44d87bea34b038408251a39efa084479f51a19f3e153c7d0519f9e8e08447c35073a33e41cc2a990dca33f153c2a89074a33b049421442b186060ac28cdc035064601c48ccc7590fd9465e01a8322a32b0c4c03280eb068d464e048838aa3230ffc1f98ae2a31f22bc3da518d8a2e06948c5c8472313228c3bf518782ae05c28bdc68322f54426896880ca1571b9c3728544819f16bc2fe40cb8196004c067420b83e2082a75cc1f122113aa675490731d324182754cea907420e7c75c4ea9a1560ee47545185839a03ea8c1c17d09553a661d3839f1d3146062f08610a2ff17840fc824a87cf142c07583e6a2fb02441c75071a0e241cc1db8eb8a0e30ed41dd8e989d6f3adc86a83b920e12136427884ca2f70c0c0fc85e10496073c15951798086045c01651778dc6060416c51758de645ce2f5872ea2e3141c37a872ea2df18e4092828ca2db18a42a2868f0ce9456e293915b0ba945ae2b3805906751d6644e8758a2d3010c8b3c1bb029145960298074a2c709148b0c0ef04d9457e37e83bb0ba921be01883b301e602ba3a3c7ef0c121d1c43785d0a2bb1cfc3f5515b90d6226c42951598dfa113c32e51578b4a17428aac03d020603228a9c5a7047617428a8c0c5035e07828a7c2e303c1453619185d522971fbc8a3c88b10dd1e868a387a08e931d24443865ca2931a740b082be9007200c8a3c89b0fd545160b181e0a287154c01d8451064d45061e1832ea27f18dc37a828ea27b1a740b0847ea27707940e985150f0e22bc42251398d7e1cba447c6bb0f9622bc44751378dd2131289ac08f01891b0e0f98e288baf1b0c39745d3862a44d228ec5d70a3a174a89ac5b701360e32897c5450bfa18ac3974007800e00148975133811e093c11a4117822e04540f0447988f21a7a1f3c5fb07cd44c628585fb07d5440e0fa82a5220544be310827a8f2f142c1f347518ea21e5a3ffc8430ffd44b64578878a257226c40147f786220cba39fc73f0fed4476188911c9eb3169c2d28f58a253226c3d0512780460522892c7f91009448e0ab81e08fb31d443ec42cf8faa0b3a40ec749103921862c687438e8621823e0c7490f811fe63a187f8a2430dd43a687a6a23f1754401889b10d544762ac832e901304640a4474d8e9a202288dc7af10fe1e023c8c89b0f211e9644587a4a233158c2c651178e76184288ac11b0291444e07f911190961dbe43f876e82bf056c0af802ca21f05740ac802ca21b054c0a8802ca2171ba40c484c4a21301ac10651078a0e0de41f341d183a2073436c82db0e0a1d563ed88af113d1d4e2f083f90e76034c0f38517108a212c3aa875310721dbc43e84ab01f60e9c3074679814a03d2339c6790a5a19ca882c1f104b608c281fc441085e3f2257ecb0309162bf2813d027085610fc8125027a04e10cc81f5103823218bc146510182aa05c287fc405146143f6031806703c143ce02290f2a1f7010c0a450f9885a10fc79250f7a1ea43dc0188e5ca1ef387c87ac033006e385a879c3bf065d) (ReplayFast.packedGroup 6 0x27ac24284930a2a330465d8845108e463c41c8877244e1c1466285cd0b8e329c66484f704ce31f47df80d304460fd41248f6119621764118809301361e5a4f5cccd0e6a30dc5e889ed13d619cc65d911300de01f403f8c91194e48647c48fd11b463f742438445089240fc6608f9b1dc6046c91a8359036248f4105922d9fb2084c7a45219997606fc27b816f198a055c0a88cc10846121c2028fc6a22705cc8c381bf1982121c7e84c9183ce0fec05491130a2d017602d805d03c11ece3a5878c8cf309ac33c8733199119e636c826504d631f466482230b8e08fc38287b3115504566668b5909d204542428cbb0e6a079490a8847109646243d6876f10fa19e4037808124322b3233cc1e50cf22b3461b80a5035a06a41218129039a05f42e685c702d603ec6628ca71992076c1fa925d196119e6132826b18fa332461b88af0b8e0fcc1218cb1013e469208acccd16b213a45e881e5022a01bc03e8081159a19e4094816f02aa055c6488cc1186e02948ac8cc904ce31f410381f91e8e121c65d515987fe444c8d6467983ca30dc05281ad0f0246243b788470cf246b40698cc904ce31f208acbd102e644048c38171198204540a98cbb0292011c8ac8487233f467c71c488381f6183c3b9c7731105486e2f783e8a43330dc0528679039a06a28fcc553249947764438526a397138465d51c98bde185a8e1c33d090146ce36b9182a35f035407e519b8e6a13a428a519790fa183a8c6c7e510a145ee0928639051d45ce008801d0291457e381854f0e09454602191508f5307b43d4514d861245323a9c4cf0ea545660f89258a26707c492751218d0248b2842c48d243141c60f891f89ffb07948c64eb78612466a74cc2c922f522e60f89242916f123490d48b583e23ff2459ceed210922c639c91b2915f1ccc8d748a38a9e4562450c54f22bd22768388eb68cf3078c33c489b874e472a449c3b923911b9e373917291170224890432f862a0cba43fc30523b921be18491c2909f0c248cb4843847621ba41fc3991d311fa60f9913284930c14124422983da08a2113c1ed044d0cde185833686770c2c19d42b386060aca0ffc1eb03fd07f60f581fc840307ac100424b860a092a1bac30d06e90b5e18082d6849b0c141264247860a091a13fc1ef04fd09f60f7827c86470c24191431f86120c7a193c309064d1056187841486730c2c19c4411861e104220cc30f0831104e18784128f0f1fa43c347e58fd21f923e9c7e90fa51ef63f487bc8f671fa43d9479f8fd21e7a3b9c7e90ee5074e42781d2904b213c4124783909e1e0a40ac84f10291f9e427883e8ee3213c3b8400f8fce003a3b3c7e70ecd1d7e3f3875e8f8b1f9c3e2474b90861d2a41ac84310691d964218764903f210c40f487d90fe21f2409c87f10251ee643f87b88f5f21fc3d7479b90fe1e6a411c89310451f2644987c89057224c41548779146228241dc8a31075208645188208fbb228c3ee47ad91461eb242cc8af10b11d3e457874e907322bc41c4827915e209a406c8af10191f6e45787da8f9722bc3e5468b90ee1a2a443c877110d20ce43b88329083222c42048079116201a3b1c88b0ec520c644e8830902f227440b48539136214a39ec89b0e79206644d88188e4322d439048ad91721c82446c8b10e41217645b872090b722cc3904859915a1c82345c88d0d15149e42c852690af215c293485590aa149a429c8530a4d1e3e42e85268f1b216c29341d38f1a074a3c5c78b03a51e1e3c781d28e9f1e1c0e9400f8e9e003a3a5c74b001d1d163a2800e8e831d04007473d8e7a003a3bfc1e50a2e211c451877f02f6069c45086d90e06211445787db05320b62930c3cf071d497e02387f685ab0c0416a42d986020b6216dc30105b50dce186837286ef0c341bb4371861a0dc220bc30f082d43e622390f8a48f07cc92351378a0e44da8f9c1f123e545061889140a38b14248e2520383e6480a8fdc31723f546b60f391aca3270c548c9519d8c7246728bec31522f9450e1849142a27f07d489f5177860245da8b5c30b22d5442e27c910a87d7142c1f5423183e608c211ac1f3046908ce0f98232a1e70c5487944c18a0e13021c8c31507210e2e18a838a87130c541c443e58a160f921f1c50b07c50fa628583e888430c5c210420d83e20832104c1f10411083e0f8820e846f07cc11b510581264412144c1f505110a360fa828c88530c5c2144423862e108a103c1f1040d120e284848289031424240447f8a1211fa148c1f505210a2e0fa828a851f07d4147423983e608e21a3c313068d0e3618a838c871f0c541c74427862e109a23dc50908f511f6284847ca4bb17bc88344c98a0e1322262c5070989130e28384c2898f141c263523b862648ea91ac493246947c618b91f0a3b707cc8ed513d8a1244f28b7c1f522dd496e023911ca4b33ae4106856f06c5495e3048f828f131e240e9525583620782929c03b064946e68dc83248ef3210c3bc813aa4a314d4338524f82ae3ff40b6482d909e20b23e6c8930f99493632d924b864a49263f988889fef04349054eeb9dd63fda923c251012608d2922d1bf1111490e03180e7041549062bb856f0d9148fe02f806b06c50986397826103c148ee0358579068d039e073923aa47b058c03e81e12477038c016432586120c9291cc5370042)) (q (ReplayFast.packedGroup 6 0x4e462748c0a96cf2e741648b66a227444c3835179811e07cc8bc538f83ca05f42698cb1996214529b4c1e526d14e2e36c81e509d24e2a9c6d38d18e2134c5a1538d89a213a459e526f8b0e49ba9c5c5c725154e260b08482a70f1b5c94553858d021ada85dceaf1136419c1dc90baa707048c08f81e0a10742dc76283a121054e062e485c518ed4dfe8c88155054205ba9bec4e509ce137c5c8537b87f60fb457c530181d217bc9804d219a420fd458153798e76171c36b84d10e094c3611a85f326194dde9bb8b1107ea34b29bbc3ff07e62be29bac5fb01d60fa29b8d37118e54dce2a983232492195a99ec14f26794dc61ff8aaea62f4c5c191536f8fb60b6a94dc6e325354b0e27a92c2a6db18bc33a536b82fa13648da53298dc64ca29b4c17b0dc6134c16d932b0351465e27885c50e6607941fc92cf232e4a2a43cc85910f146160f187710f0646129b3c0a703c60fec97c52e183c60ffc39d84e325c14d9606a81e307ea4be29b1d11101f54bc639d81e725e11f460a7868903a61f4415852e5a5ca03ea9b0c03d01894d669ac818d05114d7e02881fea6b345bc9ac828aa6bb16d411b535ba656069a89fc28f227e18e426253598c6e13129abc723227e0afa9a4c4e1269105660ac82baa6ab0f649a9c81310954d4615d8697051d4d3e1389176a69b0464144534b82c212029a4d1cd222646b29a3c15709014d162709326a68714549a0d1130e05074611181d0a5171cd4945533f862e0c542615329844646c499482daa67b1a24158533b8702064426353398caa04cc79a53378e66078c2e39335814a220a999c15502d64cc603780fca65f131c0eb8796a65b22ac0d4532b8f061f8a994c7dd0f6d4a860bd86d9254206a2993c5c707fe31f28cbc84b0e36465a992c04301891dfe274877ea647055c8e1532184de0afa98fc17d09514c760eb84c6a63705fc16c53198ece1fd23d3c22900a21d2c3d352ad82564ab23a2c8070e894c5e2c693158e861fb2989c03f00ba00b207ac76f01e94c4619e83e2a61f444c28a530d8b6e1e5a88dc6e922354c2e1a083e4a6133ae41b2530782aa05ba982c52b0a7619d2981c82b10914c061a083e8a5ff088c7ad52fd8b8e3f0a97dc5550ce94be607d876f10964b3a97bd11125a14bd641d8846a5e7035407d52f18bbe035444152ef86d20f9a976c84d0a2d060e0c1818500594bae2e4860ea5d318b48f652e783c20ad413152e58ede1e2a407c83b101d21e643c860ea5c7156433a52d58bc2034c422884b231e1dbc43e91b125aa03ea3a9c1810dc61d4a43ac76710e94b8696591aca5bf1a5439752dd86d64b6e2f483d8a5b318cc39752d78bd2092296ac23b0c1d4b4e01c80b2a5a3034c07d52cf89d24b3639a8516a597212c43e876f108a463c06985e1230221fc10a80fca59305ec36c82daa2471424891529982864a62963c22305b54b163b3878ea5871ba40c4911aa58349d430751cb8e76472c8d652bf8e8621b295ed1110a314aee8c78768a573076c0b552b78dc60dac25552b5a21e0b02959c0d907b54ac62748cbaa55f1bd426452ad82ee069a65dc1e507fe02948d68cbb109607343b780faa5571a240a7846a8bcf1b640bd830109d21cd40f28845108e1f6c8c4887705b60b640d381a90e0a1c0c8af80850b4e188408680a70ba221ac89487bf10a6089c13d86870bce2162942c5df25094aa602180c6850f1bbc0c5828705d14a9e41c877ca54b46243c452a387220f22950c70511571e14455529f83021b8c16d529d8352493c07d529b830212aa94cc13f00594a5e0ed816ca52b15bc949c05f04154a460ed816ea51f0de4261528d8e6a13942e6928ba396145a8c2d18503514a262f88616a50f15bc1055281a49e03d293fc189098d49ee2ef83d8a4ef075c08252738dae12aa88dc379098d30de1bc8c369977079465d4cc981024692662c37907cd31f63998c7d235922be36c88af0bc2088c43c918f0fb649cc12441d18db21c140e8889f231e0922660c379194f064c37a84c68c270cf41f2460d8c261c5c3064c9983ca145a63ec847109621dc43e87050e36183a5acc08102092b361118248822b045417d8b5925022b3261bc3e704d92b365ac81e5022a329c56682ef18fa30dc64c8cc9014a05ec65dd1ad1963462c0d44c7d85de099c61b8c9918fa02940bd82230352446c11e4ca7822a2d640f28081186e329c93d809f05de09ac13281051932332463e80d104461cec2f082490a2e21343dd4ca7822a2d64653927f010213d46628cbb02fa49dc0f2873b07e632c407091a5013e0f040d483e523120cf44238cc1090e1452653cca716b2045461b80ab24f6329c1fc9276a50b03541ec528382f606a2940c4e3197549fe61b82ef04ca326463e822324fe02e41188f60a4ff0f2c8ed8f60a4fb0244066527b83ca0bbc1358c99199205ec39d92798352462c28b527784d6332293ad26b0a3149ce0e682daa4e305f436b9224a4df177c308526d8a2e49ae4268880a4d320343b452678bd2092a932c56f23e5498e07e92598ee61842927c76f0f01493636b84a8a48721ec382523d905611a290cc1db02e1472e382911390ee211a81fd1ad199b444407e4bd1864627b63f9878c93d70f3c1e483790a0119e642c8844822b333408a91cb199a1cd41768c990db230dc33c8acd03ce) (q (ReplayFast.packedGroup 6 0x3c46d6923b06c103c63f58791076e00e410a941f03fa03c49f280d90fa10f76283850b296102b61db80390a9a10cc19387eb0e7e142428580ad2842378c91d8dad01af08549d440ad9a9612142f1849d0dbe0edc01c854d08660c9c3f888870fea1d9c3f588190e7e149426886570d461aa442c885d108a205405683dd0a1e1194a1d40ad8392035c05685188a1f20540e9850f07b152ce0b48dcea8771494290943a815b0edc01c84d3015952c61e38cfca57b065c056c3f501591d6e54085a50eb638526e8c3f501aa079c95e80fc8eb72a046888dcf033e10cc24d85070eb6125c69d475b8b4a36943568dd0833f36946ea8de129621ab46e240f1833e03c43ad80aca9633784a2f8dd9086a126ca57c72b0d9250da6e7cd111502369439586c71b9e37546f08ddb0d561104a1b849b295b517c6ec54378a0e34ea6e7c72b15021b1c6888da51b5650dc35686ab1b9d52a624d848b1a6150dea1b8df71c2210fca2f85071c16527e24d8d3aa8c314242839460a86f00e42a68507089651943f88887286e34ec26884d30cae197c6a18b8f0c32188430f829305ea3704a45c119051d50de225854d0a12141c08d84290c32195c37e8da89a2337cca45945f1c0e369439685090a0e384c1d38dfd0c2e18246888d0d080a341a540cda5150252a46d18d9928ba1c9c1d294ad1b2a153401c943706461fbca4f8e08a86f10cca1b54ad813e0f1aa55d26b0c1d527e403949ea953496ca45c09f079536be24d81df0a0e142c68e8daf0a1a0f441fa8de929162bfa6d7c5070a1234c46d2850b1bf6117c6f2923b069a36bc6ab82151809529e6f9850d1bd9529624b86729503517404f81df03b2141c6c38d7f0386360c24d94a5171610cc2158d7b1b0a0d5c6a78d81020a03cc54054a59afe361ca2e8d83013e1c9c27183cb286d528e3a18588a94318bc08c82a5051d527e2d293fb1b3d4f169e2931910dd216e359889110b51d6e3ad8072a93b0f048c9549b80b2159c19c5499a3e214b43fb54978a12141c21191f1003a14d48d35495900e506a579c5090a0e142c579840515e9524e90b86baa9231fac18f548f8a0e0f0ca46c1c109fd522e1a681048e931d243f8548981e60f4457a5487802a108a450c23b1141521628485070a160e2c1c480230a7610a2a41c5071722134c69e54818a0e142ca3fc09b0b6e0e42a3ec62f051d51ee1de9470a8f303cc53e54778e1e1402a3ac6f90a0151ce00d80c4a8e3141c285838b0712004c29587f68e2f1c5c28b546b8a12141ca2c5465876e0c9a96bc0d925ad2c1e284850b28ca3494a3583f5160d51be0f294670a2d20c641887eca8db1cb430b476380e202b43adc7630eb551ae0ef8b58a8d31cec1ff91ad28cf49ac30853958dc64e549a7546583be142428583f307fe2d6457954638ebe4592a30c11b0851517e284850728b5517631691f0a8b7046c2115459862e4672a2bc7350e0d51565c8888989a22e2a003c553110a22243df87f3000e0c92a29c4e10c9622c4a28d2170d6d513e98a858aa89b1ac4a25c2130b1951269c191e8a7a3152c9e8544780b207f29fdc087074a4feaa22ce2b0532387aa21c53b046d510616e91daa87f1b1ca1ec7290c2d50ee20a800b067550de20184cb286d50e637484c0a86f130424d83a51a0950d624d8d04a86714cc10554318b6e0e3aa17c3b30c121742a16c24f041550ae04383a7015d50a627e81890a09509e27e8505284b0624264542385ba0a3aa0dc0870b4a506aa10c56100a60ce29f9c56127e547462d3823b23a1507e2b1935ea83b15842c6541b874e0dd2a0cc15708f9505e1dc8322a7131a749c45415868e01841b3511f810e16941d3911f06e94db6152936ca827044c313841690e30e7c2d285d48f8b043409a478f910e21c213ec27d0f8a1e3aa08c7f50ef604daa07c52b0a7619baa06c49b082d4846908831ea8171d443fa54098fea1dec09d5407802a008c06454058b4e1742a01c01b0191500600a8023018d4ffe2e28882a7fb1ab432d48a18b4e22829fdc49b06ed4fce02993f2a7f315849fbc6090b154fd603991e30b154fce1e88338a7e315842c55125a24a0dd29f7c62d23d14fb6087813aa7d7466419253e988ba47a29f3c7ff0f194f9610b803527c71fd43af8074a7af08cc9eb8230a7c312b42104ff788a23fda9efc6ad02294f7604280aea7b7169c42953d98b5a0dd240ec54b05324f623fec81d0ff94f6631093d0a7af14cc00d820ea7ab006c06353d3811216b41bb53d18d56112432d53cf8ab245029e6c62d0cdd4f2e092863905214f2602287f6a7771ef445652458c4204349dd82c90276491432d53c78c5e0a2a9e2c08501654f0e0de90faa783023c11853bf8ac2014c19d53bd8c4e044c20a53bb84f61de43e153b98c42196a9dbc62d23f54ed602f8206a767178430753b186021b6442c53af883e120a96cc63725b11c1636c87048eeb1dd409d53318afa4cc41b152db81b24b6a9d6c4d10dae1cd40f29341259d4eae04a808b07914d560f380d526aa14629d4c051006a01d49d3d19906414e960c986f509894d0e39a9342a747036c06e802ca74305ec9cfc6d905b14e7639a84d10a2d4e6e26790a786d60fb485352f383ce0fd497942b38d12053c159539984464b229cbc4e903514e563ee888ca7272cac58b85c7164d) (ReplayFast.packedGroup 6 0x469e39c938ea2b31534396850b0afa45646c982171aa2040c24b81690c2e36746ba93771b0e043c165920aa33b347c1fa8b00a2b30f742a69159233a35d401d83250fda1d0c9fc8d9ca33b0c64198857d16fd45666c384331aea10362068da29bc70b7417f4daf834251e26c3cd871b5e36542288daa9b5f36bc6e7d45d1b3d36be6c3843b1b29361e6c3852d0ab247c46d5843d1b3d361e6c3835723ee36846cf844928ba36aa6c3c3dd03be142c2be8daf228251eca3681051aa235846cc8da91b0e36726d7cdaf1b4610dc6cf4dafa8ba368c2278daa9b5b113c2218e109b1300cc8b24d8781e60f443048af69b0b008c1c843dd8a12142c1ee4d8383764c926bfc50b010234826bec10f086204ea6bcc43d0cb51dde3ac87769aef1fbc8a385ce9a9f06f427f4d4b825247f26a4c7910ead103e284850b081d34ee04782349a5734742708d2a9a2310cc1ce943496ff05a41b04b598a0e142c0488390961b141c28583bf23251d1e3a3832295eb217c2c448438e7e45aa3e8c1e722b11d960f6854927b5127e6fa849b1c11015e6ba8da900ae369424f8da30eca1e866d0850d1b391d966d294811b1e127c6d187a11b2a169c11d85491b3a50bc439876510861a8a3d0c3bb0b4e08ec0428549061200e43e88dab28be367c21988930f421fac3fa87ef05a620643b39147294202cc2ea8d9109ba504a24fd4811b1e51ec24f8d9495e716ec2c4449f877200e42a483230b4e08ec04283b90072127a540d31523ad28ee37e86568fa30c2422588a12296224a3adc6511a811aa68a583228d470d5c6a845a987a2526a24fc507093d143ea5187ec893f1fd43f78767228e02cc2ea819728e907f62b18051042a07f224ec54d0645015e02b8da8881b06fc283947680af366402b8d9c815b1a0c42c4057874e169402b80ad28be027c6d2872d03be142c3048617081a12741e48cff07ea2d64575449d9b4a18242a485090a0e142c6cb81bf24760d342808d8d1aa21be42b182150b9e4afc2c5440d8c12169418685490a12141c285856107a2506c6928a451a521d343c6840d1b3d103e2b1856107bb363491d8d96874b0fd46ce40f1a6320c8a056cda51afe02b40788d7b0a9a00e41d083230fd644ac6c083d1283636221b9c5070e1e13f2078c30d1b4a1d6c39685090a0e142c6c0839b07a203c46c486170a921694304941b148a34a4692880522561d34194874310d61e3468f85890b9e186420686410d421be48f8866f1e5503c66c085090a1633ec0788d4f06ae36142438cf881e3027c0ef850b00de03cc0828ae2815b35fc6d28d7d015a03c46bd8d890a16142491d8d77069a353c02882150062525c6c181eb010e0c343ad85490b4a0dcc42f93f71b010dce39e840f10a503c66bf80ad0a1614246be923b1aee07ac1868da50eb6153401c83a106461fcc6c485a506e61e3437c861923e2360c20480f086e71fbc8a383a10a9a16942e786091b0103c602b8d7f1b4a0e8401c854d064e1fac895808706ea1fd43b38319013e141c6c083c9257a140a056cd7d015a35ec1a68d4f013e369439681df0a0e36040828d890c2e03cc3048b0c815b3694043854d00720e8419187eb22560f741bb4057813e369428481d90a162a040568d871afe070c6c5854b01e235ec01c844b28ca1fd43af849d00ae35f491d83511aee353c028821500e9015e6c58d871af6112c2a5803928ca1fac89583a5010e027c0ec81c3090a015c1b983d11b01015e3ad844b0a9600e4a3287f1110e1fac39f830d1a921424283849b093e360c18b919d1af207bc310850f0d461aa442985a906da217441687d108ce11a402b83388fa3142428584d316fd1d6e284850b0ac615846bb923b1af9143e31086570dfa362224ecd8b1b0e35ec2258da50e56141c6c286c70d56067e0cf8d3a81e3362c6d2872b01e2361436386ab088250dc0cfc4d3171d03c60788d830936067a1eec5a51b11067e6c0809f03be141c285834906ae35f46a78105291103c61888087061a1424283919d1af247c421181ef0a6a041c00e8357234e353c6be8d8100620f4402987410ff25082056ca81013e077c283850b1a2202b4a2f80f1033e0f741a48357020a12746fc8de71ab20f440798af1099a2bd224eca811a2202b4078819f07ba127421a8e03013e077c1a483571bd604146af83d101e62bca24eca811a2203c424d819f295d0f76a2f872b0a0e1b1c1ee8465093610ac69d44658a1a37e2208cd59069a379a1eec5071c22381421a949e833f344454080ad01e2517c0cf85090a0e0f747088e0b085652a21eec09f1b4a1aac70284351b5d067ea2f809f1b4a077c283850b02d20d24082819f1c16357c7018deb093652220cfc5070a161ab46e68dcb1b8e10d424d811187a23472078cda51bee044407886ad1b91044639586c881e337dca2f8def086a027c0ef850b294e37c46f68169020a3482056cd111502027c6d2872728be067c184854d00720edc05680f11bde37dc219861f064e1fac08888530e220f346fa86fd14750446284850b0ac615846d6923b1bc503c66d2854d28be367c1db803908664fec4018326815b517c0568def0b4a3822056c5250a4234445408dcf033e0edc01c8da50a9a027c284850b08660c9c3f588190eb6352c6fb94b31aaa02b4a098411082e0034005811107ba)))) (q (q (ReplayFast.packedGroup 6 0x1c0c45581a6aa8b195408a55438c9a192c5e455418db20b5a987d30f0e095146a288510aa7f1014864553d831213dc263553b89f249fa55bc3ed156d4e56341939499030fd41fd8c80aa731ce428c5537804600740765535850245220b0c1610585528e1fd94a2aa674c3ca2b5531829e11a2889c4e922264b3a9cac303272948a69148516aa5f0ffc1f98aa6aa5b462c28a552b8e723052a91cee52a463f82a94cfc51dba0a647b75527a3163572a92c2eb05220aa2a91c2991eed548617782f9051d547e39a84e10a2954760ad84268eb302ac273951a8e831d643a0551b83ca4a0aa8cc4c7098206348f44d2d9a5a0fb468a55178e761462a8ac73b0a21544e19e85fcaa231bec42c550f8a6214bc703550d82c20b02a85c5590799542688880f6a88f159ca23488f911e0acaa6ec12129b9541e1f68bf4835b537c26341ab835607140d65505826648aaa81c4e9259e462c0d6477f8e6a1dfa8ebd1d7262a0c7aa80ccaf07ea2b2aa7fca9707e62a4aa7ec0670419508e1519422a9f70a6476854f99f5a3b6414c8f6a8fff02343ff54f783820f12a7ace1305da44d2a79c2ed26c15316a628f9f075a39e2a78cd070b8e342aa77c4f50e2153b668a848b1a1953ae0c982e8816302c47db8f9f073a3f6aa74c06b041546668cc8078a9cf171c2e48bf8a9cb0ee47305445a88a390257bcaf707da2baaa71c64d28a214623adc64d0eb553863419452a9bf064c0c482fea9bb0b7c1475473802251caa6dcfc5052e3dbaa6cc2991e751ffe0da80c48f2b1e543ff916a9c670e7c71954d7806638baa6acc390b8a30aaa69c1c1019553463718678a99f30bc634864d18cd533601180c4a997524c28c40b58d061aea058c0b11f360e8c7c940b1873e0ed47d94003816a000c05849ed93da450aa64c3f518b9531e90b851884bb09742fe54c587560ecc73454c3811e0322a60c6550ca231daa5fc11d051952f601e80c8a9772ec45fa85cd182d52e631091f8a89f513c19154b7a81607f2a24d45d2891491614d92448f5308ec3d4514d8aa24532a44c69529114ff62a593fc9be713346f94a3b8a9e28eaa29c73128a550be2a4942ea70f13449c3535587ea4d52978c3f725e14e5e0f29396a67313bc99c5121891644829fbc1e527ed4ea60f393a89bfb134c6fe54b582064d826a6c4371a9952ce2a6925290e3154443852dd81b24b7295bc181256d49c626c9270a40b1364902517f860a45fa113c23b044d507e10a941ea75f1a549d752cf83ca4b3a88dc4f52235224e1848892a963038490d510b8a0e442aa57c5610ac63fe2a54c54d109d529e02283bf24f9528e1fa8bee844f02142d38226a93f154c1925499895a0e3aa44c5430a82057c01683450901521e08b8148a8f70df407283e4a6971a749a554798ad215ac397542d8ade50b2a29c48d28a50ac634182b0a6a7145c9a983daa8cb0624262543b85363902a1bc1d5038550d62d7839080cb01940f043d781aa0fd41eb540d81ba07829fdd1ef21fa08329fcd2d9051d4fde26985149ab7122c6ad53db8be615129d4c0d307fe4d8c8d653198b8e1ccc307515981aa0fdc2ef83da9c27023c11b4e0d8bbe51a2703d10d02d51a8e2188449088e1a8c6f04dfd82fa35726f9c487244e4bd42894db783ca069a6d7c1e707ea4e726aec1e50351356e39c93849a630e641e88cfe9a5337dca408db6893f188413d4465853236420efc5090a0e521ca4c407387ba07642be807303be127c2328d6f00ae04a46c38d29038615f402b8e0d03421cb42858b7d1bf6185c1f98b8c9a531cb4285857d28f637c470786171a6237ea232c49f03be51741ee872d0a1615f42328d291ada381c02b947b1b0e37bc70486171bf234c61e886091a3d34a61ee849f0afa117c694812900ae51b45838d6a9a5315f41ee845f0a12142c6ba8d871a3651b469983f31b3911961ee849f0afa1194215845f099614240ec8d291712070c09480570a1a35aa694c4d31a611196a2e8464893f077ca2e8d2907ba4f3c24f4d598ab24f2224fcb0d0e5a1424285857d0c2e127c6fe8e071be6384c6aac60907a2117c692449f8e5a15f430b8d55093e1194284845f0856126c69986091bd935562328d318a12141c22f842b1a6134a60ef93cf161a517403983dd0a0e142c2be8df11c1a381424d946d1c1e37ec30483d11a513536087940c9807122c60146a3a8ba37620efc07307ba0cc42be835c822306ec9004073a2b2365435183dd0e5a142c2be8d4d00a635546c380330222152430b8d9d27f218244338d1f0eba0fd403941119aaa35342ac83570d4651747008d8702520f740ef81d9022204146ac83d11ab651ec0e18d711b5e384a6add3191ad135662858af101e63582088c5070a1645045868e131bea127c0884d559b5215f402b8d4d0d4635546ce4d57892e19d26aac54907ba4fe442f873f28420f446b08b0d1b3135362ac835728ba0f74283850b0afa35649d480571a9a4504586946d1aba356c6aa8d570c120f4424d8d28a7530d5c1ee8d871aae15f46ae946d0c12355c0ef850b1a3e0f441fa8d5516022c34082531981e62a52351d1591b26085c3518d94a57b015c6b051599b9e45642a6857d1ac2015c01b8d87021e0c943fa877b026e141c0cb94771ac206846d15159a2b2373a8fbcd7528be367a8acd1591b51) (ReplayFast.packedGroup 6 0x43a68ed8262a1834304877849b21d104e62f492db0272092a9ddc3050bd24eec125564582aa05aab21d087086e41eab20c31506220f12b1fc62d084158f62c382cb1f1558ee2d98388ac731c9430b45938b2a166c855413d8b32164c8554139902a1eea039c0731b49001609e80050271102e187837510161d34007840b0f1951be39d946eac6f07341ec4b9589c613345ca560f89c6583a890c4cd224109762d8825ca56717a4959555f8d2e557aa9dc6e92a75543634e950ca9d315e4a7453af82b64eba998c609266109f60f7827c8ef3043c3bc55dfabbe545a758cfd304263d1a744c3b307323a22754cea91d2f3a5c7584e919d2258dc1d583b31d0d58de74583b920453a4681d902b075a3a42b1ac7390a2958ce2e79631a2960c7ab17c399204158b61db83a91d1549f601e927cac5738747e15629987a07e4610527d878249f2b13ce6904763d52b12cc4d07e63152834ca5d14c6101452a4eb19d620e6c1d690689d633a841ca8eb09ddb0cf49a548b391663bb4223842d1e551106220843f20e9588e02f95f88977026425d8194a9570fe4a55484390861faab0dd61b17613cde874843b1e6d57deb1195f71dd1588e21c84511dbd586601d8edc84030164100524b8aa600ec228924b0cbd541ea8383f92c315876b0e8fd49cb7396c7c64be982fa05ec5f454ab8e7652aca8a56218ae60822936c73b24da183a801c6b1181109762b9825c9cb73d4c11d8e669c3b39bc11d8f5a9c3338741098e189c8b400c72d82131c89400e10b82112005587e7c68e3f04223d32714ce291c2d58767af823b1ce5541ea838bfc9c5308ec714561b87e62ea274bc83f07660eac74b561987e62fbab0bc3b307323ab29ecc08927b15856218844321cd584e2248441085e3c92b08cf651eaa10e47ae560f899a2c92b06c2111e9d582e02c87b2ac133f24771843d1fb9581e63283f318b53d0602880531e813bee77b8f0108723beab02c10f0876482ab01c035297158064598eed1f9e10b47eb55ff9e9638f471382131c593d2eaff821704223d2aaffcf3d042a3e2aafec5510a9a3f7aafdc39507563edaafcc5730415410e7e1839f1f5d39462b982570415393e01a91f89c4b3894228843b20853896816843d2049388e02c81eb01121eca710ce4f1c42388c21c8e249c9f393c228843b1cad393e728843d1c9d57de21d8fce8cbb187c32e55f59dd60854917cfe1245e3b92af9cf971dae10f47d055f189ce549e0f29526abdf19b4332921eabdb3e0caf5ce3504223d0a724d0391fd6085472455e99c6a3f0410a8f42819f0f7c06755e7a21a05c2af2c42d088a395a8ccc84f006a4662adbc03b08a247e231cc6392b6d578e2a8920aabc315448d04ff980a601447fc55df8e76519aaeec493230d576e2698d04abb312345b855d79d220e6c81955d58fc21ee496b55d3a706108aae8c017004a0332ae7c22325ad573679284391e1949ae935860ca5831cec96055cb8662100cae355c983b60412ae3c68108cd5716189831106c5570e189831106bd570636b817d09ba12a28c6d2cf231a4b22ad1d5a31a59544e2b89512a65745dc995936aa9c71ce4a71554b82ea552aadfc4e50a2d531e39c848b298e356a93cc1d503b6027488642b18562072c16c50bb83ce49e2757c64b091a13849a1489b9d5e42ec44d83bb076e41a293cc0a709ce49e2adec4cb09894b1602c81fe8cfb19f433f92c4ab7717143825209a4121512866d0390d5640f281ad03521a21ab486655b990ee1bfaa84d5090a2d532e39c86810916532a991c493264556de0928426ab6b05140b555b38a020f12ad8c8590df61acaad7c73526a556b63268651160956ae2d2915aa7ab00449ea530f89d24c3aad4c571068d569e317828cab4b03841f255a387f20fcc680556181ba01b20afd56102bd5686852906f218a34448654c8f8d02323aacec5af0719528e046808b03c12a4ea51959d1525567e02280c4a29f1cb4ac09549229d56761f68a90ab37004400980ecab33048416f8288ab2f16c411a559584e24cf2ac9c4e717e156461b0836709260d1aac7c09703c156362499346aaef4434abb802ca47b2124201923caa070794a815451891a5142ac2c48b029e5612ac5c1af01990b5699582d4ab13004400d80cca9a353449fb558789ca1344651554d8c9a1ce4aa6558589a605f489d5583862e4e94534552d89d254b49cb55818b6208caabfc5c70b9232a2abec357078955ee2738ffca82b50541ae5579868e0d7aabbc14102d555d60f383f50a31307e0698c1eaae714d429d85fcaae30afc15e815d041522ae27788aaaadb1cc40f2956caadf05ec8da521783e207d415e46b9a42e1ae2ab6c4e90c9a5536aa68514aad74ec436c889f0e05223693886d710762232ab4c5690b414f6e2fb93daaacf1cc432586b6aacb006401380ccaac7194409980a71cbd558618b831308f5267e4ce899f0a89557e1419190aabb0a647b9415f82be120235ec62d0ce91ae635e87150d71554639a9550aab706240e155598c961c0aaabc0ed03c1514639c865109be5142aaac4f5098d554e32a813308ad55462728510aa9f19443268c0aaa9b2124423889110ee1adc38c91d8aa4f549c289536984464da2aa5c40309915476240951d08f555260498234aa8f34643288ca8a5bb4adc40792dc9157)) (q (ReplayFast.packedGroup 6 0x139c26f8b8aae5313a40f2928aa6732fc45fc8bc526722c7ab93c4e509be302ab39d6731f41555ea519556ae4b12b428047f987ce1fe2a64d4c915595c8eb918f9f072a3edab91c3ab07323e4ab90c3f517f95c7e092913ca05f0e7c817571da2f6063c8a2571b9f323f1c21d8ee0ae3318b42135717812602542dc57158e521b321c3c0e5070d5c4eafe8f9f0a923e72b88c6610cce1512b87c3fb15955c367e986ad1fad06160c2816eae17038c04c81e0ae1312342438c0eae0f026c1e457058aea1a441a35703875a00e4191570180760c8a20fc3130686056c20f4ab799022ada20fc47f083e1512b7fc0392dfb15342b1944eadf73e2c3558f8e870f0e1c3cb56f99cee068477256f7a2f64522b7ac5ef2b515bce0ab8691092a11fab78c1e509a6145ab77c56f277d5bb62e483f909ce49b2b6ec4fb079d54e60f39538a77f0554a7e51b9a37200120b0c69d02c12a0654094a890ab158ca2647f9adba48ea3a5c0530ac20c3c018854903da02142d388550f1a1fe43a58407277d5bae1228226add316cc259838e8b331664b2a56e7813616dc11a56e5acda109a0d9c4b5036613fab68c62d2d1312b4213554f8526553ab42c4890d751c1e3268706a7ff0314b1552df83ca134c10d92f509514b26295853b0ced457e1e1925e83f71efc0f58621021a214c39e81fb093d20f601d94089027142496f47a9a5b20a42343c73327fd07261b586e303024adc255883d0392204c1ec46858fb613a436c817b25924ec4382915f272e1a1434387a8a86709541055255822e05240b292548fd300fcb4440ff849e50cc3f440f981f2072407f56678a2a116c410c821108d12ae28b92f50955585e1bf9518ab770de427a85ef265d561639c9584a1770fec85d47ab8e6656ea232cd7508ca36aa16bc5290a6a19da11ec09f037602ec11e82310f563d4c76887db052a0b5aac7c09f25e149ae1ff926b23594bb639d92ecaa8f08c4049958eaa871a4c36652d58bc21cecb2483ff28cd42fe39d964907fe4b5277dc4af084138967128efa9d9b550c5e94ebba17e3b3475183ab1d754376b3395452a8d08762c3821ca19f0c447544ea187620ebc75050c182265a1285fd0bf075a0ee486e50bfa11a0ecc83a50b78e52588c160494f8a5e15044a78a39145e28dc51e8a330b0e192c33790c0a14b0eacb684ec5875a0ee47e1439ba1b20e6c85f4eb59d8a585c85283a71d693b168678ec5073642dab71c5c90b9a35029c0d38118e617346a350978a6614ac2d05059a12e4162b70c5370a5e1682b6fc5390a621682877c1f321dd5b7689e8eb8adb74d2ca74950cadb31a4c15f56d78d264782b13d6271f3d5b561568bc0ada7158c2c556d1863222741d683a91d915b3e5b884e91a15492618f924927f95b360f680850e79582e0f5960aaa670d646d2509f8e6a54ca84bd09f0872425ab65d6cb1dea10e477956cb88a210ec80d47c7877e01140634127831a049a158c2c704e21b6432682b10f8e0a72158c7cb0fb60ac2b64c4e903ca4d0a98fc4d7244d4a9e26c931e907713649b592a7244d1c5638a8713080a11a42548829907620a22fcc5f90e5d5b1e153816e9963079465856c589264712b61c4f526755ad60c896b4ad1f00f4b4756c18d225632996d32d0e055afe2ac866ead7318ac3169464a3871a4424891c2ad430d74b508364a1e715648795311ad720de498856bd8a62150c33756bb8aaa19bab5cc72926455ade19e93230e520f8ab5ac18d00595ace23e847b03b61ca41f456b187c60f9439481db09055abe0eb84c8ad5b1ba4264531d87c60f94392931ca55f064c95756ab8dda1bc42a256a98bde1e5ab53c0e107d15a962b586950a895a8e12794e8ad4301043fb4817837e0a840a44805902e2012b4fc6910d8d5a762918588ad3702448aa56998eba01da57ac73f15e95a5e04880c8ad2b06f49925693848a09b2b48c1c124f95a3e048802cad1b2064417568b811602443cb5689823600b2904c31106524822b43c03527c74f8c19156858c4e09ea03dc07b02e15a0e2d28376a7cb01449f256818bbe138c1f9946e84371cec28b413981b204e205ac1f9016a086c3cf8898acff198433393daacfb1a4c397567b8b8e3e32a18c09b286159e600b8025019143f687e820eacef029c0548b2eaceb1a64240535d85ca4d72b39ced705323da2b38d2d905154d6e0bd935b259159beb378a5914de19444fa566faa8a295c32689e0aa8b192caa2566d8c6a18c4397566b886a3e5ab34c4391f91599e6858c9f0c9a3422759ceb31d963a8c6888ec0accb15bc106532b84e24caa3aac75505b5598e39886d9259259863aa8702acbf18ac314872eacbb078c05281a8acb71bac174533583c64cd2b2cc59f0c2d4d0639a84e10caa1b649a08510a4cf036493356578bd207e443f56558d1e1a342a25653858a399ab28c5df07ee183ab27c59f0d99593607585fb21d20f9aa8ec5972c991b9637486e50e46124436386672a3a0d0c85556498e765922b26c59d2155460619e93748f6b161c39b80d323021ed48bf564b8e6e0ffcb2488491096224443e86b30e3f1c7c308564983ce0ffc28c54fba9f63d4203cc6610d8d01de03c800100ed4f161dc93c4ac8f15d4397554faa9e591a0c2c143027e039c0f081852531591e08a8c090caa3062877c1f104c5) (q (ReplayFast.packedGroup 6 0x506a832c3c9145d3ab6ba7964884e700641c982729d3b420c7569065074e3a7299bc5410a5e19da756c39f1d594cc62cf835ca5fb1cd4a964ead87723ab297ac5e10bbe26c4ba08a2aa5bf17842ef8a4b2e82273296ec551047617448a5884ea58b1c8c36552a18ace4b12931ca0f27122982927c303060a26aa867c4cf25b9394e06083ce93eb394c75b906c93d313d4bad498386260c54ad24963862a0c5cb5648b3890a22ca4a7c0d3127b079c07d48d183ce4d8c28b480f89d2079439a848724e24bd428a468786220c54ab28ea88b0b0c4c18a97388b035d54baf893481470994051450386220c541f8c0c1079109d61888315018213ec1e640a3ae82253c46883f10a06203c13389830146277c4f483f704ea22044f489df0bbe009c29e801912e64c642c089f484eb132c34340a3814624f400c9741004e14f413a858185ea13ec11b80c90b0109d6468896309964c9c4b440a38382028a139c0270191028e01082ab0a6e08342a0802b051a23442659741060e0c44189831513363aa44bf8a2b146e03541fb85df03ce1cec9a994691cde52bc7b78faf1e863f0c2c280a3010e09d413985a52c15266e18883150791260e13388d109965d041888313124a24bc06a83f70bbe241c0f391ad28d249b442585870ede24c424b9330901f099c17c88d109960bdcba08925101e24d24bbc73710f522f63b7884b0a2d21ee06a83f70bbe161c9314503929e0fc4281887b05f2140a43dc3f1129e2344265974105ee249449a8267101f24bc1fb85df121e4c644408687909a46b22c0c311062a0f24754962b1fe628da281c8d10b021a1c13388d109965d042a0802b03720bb4147880f13fa283c50489770a0627e2407c15523224874395825503c11a1eba0892504ce24bc1fb892f126a4bf448745818b021a1c17d891704ce241c49796e12c791a1e2c082fb126116062a0802b05f6246ca9092368a070fdc39985df10f65d5a1f8c94f0b0223441f88197004e00640628311062a1a1c05385028d0f5d044c180d51346078c188831504ce266c1fb85df0d0e140e1e4897e87e3099c46880a5032e009c00c80c503c6132cba08315062e140c52480d507e203ec3b591892cba4a0c0be8a21255e298a1f8c311062a0fc41e48a368a07234405281e309965d04281880f149a289c06a83f702f64a72407c0a503c61ccc2e392a1266e2852281c317062a4abc0cb8311062a0f242814581929e099c4689741032e009c00c80c50df2132c29e8311062a0bbc11b97650b0213d475493ff12fd1606bb285811336298c52480a525e6188e9278dfc8b03078c183873b197646b445e8983132625ec49e884501aa177c706817d0dc60c0442c926d039216142c0880f25be188cad5487b90f64c6246ac315219d2346468826711f923469c588cd03ca5d0447784cb0e760fcc28b8845108e20e48c4887711a223fc46a976911d20c5c18a92af11f24de41778902aed31cec26583172a3602ac4759757120613d447c88f1244e5bcc47a57578b8e1c12472c8e5271223d2468c4cb27162334ba088ef07e6177c468858728dd524e39c851109165d2c47a538b84ce132c9c588e511a20bdc47082c52e8223bc18a88fd0bbe1cec1f9949309f60bd4a9d88eb11d2072447c5493920623f4b3d88d4a7171504015938b11fe0bdc34982ed051e46429c5d38b05ee23829c5c313062e4e2447a868109161ce4468974111de0b2c13388fd07e6161ca498510929f253c1339769092e4e2c47297692e8223bc47e83f30d261b2c0138019246e5b5c98394a1049e235417693fea7175d0447788fd2ed20fcc468849711aa5d5c16288e105ee0be417588cd12064e2c4745757862e5bcc47a88f12eae121c822576991fe23f4bb4858711a15da647e974111de23c447f87370bbe0fcc246975728cf519c288575789c61334466973f11f1253e4a79756aecf1ce439d8a6a92ab0c545268a69273628f24a7d73f0a8200ac29e8311062e099c17d82ed05ee1bdc147894f02ba25549108311062a06ec1e6889b146e28f49a2897e92ab262c4aa89e114aa27fc52c82c52cf5253e17d82f72e7e0c4418b894f03764884b70895513c22954b1e8a56929f0c4418a8317079a226cb70894eaeaf009c00c80c52ead5d961fa83ff14915d8e48d938912515d860529364aebf134c534575d9fba3dd414b8f88aeb70c5418b9438aeb3177c960575786220c5418b83cd1136248c4bf80a51cea39c473484332e7559de4ed891713ca0454b3b91a6a66f03541fb85df266d5d5627484d112595d4e27484e1124d203e93d880f23055d460648ea8ae9f212c3b792f2ae9b04cc32a88aa880f1cf40a6840708d15d2e18983172e93055c249847cae8f0c4418995c306c2125cb70574589ee5cfaba1c5c50c1d5d062fd8313062a03ac1f5508186220c5c84050e3a1c610ec7995081a1be420421c90ecae7f062499f573d89d61354534573b86220c541e38311062a226c51757398bde0f8a95dd2f325764b5a898c0eb22615cde4ff9389149d3946a3e917b024244da0aec693057e0af40ee815d1ca21cbab4fc59f09225a7ab9ac18124e55cce0ab849502dd537e00a80130372065225cc72f09725b928dbd4df05ce46dab98c17b09ce02ac658572f89c632c2837d06f21a2114478e572d83ca134c914572b899e) (ReplayFast.packedGroup 6 0x1444341884d10ba23fe2f080a3136906960d288ff1445069699b81a5062a0c5c957893109fa4392498c2f5126123fe1d081a514724cdc53583f914ae137ca8a8845107224c447f8315139a29bca9d8a65256e4bb24e6c3a1034a28e499b8a6b07f2295c26f9515109621f496f97672e8524c647f81a514720c4c18a89cd09fe299449894b12736292a498c931139a29940be933120ca295c0d28a3909be29acbb383f91ffa04cc17c8114939b24c40d28a3907421504297853d0a6e0c5418b92af14464cdcbb389cca66f09ac47f53319262069451c85410a5e14f429b80ab133d419649881e511fe295c0d28a3909be0e842a0852f0a7a14dc1898315062e29bc28287352a3e439442294b11072292c8328a65255e288c4e6d731133d23fe47f933f034a28e41fd8a5709be0e840f3851310961dbc05492d1139a5d049798a4a8a070c5418b84c9285213020d2ca5706220c540d28a6b0a06299426680a3139a4cc447f91cb27514cc605189cd26624cdc425887d108a463c2818a65034a29ac96f97670742260c525860f25ae4cfc2e3823b14de4e3c13a8930a6f313ecb20533f8a8214bc29e8537133d4cc60d28a6b07fe4cc299bca570a06299426681a52ece29ac1d096490a224cc647f83f325db260c525518387fe183a281c5032e8a24c2281c9e914de0c5c18a92af14460694bb383a10622140a0d2c3a106220c5418b81a5255e27a45118a6f0e6a590427b89310a0707940bd91cb2a590696b208a650a8214bc28184fb034a42c617c8674834b24c40be81e514ae13342c28a4b074242c417c8115026606943be91891072211c90a85130e264a9c8c18f0387a23c0a0d2c311062a06948e5c09f079142c601580190c8b0be40a4450394ca1504297866f14de140428186449e2705147894f1b86220c5c83684512191191618b8a57099a161452588ff07ea36bc4248823239642c48648585149623fc1fa8a570c8a195418883171e3656dc83650b194ae0e8409490b108ad472e2c28a4b07ea0c4418a91cb24c706f41e451cb8b0a292c52b831106260c548e5843d0876417a8e5ca5706223c1e79084391e0d3c0e18883131e2a10e47814f1386260c5418b8f171e360f4478950e58a8214bc3378a3914d6295c188831714de13ac2e290e5211210e487851b387e65d6285fc5e128dd423e39c93f69d4f0c4c18b86811d4d41f60f390bea0bb0c4c18b86810d064de2779c1e719993bc640a87e707de0dacb1b92728d0f0e4c34349fd86260c5c4fe938914812396189831711c93afe9578a269d571ce41d08313062e1adc6ad8ea78d06498a752c313062e26ac9c489c092b30c4c18b895927122522729c313062e1a04341976294bf296c9c48a04906356e442343a1890a3bc452f84870916295c52f84871062249c72984d314be0e8418983171f52117c7e44e539ca6297c24383a1090a0c5418b8a51258a1302729ca5f090e0e8472993372eb62942729ca5f090e0e842428a51267e0754b634a5f949e20c449483a100560c4400c831709c6297c0a48e5320f2111415390e69ca70064418802b1252138c52f814907420c44216842f054e422a52fc3a106220c5c752483187420c4418b973f1062297c52d8a4f099a394c752d0f91e1a3a6e21890789ca720c41d08a5f2e7e296c52784cd1ca628044ac814513c60b141d08311062e410421690289ca75b5c051923894bf0e84729848714bd394e2429307090e150401589ff1ca60bd417e8a19051e27841388ef29ca70e84b9f8a5106225d3c26886d71d4a295474d8ea72396394c4784ea78b8e262a752c4852d593a6e51783a12e7e2944ba784d114aa17147ed483190625d7a52fc1bb2e7522ce2158f088743297c8d988b3090e29548d988b3090e0e8404f84cb090a0c44189835f00de02043e888f09d2b4bb44404a5f890a0c441899331236620c4459c8b30742009c00c80c507421214188831302060d7a4cdc1d502dd10568e9845f0226189cb4684149063121cbaa48178bb20f8a38bc83106410e8638b83a113361c5c2438a2e87430c4418983170742205c75283a71d2a3a6a1d0c313062e297c84783a11d7e117c7534e9588be3a52752c31106260c5418b9564902f0ee41cf881694bf0c44189831720fa117c82e481786260c5418b8ea508be3aaa38bc4851de2293c40b826f090a123452f9237140222cc49481e501461c5c4c1808104d62904ae28a5d0afa5a0238bc9c109960c4418988f52ed21c5c1ff95aaaed357142cf826c8e2f034c03780fd12b21da43b781f9231e212c38b824a9167293c297854106220c5c0df88b30e1e5d9617b8676aebf293c2468a5eaeab122c52b574f890e2962b56c31106264cc2858c1452a89423e1898315062e42c422f908eac7b5d044de55ab86ba167c52e5565a0c6117c82954af814e4ea28d9c4851de141961b591b2a0371a4c3654817902e0c4418a88d520c94046051923924393bce18983171ee2117c7b54ef186260c5ca0c48178a8214bc18b8ef1085a111c40b870f0cee0a9c1518ef2902f3bc4222842d00560c4400c83171166205c80d4ef180560c4400c83171de222cc40b8311062e404421790129de315042978311062e1c3c33b82a705463bc42189010a7170764397537993aa4e244f153638d260af2841c0a31379200e1e897031006))))) (q (q (q (ReplayFast.packedGroup 6 0x5cf20fdc0ad034a29640fd822514d107ee0d28739015a069c49a81fb1d4e0c041d0973f0dc2132c27b8a4d147a0fb4288884510b217a427846e1815a069c49a8315062e5094392831307c519feb208a3c844b4484ba58a6083f70c5418b86d10dc6509453441a783f602b40d28a5909c607941d087390a2a211c8c48317108a089436883150dc629a426481d502f606a40d381292446240c05289a2844b1ce4753830110b20894278c0a313a108962f485e1149a161453641fb832e5d4c0d282d30a8200ac33f81fb051e2784158901113fd07ee14981e503f619fc51f81c9034a1cc427890830db205ec1808311062a17a44568785239606a20fdc67f0392069439886d902f60c041839741130616144de88f114aa078c06985e10dc222b4ab587850f7a1f9432481a9246646c412593a1010a00dc084822503f61dd2370c3a1227519fe2a0852f015a19bc36c81a50e62192c381889f0fb64e84370874101460c4418b8e2504de48e490e8eeb0cfe0ab416589488e83192c39886d90e06227c3ed93a104de0aa2370c5410a5e02b4337817b0db20694398864b2cc61c0c44f87db274222a43c188a510460e8409488ab08b6115c0d581e302260e8437081691fad1b8601c808503da0c1c1898e411f5a014c3a080708c1f5ac452644f1815a13c436c860f147913c605686e109db1d4c27884ed14b11d4e51e84ef145d1b8605681a50c1e28f451787310c961c0c44f87db014626c49cc897e8c1f065c34340ad8c1e02b44b18317221627a401380190102033493b460f815a0c5c88589e9034a183c49189270dc223323a5c74100e91b861fd8e5305f2245ca2882cb120d183e05689e92eb6132c0d283a10c1e1b8439c81e5242a211c8c4956f05f2276a370c1a50e72183c01380ad13d2006418b910b018e258c0ba81a50a8200ac29782f90cea0524370950511c11b8617c83a12ac65cc44b9467f934e27540fc89448c1f02b44b1817513d2069451788f10e7242ea241c311062a0c5c833907906d6101452041c9834a0c4c18b860e815b069405681c913261ce41d08311062a120c5198585148619fc47c83c904ea0f1404f892d099605ec658467f874255d4422918f0146573c4e24483874209ac47c8583014627120e4c0ad04d602b40e484090146120c0d283a10a8200ac297831100320c5c17d82f909fe19d40a4920f0ca259dc470458387f6079ca9c80a925ed120e01382d30a7a08e400c8a2f137a262c111826b11e203240548e62881313342678a2e839302b40d283a106220c540e49379124e423c269884723120f2404f951a83930c4418a81c909f60f120e4c1a522420724ba589288393028c26681e5074206948478847231255bc890858503920be44d341c9834a1ce418083a1039227f42f494d105f241720e4c3a10e720c0434194d10bd20be44ef40ad834a0c4c18a83172ece02b40e48a5514c6448452e8409014627242f496b1149110261898317224229749c48a090d061b8c26683010742534442c892f108a22c40f3827511f9072605683932ece1be418081a507420c1c0e48a511192288c2048a432e82260c4e288f90bc2079c1ff964920fa4b5442292c10afe160c42c86dd0dc2456a204c409231e177c05189c501b22b344c944098742211490a9649125a09d447c43ef880a54c20e4d76703920fbc4c184090bbe23fa204d767034a0c4c18b84090906183e34086832e6d120e18083a129a20bec4934409aece07241f7840907e61b8c18081a5074244842668511108a216434184830b0e2562241c3a128cd10264c18301034a0e8451f912113fa1a0ca68827512490fbe3718301034a0c4c18a831711e2448426688f511ca1a0c1f78859108a524c1f996b111dd0fbe2ef85e111de5d0446c41c983021b8c18081a50742079c1ff9649108a07243408df307dd07261d09649108a069418983170392293c9c489ff0d060fbe42c85df0bc258f451f41c987425924422883907fe079c1c986f9099a12ac25484090392231c1f7868310b2177c2f08a412e8227021f7c3a12c92212c43e884507fe0c1c3a588590c1e51a433f85a50b06456c83e80a31d4907261d0964910a221140f38313062e07243a588590cf6120c0a5878701a603541f7474b8bbe17841f7c9fd2e823a920e4c3a12c92211434188590bbe17840518313062a0c5cb5889b4815b5d9c18081a506260c5c4e681c9145e28dc97a8a3311d6448426686e3235a02b451841c9834a0c4c18a8317039224c41f78a5514c64484b588a5c87df072449897412ece0fbc37197412ece0c040d283a106260c5426783f90a2221343a5881710b91d2e34086831d4a1d4c47243ef860206941d0831106260c5418b8a51138a288c47c84df07f2144406992d50bc2079c9d48845109649b48c788590ede0e9c1dc82490dba03f4829874b20c50726bb383a10622028c51585df07de072452889c511f2137c0f39355275249b404f883e9457298c4e483ed219d27364c18931139a028c51585df0bd22722515d767074207245288a6309be0fb4a8a884b10fa4bac4c94a2386260c5c340868314bd2736bb38301034a0e841898317145e28dc97a8a33224213341f986e314625454056d389108a02b44fd41c9899e0fb40e44931aece0c040d283a1147e29245218a2b22420fe426686e313fa) (ReplayFast.packedGroup 6 0x19fc112973f03f61504297866f06260c5418b84e12142439c1e884db0b0a5694b58906907fe590447544db89d610145214225815a08940d24021815a069401082258c9659bc1788a268043089427e823903f61504297866f034e136c276803b02520c5c1d090e106220c540108e5702ce0f24189831721360f44705853d036e43ac0f091ab0fd644ac92393d920110086189831721360f44010831121d646ac3f5873f22565084a4d93d91e6e3baca16900889db08e418985410a5e19bc18b84db21360e84870819703f6069c79581bd1d82021c01c81691cae03cc029876289b7089427e823903f61504297866f087613b41888313062a0f449318f14844b069c0568315062e089211cc1a7015a0c5418b823909b6089411c81fb0a8214bc33781a506220c4c18b85030c9659bc534853720ae0f4452689830b0a240c1ff8a6c8a6f192c1898315062e10f42028a612d6205147818a4c8a071504297866f06220c5c83f83150626417c276c503080a13b42c284ea89db13ac1898315062e260cb5884ed11e9140e1898315062e290c4c185852d6223e4276c3ff20d1136e11c81fb0a8214bc33781a706220c5cb9f84ed09b6422c83f849b2c8228ca26dc2f12cdd08e60fd85410a5e19bc0d2831106260c5418b823909b613b4281864b126a560c26c907920b610141e8860f14c1140e1888317211641fc24d892d09de560a276c5410a5e19bc05681a50622289c50e864b09ae422a26dc5410a5e19bc05681a506220c4c18a8317255e4c745138a150c96417a11cc5410a5e19bc056831106260c5418b823920be14049578a150907260c2c2836b91d20ffc5104239815a069418a83170c96289c957850083f71504297866f015a06941888315062e07ec831906b0c9610d4b37843d144e0dac78292af028a1402112c4f7255e28420fdc5410a5e19bc18a8fb903f60c5418b966f087211440a28f1683f71504297866f03f608e42258224847307ec2a0852f0cde0c5418b90b308660896280836a83f71504297866f015a06941d0831106260c5418b92af144e247c32584ef216642e421d8f1903ca05a4ba58361143615f43409084834f069c24182250a8214bc33781fb047216141c980ad034a0c4418a831709b64abc27e895506d6192c1ca908a890707ec11c8585072602b418a83170906136c95782f509fd136e1f68a1489075d6c11c84db03f616140d383ed148613b41ca974b090513b6bad81fb047216141f68a4309b6069c18a8317215e1014275d74b1481136e26f81a686d70c4418a831720ce42bc21c90bc863b1ce4288423984720c547d7431b86220c5418b90610872428a139c315215908e60d384df047209cc18b8315255e02b4885891f03ca258c0ba81a50e720e84288884723120c5c18a92af123e25ec05581a884e706940568317062a08e495787390742069c1c985410a5e0c443378503144e1b44325831b20e908e60fd8585072602b411c8a15148609cc0d28739034e0e842a0852f06220c743378a4d0c961b5c18d908a863b02b450a81a7034a1504015852f0622006418b82f90cea277c32882f50292483a139c4ff05ea13f211cc36b03f608e413588f884730e841b581a50e721444425876f132602a497941fb91aa09cc0818313062207ea112c39309da13ac112893483f75b841b041c7815a0694a82897b05e625ca0d3c1a714b202b450c82f50d0d069e18b8315015a28649578a5103920e4c0d28027062200643988537034e09acba841a794aa136c36b8313062a028c4de83050bc221747788879147e0ff4ad288f0815b08e40d38927038e06940fd87310a8214bc056866f063a0bdcb37431d86220c7429b908c863b1b641d0831b063a14de2e6898a863b0c54861431b89ca0e541cf88312aa108e60e381fb0a8214bc056866f05a606940158021004e14f418383110a6e0c4c18a83170c9613ac3708291014608e4107831b038e0e4c05687530a090c6e85e90e72116428480f900d2002189c089831b063a159c2d68e228ea70c4418a81c11d511b863aa87532e7e1b823a9c755038e0e4c056802b0a0a1d4c2814755838e07ec27581a50c96150429780ad0cde0c4418a8755217a422c1cf90f08eab071c1c980ad09f9071e0e386e1834e06940fd89270c965d4c39886d90dc23abc38181c50ea91b860d380a31226088c487446bad96404a0e3c1c72e7e07ec0d286e10eea2944268846b13fe0ac417b89e08eeb06940fd85410a5e02b43378311062a0c5c32584e1241e06ec1e346e1ae7e07ec2a0852f015a19bc16981a5004e14f45178a330812192c051823913624034111897e838f0c5418b80ad038e13f4a12802b0dc21d4e0aa82f726ad1b860e381a503f627ec15882f713b5071e26584f72e96071a278c3ef10524c7a0e3c1fb034a11ac0e384f114020ac417b89e2838f06940fd87310db20c041d081c688d706940fd87310db20c041d08313062e4e2437081c78392294452781810e8228fc0e3885d0bd2420a0e3c84d105a1f9c28a851124e6071c1e8846a8e830e84ba089830b0a26f44788a552c92178433c46e183f606943258313062e4e2415587310db213c452d8181131e1c0c44f80a30fb64b1c75244f183f6069489086810c961cc436c8eaf0e06079c44f88f901464ec44c189c50bd2290a112c4cb2e7e)) (q (ReplayFast.packedGroup 6 0x5344f480ad14322874202974b143500664228839109220ac010814d13d202b40d283a100322864461891f143a1ce4953974b0e321b6c36f8a1b08ce00ac32882f913b100ae4488823034e06941d08307005500660d2801910920084ba58a4f1252072432881c68393293c41180210742115c09981c785f2278a015c6b308ae114c2b0854d00762f4200cc1a5004205344f4801914a224b4015865105e62792015c021029a27a4528884910460e8422b813305f2279200cc1c7039221241d0882b034a1a04234827308a21ce40a5889106220c4c01580192d0a15f45bf81fa80330694356801880570e8418b8fc680330c5c00c835b02d23c9a00cc02100560064322816a84e706941d0882b0d0211a40a5882306220c5c83b8455025207ec83d824d86b605aa0fdc63d06220c5c3568e248393211441c83a1109220ac0d2868108d2072c25486db094e16ac2338311062e23c449381c920da0ffc1fa8a550b0a28fa0e4c8c5034a069c1d083070aa60c7c3f5912b10a60ccc1ba8087234d071e42288390742212441581a50d0211a40e584a90db6129c2d5873908ce22440d383070d6615840e388c5039215341b541c9804215042978311062e42c483f41c787420694340884911221ce441584670d661584422883908d2072c25486db0e36129c2d581cf231e208c0d3830708ae114c01d854d06461fac42981eb03da093405188c0829b00840d380ad034a0e840138019062a0c5c5088a2f04e64abc204974b1462053434081c911d6079c4588849105607ec234892309fe031c0e58ebd014a071a0e4c1a7015a284401082f5039107ee0d380ad14220bd401041c9834e020407781a52e9628c4340814d04e6102439c8317062a02b450892af07420c44189892309fe423c84c90791caa21240298eb71122154c2a686b2829b069c51790ff04e5008605181fb06360e840d28021039209f4270831d109222440a683d52acd05360fd831b0742069401081c904fa138418e88491122053439c85410a5e19bc05683d50d6648e41f882131ff50fc64a682eb12890f561898317271202b40d2867b0d02417450d8281232107ee1d081a50042072413e84e1063a212444880ad03f627e43419567059225320fdc3a1034a00840e4827d09c20c744248891109a1ce40fd8315062e4abc1ea83030d06559c16480a307e2217436b895a87e317a44a043d5862e0c549578a050146069439c827d03920e8401084e1063a1b5c42681fb249e26ac2f4885d0d025d2c500431b8742069401081c904fa138418e8849112205340568315062e0c6c1b689f9255e28149d682ed12350db634182c72acd0c6e149854100560c5418b831b255e0a3c808431b8742069401081c904fa138418e884710ee2124448814d0e721c0c38c86d72ace0b2c4ad427d829a06941d0802103920c5c18a80ad144e4abc53484cd063a21244488eab0a8214bc337831304fa283c9c4953f14c109f61648968829b069439c81fb0392008405683a106220c4c18a83170c96194432786412cde289c75392af14d2133418e8849109a20ac18d836d029a283c181827d0872128c82a83d510b909f618b8315015a289c95781fb039200842a0852f0cde431c78d8f130a01053618b8315144e4abc53483a1060e0c4c9c4828114c210148488469202e0ccc0a6827c84e7069c0568315062e28449578a328473101423481cb249907ee0e480210a8214bc33780ad06220c5418b81fb047241d486484330876435c78383f1142a4abc13943f183f60c441898315062e0f941f181d70e4a1324139d2630a0108e60e48021015a06941d08313062a0c5c325864f0636289c52692af2e82260c2c283e314d227444818a6d0bb2133483e93a903ce447c93641fb839200842a0852f0cde069c05681a5062a0c5c5088a3d255e192c27084fd21ad072605681a5062a0c5c0e48a1914b24abc3988a510dae07ec11c8741147d08e618a8021062208e4830823900420e840d28a59062e0c540568a19255e2944268831d108a1b5c39881c903f621642f285e3118a069c18383f100421504297866f04e508e61d081a50042296418b8315015a28649578a5109a20c7439888450dae07240fd88590bca178c2a0852f0cde0c4c1ea8239212a06940d388c5060e0fc6324863f06d7214ca48423986220c4c82a42258c9218fc4f641fb860a420a010c1a7015a06941d08311062a0c5c0108a2f0392286452c92af0e62294436b8225147e07ec4938501078e027c9c74225ae821d0418289bc83f70c5418883f507e223c2010c23906d610ec26d8225004207ec2a0852f0cde02b40d283a106220c4c18a83170a024abc48f8483142a0f4482c8f1502d25d2c1b08a1b0afa1a0445b436b89b6089401081fb0a8214bc33780ad06260c5418b909b07a214049578a150b0a56941b544db804206943258317062a02b451392af0a020896010823903f61504297866f034e0694013831106260c5418b822507a213ac26d864b0872114451e8a4d1e4a0f1cad2932489b700842a0852f0cde13ac18b84db21cd13ae0568315062e1604ba98ebe89b708e40fd85410a5e19bc11283d1015a0c5418b843309d6285495784da89d70c4418b920f074242040b485852e8d08961898317044a112c21c9098844b0c4c18b909b08664282010c1a70042) (q (ReplayFast.packedGroup 6 0x2b40f989d309ba27dc1118f530f120b2c2cf8a0a89bb02b447180d3004a005c13982ed05de280c0628919141a13c40f180a502fa137403792812cb91e160fa81f1243a02b441480812c3e1e14111883f04d61eba41fc0ad03e207e41628f3c8f5f27dc50382ef0f5d20a60fa81f1243a02b40f989d303f209ac41495ff02061f1e73087c71e9920a64f381f503e248744e981f32dbe020424b961f2382200c2e3965b13e1205e2a88eb6900702b40fc81f103e63cf479c82c50c1d1e160f881f30d863ce2278c1f12c3e07cc278878504221f8673087c784763ce2361c1f31ea6084436147af8b8e28323c4c1f103e63ce41098f628f0b07cc72d47838b3e1dd634884910d991d8e73b8f6304763f7a343c1e50d0d1d560f292fc8ea71544401467f84a619fa3a0c6351df51c06374955480f7054c03d46e181221f1a03cc68d00f11b7e047935c870f17cc1c340e78032091405680e68db7079491446878e6a4c3a33fc5b1229d192639a91128c8b18b4a24463f88925852307c0ad13ae088c4b745e583024ca2070c0e10f2d0ff61fe80a90b92220a2f1c4e3142d16aeb4980ac8b0b136c4ba4581900e4f622a0c1f503e24d8a29ec17b2e9914de111894a8a5f3ac47c3451584223d1a281d21d128d13b62c3861089b707d40f8921c88131cec2ef925925e50f5677382951ef109a623188f2815b0f5405684db04d210241fa88ce84d312a4134895107e6257a26dc0ad07aa136c13288ce89b702b41ea84a912a20354133895f0e76177c26d82fb127203bc01281f3002e03144828e1d2669136e4af893912a2259c27685c72b1d10262548950815b0f5413383d5015a140c26d82650a7e12a4012838d03e259e475495ed06b2102226dc0ad0a060f54132967909b5140e1ea84a90a0628a41f98a348a070f5425483f907da291a204cfc103e23e0c1098f42815b140c20480ad07aa12a41ff8514815b0f5425485430a62009429f81f10a72005caf6806f0a5e234c4c080d50bbe1cec0f380fd015a21ec3b4876f0ee212144cf880d1096220493d91ad0c220da4265857d07961b3c06282fb2ec914be01281f3002e14bc17d93fe8a5f0f54254802503e6005cb15809f018a06ec17b852f11ba27c44ee85c725e114be0fa85219ede3e0c14a8edc88130f5428184a903ea00940f881f3002e23ec523899707ea4874503962b018a0bb417b89e70812287a28ac3f311d9140e13283d489e307cc01544ed83e624e44af895107ee58aa275c3550791136e0f9962b12f912a607585fb21dd128e414922689071a2427843ef8a8614c46ab43d583ea07c41ea921d13510f561f783d5135a00940f880170906269417c82f7139e24444b586d902f613ac9d084ed11ae031405284a90f0622a426d89c7127e128c1568e6089db120c4d282f9139e25ac0f8826b127e271c2e380812c3d13ae1ea89ad0906269417b891102f60be44e786d912d60fbc3f187db0f06227c25488d704d6271c26dc7330b8e1c02254c0a5272d120e1ea84831359128e1ea89ad004a005c135896b11ae10244d282f712220314233c0a51ccd1026138846687df10244d283ef139e19344e583d5135a07d40f893631352120e138893f08cf07d41628f6687df0fbc17d891088130fbc17b891087df10244e583ef139e0f544d681f503e20be44d2921d13520b1c1388f6688130fbc4e781f505f22694204829905363d9a204c3ef139e0be44d2819707aa26b40fa802903e2005c0a496d7135209c476943ef87de0f544d6817b0c7a07d44dc84ef0caa2694154896b025236dc3be91890f0620e445483f1138e09ac46b84092d3e26fa204c1e309de07c4b6b89a902f60c040a7922713861e2406880d5136649744d7873521750fc6399975687df272c32589b887ab0bac17789cf134a0bb44888543005214c400b89b90cee0524099865503ea3bd40f88eef243a26a41568f0084e7064c13943a18bea098a1b5c01902864a649d180b702090b6e00c813d237909060c086e305b609043d787e0800f1884003865a866b00ec2a9924486671b04397431d837a0244954431b8a4235da18bd15d06450c562468c028627113421d9040862307ac2b18af310a509f601d827c860f0ffc1fc8aa485eb00ec087827da8220c9213ac035229909ce0fa81f30dea0ba20fdc1e509ce0fec05395088393132426186e90a09071e7bf8f8107a23e0a0d3d5f51c41069624b835c81471a241f74019834a006405184972d5a0062051c0a304d9069600c8081092e570a0a6c3f32c5502b606a83f5199a55d2015ce291c7d009e39a85148043034c952965c8033072400c814d0042260c13a80ef13d2069c05681a507420c4418983171432247c50e81c7142a1ce490a974b010221244228a1b06c220ac41c86810afa119c90288b7066a0f4432789f4803300840a689e9015a06941d080270a7a0c441898315062e006427d81fb04e6230c50e88e9038e08dc39c84cd03ce5d2c857909920f2401c4588a1b0b5a21244228681105620e423481cb09521b6c015865108a227640a28f2484e7008417a801883f7008405682f514310066010814d13d200640fd8a5109a6249a0fdc4cd09c624b200cc021029a27a40d2801903f60e8439c88b1242a079c46641fb834a0e84528908f124d006600c81c703930bbc01041c78042) (ReplayFast.packedGroup 6 0x517492d8d9f0f7235d244fcca3099a327a437c5071b3e36546888d98902b205427084cd1a25205668584d11a091f76ac38ca88f73126c21b8d048f6f0edc283878b8f16138caed478b96ea13345b847498022500a381c61f0c423764a358db8876f0edc38183af074637b2381cdf5072e38021dbc5070a16464ca3883b71bba0eec6b243b7876a0edc6b8466b891a4852331c6932dae1b342b792932201194e32a84ef0e0508e645487e7114a20ac11c46238d1254c2307c735239a2294454889f1122213442c86b30c0a14422f1c66b0cc615122e5d36d2dae440a2d5c55308960ed437e874910dd14de151828c82b7244c0ad847c89b70f04a6940d989ba0362233c2490e364b1a1b7c0a525f1036606c894306de03644a184db128e24e446780ad03ea00940f881f3002e065c05280c505d6252c1118e831cfa0ab4742436f85ee241206cc5ab06de137406c8503058e25942cf84970d9d0dbe23384dd015a0bb449c853706dd119e0128017018a1374467893908ce24122dfc6e929dd159634886ca8a833d4411d8f788a7f08ec7f1450383ea07c428144f187fe531a1b7c1f31ea509ce79690f91e1905fe069891481b316ac0bf878501b105fe14985430a6219d20b0c4dd12a5036649f894107ea0362097c4e7295d04ae8c4965c81b300940b08017018a03640bf81f303ce04ac485891d04e60bbc49589331c3a4e1a095c1e7015a04ac09780a525a21dac3b7918910964b3c1b78a13144a4aec17c860f0bc61e2c0d5436f84e60bbc533412f92f209cc4c8412b83ce02b4069830502fa134c0978979130222fc17782eb0bd226844b792cf0e6a4e1c36b95af275a211448b972d0b4a2164329812a825f079c05680a50c464b4206cc17f02c202b418288cb11da22ec47381e501b217a413988f702fa134c46982ef05d6240446e92cf0e6a4e1c36b95af275a211448b972d0b9616fc42c812b8c8e13c41b7812f02561594b054269844657549cc41e9814a4aea0bfc17f038b137449c417f815a07cc97f4161815a07cc17682fb02c2268497f8a2482c30bdc17681c505da065c0b084dd1295058605681f302c24bfc4c041618db21cd4056830503ea07c42f4817f0f76217496b822303d226340b089752cae24e20f4c5430a6214fc29c86810d12267c2a0897482ff02b42f486d90e6a079c0698305109a1dc440a8daf2aea145c97991af25b64acc272803100a605fc0f48463115a1ef44a241e9a2d60cec2b293ba82ff0c3404380ad03d220043fd8767001e201c059817f27a6575496341c5815a0c140fa81f111da234c47388dd0bd21cd436c822325ae1eec3db87b9109a20543ee8721256655049638271038a238c28c816104d125164a280ad25b64acc96b926727a6202c3a884dd2541251696d92b325ae595c9e994631015250626e88ce927f13744a849358f1e05b2498c5550ced24be27b80bb07020f1a032c06900c924b62ce85970a8924a639d8c98924f029c8c24925892e593a491c18303851ece02987b2923f03a4016491b83ce3aba29ec6d90a79246605b80bd0f1d245e0be81e5095524561ff81e7207d244e23d934b0d2a0a32488c001001604ea487d3e70671105e0878416920f14e42b7856d00da00b2481c81f10e523fe046958a91fb0794b7647958e521b221b5c13f06d5164605c81048b1f1e54950451b8b22146c2c74571806601d2251c5712c8d061625180a2803300640c248fb80325c422ccc0190b311fa600c87e891f30064b4748f580325aaa479c0192d4923c600c96b4830700640c148ef80325472372c0190dc904f600c813c91d70064b2a48e980324ad2472c0192cfd164e00c859291c30064af348d98032381a46bc0192bdd235600c9278919b0064abb48c980324f6a463c0192745231600c9298918700648bc48c18032475245cc019262522de00c88b89157006490f48a1803246a2446c01922d920fe00c90aa9053006489748038032443a3c7c019221900b600c802c8a8b00642a2478b8266285a2c2c8a10f1e28ea278c1f503e2536226ec4dd09e216144ce44f189ba20a4469880305ee242c0f182f9134213c416494e1130d161626e882911a6200c056824505ee242c0f182eb12f205ec069826d09e21614182887b131a053c3c587b910fe1764b2c4829900613c42c284dd015a0c14175897910520b244ce82f705f209ac48589a1132e1b642f08733107e21ec4c6868910b222b442287bd24ce2604455888d0e52465c4be837901c122ae2429215130d223636582a7010205ca43dc6912e66125415386ca907f26844cb8733015a178448582450a8614fc4c886f7107e263428486912d82544c397483f815a0c14344888d130d20a62c281f11e79200e27884dd107e25ba3d7c4970f135c54b2c47858bde5962361c65509c21c0a2c2c0ad03f213c62c284dd815a1b0c0fc84f1015a07c43c482230f0a1374081961f0f5e0bac17c8a1f0b8e28923d7c26b0f091e2605686c303f207c40f98f388d8707d40f8921d0f0a13740f987891e7202043614789815a088c17589f68f0b1374056802503e6005c17582f709b603143c281f911c627dc48c8223014a398a3c2c025002e137417b80c509e307c40f987c689bb02b412281f5004a07c400b921d0f0a09b426e81f910060bb4062883f11ba24540528e6089bb)))) (q (q (ReplayFast.packedGroup 6 0x153c39e4765838252d239ec3990b4a0f440ee872d0a160d6c6d28617081e1824522878d121e1d3400483748e4f375c0ee840b1bb60d4447680731bc21c0ca4089451b6637746b2823b0b4e0d6c6d2840f0cbb1d94435942e8817102c6eb44118ace214a205c073126612146f081dd0e56371436586af1afd0dce24281dd0a121cac2858d1b09161b2c6bf40739b2a035c6d1945d03ba142c1ab834d00824f3c2ac8373065e0e4c1ac8da500e651b420781eb0cba015c01b84110e4e37a47078df11bf601642d285490c12021c1e8840b1a3d10460ee806f082237bc6fc8e090b520f44a4a87fa8e4f07741a68d9703ba035c6d1835928ba0d5c1a693cf008215641978da528da197402b803700e609343db88010ef635f232ec5090a1635bc6b88d691ad635b46aa8d6683bb07740b881dd123a19743508d51049a35d48fb88891b4a1b141aa8dab1b2a1c9c21c8e4e8cbb35444aa8da5069e365c18580531a9635d48fb83551b2a367432e8dab0aaa4db46c881ef0226253401a80d71b4625246b08947072636a440b832301de1fac39e80832d29197601a824d01ae368c28384390aa6527c4a487f11ac2221c0de94750cb925560ee816b111335446c98217081e15f406b8da30252015c6b0948f128e36541c98a8111121ab46d5494d8aa236a24a4c0f3075a3ada4a3c0d71b46141c6a7494581ae368c283850b293925060be972c927f122c65a49398a5a1682499c6a3126637846c5842d28be382a499c6a3088a10bca568d7a923b04a40b548e78aa6239a489c5350ce923b6184830b1ba510363048da8876f51ac6e1424d9b26244c1db824d1b4a084c039424d881a0934476440d881a0eda467cd9f08be0f721dbc91d119e046448982cb0526035c6d181bf01ae368c283850109fe052437c8393005e011ca2f8d9f1b5636541db843926e5244e14980d71b46141c4898933123a517c46781191b3e36ac1ee81bf11da05a427f81491aa20e4c017804700a6365403a8439274d23b6499891d01ae368c0df88cf02320a4c0ee88ec919f233c6c84933922601cc499840d049924ce0ee840d02dd244e39581dd03ee0b0448980d71b462474387945d0526141c2808d75032e070414a8d611b3e364401b862f0cee0a2c2ac8da905ba36546c7843b125708ec9e2491d9b560a6c6ba491381ae368c39581dd03ee0b0420688cf0526141c6c8934d037e2406177850091ef00fc0a448ed829200fc0b8440d81ae1032473c2991fed238e0868295027523766cf93ed1ae9001e1568006919f0a5c6d548bb8ada0d1a3fec45f0f6e1ff49de48938a664a4a421c2ab051920f601d91b88f6f117c8b547a19b1a36a46cb8d951ac2367c6d0889308be210a393c61f0c420bd617a8d9e88cb16942d38d992902363a1dbc6190c3e51846cf42f5a8d63642161c54d00760c9a0ecc83d2285035e23288bb00e6369439387b71b8a119445d80731b4a0b0c1db839303b2035c6a941d9917636943db8dc50a9a0c24232945d1b9a1e8403981eb058607641a881691b8e35d4a5980590076043c17a87eb0e7a068404194b51ac51c9e10987269177233c23288bb054e47f245dc8cf0f6e077445d8170919f132c1db87b703b20f3c1e2809129691c9e16181d90a0e1c9a3dbc7b70f4120b65c4848b171d1ede161846503b2141c1ab835500e607dcaff87279642134c60242c3919e1c9c23288cf105a10ac21b81d90f6e141c6d28d75054e011c0a4946d00460b0c7078dfb0c122e52161c07303ee1cac0ee85590b960b0c283850b06ae0d2424b95ff0cea14ec1c888dd11c60ab46e48dcb07a2371a471cdbd1b7e0f446dd48dd8a12141c5ed840517b9233e41684331b2922ee23283b70996155436286750a760f3c5ac83c491133694039886fa7ca52a2416cdcf08c91c9e1ac81dd06aa05c2232c46509961c9c388446583b220b42329482905b133428384e309c22e5a3dbc7b709b2141c28584e317011ede283850b099a2e02236c82d08d911960ec850709d222221d2c5df07e61cec9429109230507661db84cb03b222ec0e183a50e4e1c44060886f1b390e961d288dd0996076445d81c328ba119421b844d1bde2c346ec44658996076445d81c3074a237417b83b7072636646d48b59161a14ac29d8d9d1b2a19d4286803b0aa21a846d083270d8a1fb46d280731b261d0c207944a874b233c17b83b70996076445d81c30182142c3db846519560e9456247b7919e0da41db84cb03b222ec0e180c10a0e142c3db8d1d074a2bfa467c8dd086e373c46e88cf1b59220e06a85df0b8e220a46ec8bb1ae909360ee824c91a714242838107021e108c70548cf8996076445d81c3076e14242838d75089e10dc2268e0b1bc251ac2109497077e0d5c6e186191bd60d546fb8e031c2a357c0f7830b00a636942d283d10a92103c48748cb80fa00b245fc6190c3e18848f88dc0917706ec09492bd03760edc26583cf1b3a0d542868da0915b122c6a148a5913e31a42688c62913f13842668c7090df142c43784cd09a2348c1fa8b0490df141c28587b907ea34aa3dccaff09c22c3a3dbcd990936367a1dbc3b70a0e1edc40a82fd0a0e0edc44f88150a161ee46ca846510de367ca409193086636a46c78d610476313a232c5090a0e517ca35963f08c91ee61db84cb0e4e141ca388d990e22) (q (ReplayFast.packedGroup 6 0x1c9c0644991830607724c7c1190059263608081dc9317121c45893032b8d261e41f871093071e3c0b745e98bd24d524c0c8f1098925fe14d8fd692fb0a6c7e242df85be0652209c45f093644ac40c9683001a104a4bdc099012a1422447c683111d25e69ee96cd0ec125d6205828c92e716cc1c8496f897a4e2a4b5c8f5098d25a6374819492c7187c6a6495ba2f6329ca2c495991e20e0404e49558702130a4a6ce6b1f5608ec7ab49499ec2247673a823b1fb5031e0c7818b0059017602181630e4e247406381af00b9251e3509545091a1384876488f83f20b2444748c7918e04124a2c15503b9198e34984970d9a1b2c2cb859d11f609ec2fa8662926705040a380e68de3037c0ee415f91e6057a1f5c3850de25abc1f5491d81b21c9c02188c5018d035e27780d6921f192c277945691db039c13148e7849e5b9a033c06700c6077246ec053042e15c2469c54b2231233e2a992529187142c0d781dc89234ba431684910ce922fe34884950d9522e645c88bf1e56112c78448bf886610d478848b9ab9a3cd2450c0eb2435222604b81dc90d71a4c36448298d26125c9bf4065871a0e2c2d984c48013002403244a38012128a16dc00905b50cce004833290170024b38480180125c2a3dbc0092e391ea600495568973002425c47a180125b9200cc00900311d4e00492548baf00242eb473d8012551a397c0090f5117e600485f88e5b0024ae9472b80124fe2393c00929451c0e004966c8dcf0024b2f46a3801243f232ec0092cf9142e00494868a1300248a2450780124fea24ec0092819103e0049478881b00248de440b80124b621eec00911850ede004938286eb002445c437380124b9a02ec00900b909860048260867300248a8433780121b9a190c00923dd0bd6004907084f70024450424d801244e2112c00922e907860048828822f002408b41df80121cba0eec00903c103feb848c0881af1cc4aac40af82f61b649964057a86e05ba007c8eb0d9500260ee800f0632367400480af013e00e402b83531b5235d46cb945f01ae1d4c07f91ab1b321e843f59481252a44a4b758d8e815f02bc0048d7503ba05a407fc009001e47dc2168da0815f3584007894d128a00246ce800f03ba02bc6d28d75081e517c0ef8d99063e1fac39f80ff07ba0f4419b88cf02d2368207fc00f1b3a02bc6d281df063e1fb43a187eb0e7e25146cc840f03ba16a46cb83511b4251346c940af83ba0d4c4a28d9d001e02bc02f81df1b2e366418f83d10fd644ac9ec80ff1b1d02be0ee83531b1a365c4a28d9d001e077c6cc831f22ba16a2004c24d001e00ec004810f0876089420580ae844b003c6ce822507560e546fa4225849a003c01d8009021e10ec057d4090641002617a81dd044a0d4c007803b1b3a0c64126833904f615448d587eb225602bc004945d1bce37bc1e885a506ea00341ad83730d46482a004c0af001e00ec6ce827b23561fac17a83391bee382c00483b6815f003c01d8d9d04f646ac3f791470fea1d9c3f591290aa20bd419c8369128a373c6948d73010a454c11d82270bfe458c057427b85ea127470a4009821a367417a81dd044a0d4c6f583d1049a1cfc3df912b0b5200246d8840d04f51276a2e8e08801314942918008881b0aac93243399b3a003c1d5839508163854a2e8dee85eb003c47382f480130dd4004833885eb0bd4007855308190896007803b1b4a077c24e87ef228e0894a408945001e15346ce8d8f1ac236a4232c60922a510361269604844b3664007803b1b4a077c24e87ef228e1fb43a187f50ef61534207812906320c240ee824d081a162428383dd03d636a46cb84650b9e0d441128da11b561a8ca2e88dc881b36742068da48a0f3674007803b1b4a077c24e87f50ef61fac39f840f049a16a46c383d112220ce2205c00f1b3a0eb41d589451ae10dce708945d1c09077e6ce800f075636a206bc16903b901ce317942280b34dec68083f515d9003e3818da1081607741ac800f00b210bc283870300e607743958da50d8e1aac6bf4059801e141c20580d71b46077c1de81dd069a01cc39685090a1637ac70a8df708be0f441ac8da50c2e1824692400f8a0e102c06b8da303be0ef41e181dd069a01cc32e8deb1c2a35cc6fb8e0b06160f44043945f28d6506c1b98d8b1b860d64469880b006e07bc6d2800f00b2361a32ec5070e06102c03981dd0e56367ca2f83591b4a35d436386ab089235fa283c40b01ae368c0ef83bd0e0601cc7018e011bda37ec2a785a50cba141c6fc47038e06102a32ec0730816380c0ee834d1bca117c2179533090a01cc70185090e5615f435586c71a69141e0ee834d1bca0c2c126945f28d60d5c6c088bf1b7e37ec1ac81ef1b4a103c8ee93d083bf102c0ee835900e61cac38186c7049a36940ef865d1c061aac08a80d71b46141c27e82fd09fd19760ef840b03ba0d64039872b0e061b1c39686171b4a142c32e86091c2a1aacad1465d83be102c0ee835900e61cac38186c70e5a185c6d2834d0a1634b43558deb1c2a34c46fb8b0d290a2c1c22f8e0a83bf102c38181dd06b23694207872d0c2e0d3403985070a16077c7088de91c0a383c6fd830b0c3e18246988df129022c341c48db51ade168c11d865c8e070d5c0ee440b83ba102c6ed83511ba6375c3938dd511da01cc6f087031bba) (ReplayFast.packedGroup 6 0x36922f9c1e523350fae2f983ea92ab06444aa466b8e7219aa18ec3c1063937761fb92849bb709ac06c4dd9895a0ef4295838f004614b4213423d85a608f2188c549062100860f180209baf154c92440b5859202d26eac5a725b9374e39b926e9b9f0c0cac247078e621c1a6e6c3e729d1372e805909d1ffe432c2d490b49b934eac07649af872626ba1cac395075640ba1cad033072a40ea6ddccf907ea2b926c3c3ab1b0d36d66dd8db49b8f3d34af18ece8b5b3d7c2d68fbc94c309ac06c8a609b8b26947c14d119a220f226e1cc0b0eaa2c826e0c2bf242e200a566cacd03e20aea506c437141a41fa6ddcdbb07520ebc8154dbf8036082a6ded1ed099123a690b88e89b7740ec81183b5206d36c61d68db107623a1a6dcc69508f536de1cf90309b6b412481483ab206d21d6a15887522ad2f565e28bf917aa2f941588bf69b6705040b74db1875a40a26d7c53b0b6a2bfc0ef4a6191562982505d20f141648c445c47a1a6fa36ba1dbc3b70f4136beb6784e109c62dea418c7351062145a24ad6c102ae12541a981709b5b1a443664dab9156077a503ca0703bd1bc69df80670de2082a6d4c5f12c413696170828a871702641c54da380ce082a6d0c59b0a89367e0fc8c269b3b13a463b46b98e72194435c866a9b331b9c97d4d97a9d20d826cac6e903bd364e33086671156185a6b9c0c1020935c62438baa948f1c8c5234c6d9ae235cc2438c6c9ae335c46334d91828e050401647898b3e1e226c7c94529ba48726c6d5f90c2d362e15096449b0f1544b1885d09b0321cc3f9884f1c5935fe8d18e469afb14a43fb4d7b82d62464ae44d77a74a109451f4d75864208226b9c48d1ae3122c63042db986204542448c2e80f31a4c16d86c700f21c2c33388ab0cb90896299853b0d3e08924c6c1b5131935be30b91c9286935b625984fc86870d0c1a289d29ad723c42614d69a7222c826b3c1d5013a200a6b2d2112181358eb458a5a9ac31094b0048ff91fe26ca37bc5630a1d063e0c8818f0ded357e27184e116551e2eb95878a9aab355458f84df1641355627195929aa70d8425195909aa3006c1a34d4f8dce19ba47fc8ff24ed3536274909e8a1f1534287831e93ff00ec72e46998d3227fa6a5c2131e7d0eb6b169037075a3a326a4c5f12c4534d6021850a9a630d240b94b97899a2e5a50ac06907ba28541a3406980d2055c1a34d2dad32219a695c0ff2c3934a61ab86cc933b08544ce4d1d87662e02689c5290a6a19ba688c391096a0f3a666c09911e20e4252dca5b11c132c62229602900b1114a5c440184462f921b8c401100a0dc22d6cf471f4e3ec42d4c5ad0b5132662a8844b0dfa58ca2d4c08907a244942d44c718e1619ba631c6e70d9530163c7802d022e05ba601c3ad075639e23f0ce5b005608443f0961e97bb15144eb840b2ae12f463108fc4972b16d40ef4b8187a2506c402840096ff3e0c5acce892bad2c3e10b8762961b3f4c10b8e38960f055c34f4a37ab6a28da57fc56b0d3d2bde1c9919895e71c9c6c14acd93ae0afa537c9d7232129b60ed92b906b605ba535cd8302ca1c9a534c17b0db5299e05289b094ab47fcb228a5494cb44048e08a5483b311440ec4a63a3b61322530c5b90a89297e1bd85b8883f522420f93ae94bb0d2ca5395a49297252c4b386871209296e021817294b31cdc35d40bf817e02e446c4a578aa657847f146718aaa1b9c3384a558ade1a8a466c147119923fe02188fe94a302442dc4a4f8b8e4e1a526c7290d95292eb8f91489493077c504c2251411291e2dc88f2948b1bbc1744a438e46290a4dfc9bf0e790b9e17384b729bd28ce2da8a32948716e44eb4a41823a25d251fc6f529d528f61e483cf06fe140251dc5630ac23fa251cca1b0cb928de39380cc8f5306d439387a900220322519c2e5046528c638191e8945f0df43cb4a2badee44f2514c0a516ad289e5ef82c71829289601180ec94471b9c33a85290d3d03fe18a80fe9443019c1034a1f86421a8a386c70d03bd2876a8c842094371c8c17082be9433018c1064a179f1e3d9c14c8ed4942b124c0b64a1388ea0772508c3210419283e0ef832113ae08320add16f02b5271e4e390f0941b113445c4a0b917211449074a098dde1512503c8130d321512502c4e9169d07ee0e681fa94070b1ca714a019dc255747eb49ff868615ea4fec1e712361c64a2949fb9a9201d24fccb05158a2c0c56982b115b51ee63dc84cd09a22c124fbc4e1251527d647d879493e30a1c17486f30a8927b611b89c98a6627224f4c3f315e1279e76186b11d8d279638189e3876e47a24f0c5052e4a0f224efc9df089a113c81649dfa052114482549dd88963bfa4edcd4309d22e3a4ecc4e11739275e34d86970a89275612280ad04560b8c3c781dc93a723d44e8c8f1098d273e7f989ce8b6716cc0ef49cf87f62bda4e6d11d0d9d272e2f182a8939314ec34f49c788a2113c84449c59f32270e770844d1fa127060ef82e908161a7a4dfc2e303b926f60ed893302d50bc62fa82f1046d26e604980ec936b00e44cf49b382ca077223ac36108ea0d9a4d8c17b0ea926be2e98ea8935b023406249ab841a060c40181dc93531c8c36441b7836e07724d3c4970d3d26964be8edc934715844cf49a19d720d824cfc54d289d2676028856327e9265e0b381dc9327))) (q (ReplayFast.packedGroup 6 0x16742cf817102a605440ed826d26ea07843f08253045e026c475893e83c3167c136859d0b2e0f7482c83a111d6407a003c2e50b3e165c2ce8817100a09b40b88153220259940b984dd0d4205448c3961f1e2a45a43f08cc903c2293400341e18d7e40040f048c981222324abc480582e2054c880815103b6461c0b9966509ba1a84b0f880522d21f84129827b000f28c44ba95e1196238bc7208e271c5657940034cb1842232c47a782971e7520161538805149a0f74131481785ca05c40a991012cca35fc2cf8f65102e1374777c1710b2e16740a981db230e0d7c777806904c609ec1f390310d953d960b88153220259940b98d7f0b3a167c26e81db119a0a9c52686cb11d63d5c40bc81704d93d5e117826285cb461c1728c6c97030b2c1628c4285cb0b945bfd1011ead0b960b8815302a2461c880817309ba0b94135893915fe2dfc2ab804711c216443fb4b7facca09ac84b826517023c548b48cc916fe1f82003c297000d3c5626e8145119a0be42c8850520112e0640b8d7e96ff28cc0ef840f0bf9205eb0f80ef2bda0eac716881700a23cf2172c17102a64404b32817309ba076c8c38ff3127209b457f82e50aae0d2c023956926ea57b4470826326ee026c1ee893f05961abc70e82a71ec924feaf6961f16fe2e0467f85c707961c3478a48058fc20a8440242e582e2054c88096651fe60b94136456d927e0452172d187220224e457f817102a659940ed835f0ada0d1c77783e704c6476c17281de9fe705c40a98151230e44040b982670b2a18547f99055068e0d7c02390590fc2414c1768148a0b3011c8b350578fc25b9c5c0505589ba05c40ed87972dce358c3f04ff38c2a166c2ca826709ba05c40a99187220205cc46682eb20a61f84b45834706be45048048ff30fc1414e6d78232a09717ec89880eb21d140fe49b893b15122c5c5da8ba52077179c2f94fab9f562ec2818c68d24050ede1db81dca05f0fa40749286a03f09b436590178bc640041d04d87ac3e57b46c38d7e9e8f4dd46fa45159c7214547cc4ea18376032a28acfd51d423d1c0288551006a14549f14fff815602a45384e0f9c1e3ef2740c5fb1d012c365868f869d0303ac1314e199ffe386410b82111d012c3e5878e5a9b8f08448d18f451d9e043c6e34b819cce57b4b0f83b31c5a3e047bf80f317011a7e28083c50195128e0ef84a30d3d404e00d819500cd40462ab915f2011201640286af1ecb583472047178e2e123a402c2931ffa32c470b8e2f1c8238ac01c8804996308448d18f3b19623d3a29fce7b0a7e3d92805d37504d94026af5850d1c763d261088f4880e300d403850078aaa1682800c5b10b6a09327ffce8f1c36085473f4ffd849e0bac7fdca3327ae560488281df057226fa7fbc12105213fce8a0865fabda14347c44343868647ea32cc0910789147e32f851f0cb13b061b48ec09b9b373491d4f3590fa3cd27f4c26729d13f962708bc89f73473cb8a86cd0cba1a3c47594fd045a0e827d6c2532b2d3a5674a860c9f572eac58b968117513e9e460826c9ec7202c0fc82711fc9232646480e0961f2c3c0154f5f80ce4a1a7abd3092bfd09ee35f827a9e7306c40334f37a27a3ae423d847d0aee53f213dc27b0dce24c279ac5c70c193cae0528dfc8a2b145471c4f2582420a3a6d8d4e729750eb66d883ad20453a6e46483e2972f0ffc54c48b389c613845cb4273a1f209cc22188b284e743e474d82729e37476c1f34ea187563ef22c7c45f0b1d3a7e7dd843b1db9227644e90a51d4242241d98e9e9e33185c8e4959c9e2f57dcaf94c81885e112476f4ab599022ad262ecc5d1e2b0fcc1ff8afa9e2708742c3879b112a2962788cfc71dc210f47eb4f0d9f5e0e9c7e14bd197a23dba784c53323e60e82783d6112bee3e547c885a91f253c167dd84391f893c0eb7a86169df718247ce4ef59f423e642178f969cfb531473e4ef184c63bbe2fd95a89d8f50c41f34d6f9ade0f22760c17d094d06e60dc81dc93e323c4264418b831627c275fc0cd2d16541a75ec8f509893aae0da81dc8ff31fe4a744ea78e52290a697c52924a1317658983f51a5d28361f68c5c9417048401646998d3220fa45cca0b1172113c5064ea5a9f63d92744cedb1f720a647b643898b660e22742c70b0ced25bea4c853b2d110ede4b783b69d07569c090c121023a077273ecf951d8a39ba72bd5730dcd16ce2d785b29cab2e341ff8a7c9ca7301c1ff8a949c9f25cca1a865c9c5312b42114cff9fe62bac1fa8cfe9c470fec1fc8a969c3b54041ff83f3158538565e383f3179d384632e8a109c1f0f9c6fa4e019c022aa2705cca507fe2b02704d59d2dd2077a703c5b50665381634d92929c07148c28749ff807227fa183c30718a938061ff8c649bf70ffc5504df99392077a49cc535127137de57283ff1a0d2e0e5c183f5150537d6a7f972107fe53fa6dcc66f279a36e26f9c8c907d137c639283e89bdf2fd41ff8a909bdb2ddc2c38b789bd734245f885871a0d37a64eb88e89bcf3b8401b8e729bcb31646158b350efe311a6f0caa907ea316a532d29514c911962a48464922f134c48b44d789de554a11cc4d7047110261f984088d871cd43614dd5877237526d2d57f29a911e62ba84788a6f18bc29b459181b6164219ac45106691b9647786e4925700e449546378c6e) (q (ReplayFast.packedGroup 6 0xbec0b981452432470489181e100d2001c0dd81bf05da0b543679715239e08bc373826d04c619dc8ed855911360f345f28bc517e62fe45f88def26810b5633980ff12a63f4460484e1183102e616a817300d202e4367817102a2486415390fb02090b5603480b9239e5c5436781e12432001c0b98129238209b488091870a0e4ba436686e704c61a3c1b68bb1162e2a2439d83ff12822ebc26482d524050db606c806901725c5490c91c12202473c283826311761b3c0b982a7022e0784003836d05de1c3c8ed8149008e226c1e68bf515222c7c6aa8cba86db036403480b9243205c40b986cf054e0bfc7dc82d58ab20d9a05cc1e100d2001c0b981292202461c05c81c517662ec458b8ba3175a1ce416a8a8906da2e9c1fc84e7232e1b6c5da817b05de2e921b6c1730b2224141b342d5891659241ff8849108e1f348c482d5176a0be41778ba1174a0b1caca42d58d0607942749233174a0bac5018ba0817348641b6810501720be425140b985aa461c0038d2b06da461c0f08007127e25945948c151832296c8cb80b917ed24fe0b98069127e255c4a9436d85aa461c003836d05f234ac251c173243234d21b6c1e1000e2dfc16a9187000e34ac0f0826d01b20db42fd8d6286db05cc0038069230e078407f8df506da0bfc153903486db05cc90c811705d643ea16ac1710296461c88081e12432001c0b991c103e622ec16a8bb317462eb4082848b0d061ce458b8bb102522a241ff9539128221245d7882b112211a4201836d05de1ba4531436d962e07941108129176a13a49ad8bab174a0db41758ba085ab07cc45d921902e6001c03481e12202461c0b8814b020a0884094826d04a629746b882f905de476c89884a31b9e2ca45f08a99022a2fb40f380a502f609c416a81a29b9f03fc4a944a38e161b9c2514d7192ae03fc4a98b7f9652305454c92b1183129766fa8a5d165230545f08a9917fe079405292b10606035460c92e505de05ec5f64a5d81fe254c153895714471c2c51181de92af0a9c3394953ae1a3e1a482c04711c122ee0478a5a913f1944a63480584ce0bb451982332b0237e232fc559279914568b882fe83c305c40a981e086bf17bc135968b26490b960ab934b2cea08320f0c069230e3c0c1b2407ba126117c863406985ca2dfc90c81e106be04140b981bb16fe0b940f0835f00d2297403d95d1100901ee0038b7f05ca07841af80b914b605c40ab8957220201ecb328953090e14521afd21904da17ec0b896ef04c507860f0921906be04122b4c5530a7d0d7e0b981bb03c205cc021807b02e2055c45d8069220259945bf857d000e16741af85692ba2033492d865e8ad302e452d895f12a62414b40895083c30b945bf806902e615f490c8007238203641368df5220205c40a996650742098c3948725149a15a480f910311f624b40f082e905fe06fcb5c962b17622a245d48bab113e38325f9cbf3090e2fc2664cd711759318e1a583c885cb48640b98c6300f60b92658c1f32002178c13d4c6396fe05c40a9806904da094c12781f3243205cc2ce8cb10d9623ac7ab88c518c532c62ce859703e60a9c13d4c6382e6318c0a380471ddd318e0b981710b2e16740a99219022e23840a490170cbd2dfe2cf806885cb0f74082406980d2001c880918702e2054cb3282e52ad2155c07f85158a2a3e1a1b5cbb317460b1c5d042e580d244040b881532cca0b9490c826304da05cc8c396df000e04141b5804314b6164475f80ff1f790b960b8815300d2425c90c817307ba0b942b4825304da33242fe4a659466077a4a3c3ff1f790b96034817302e2054c90c83dd020a09b48808939230e2bfc00381df26ba026c07f8e0e80d3099c53282e50c2a001c0b991c12202461c0b8814b00d22ecc2d68b1705ee0bec0df8673176a251c5d545ad97662eb4245826b1512099c5cf80d3060a1ce45d1859b0b2a036430a8dcf175e23d44e0840d174a2bfc0bd87032b7a44ea034d18702e6001c03481bb1a5501a60b8859504d605cc5bf961d1b06032c048968b072601a42d64b7fa30e24fe00380fe902f151457f85b285cb18540b99101230e099c6d79053046a552417582ed0026142a117d1c12202141a116cf5d1ce208ec7e64007a20205c40a98007161a59948cf400782e2054c17280072e2a473c70895fe800f001c17284dd02e2054c0a8910102e6167cb32859d045a011c470865f2bda0d2c2cf82a724b608bc2c8947b299238741628dfa8cbf076c9628a4d0d9623ac7ab826d2b920f74528422f808e0a9c0a481bf0cbd08b617284dd100a16740b88153220259942cb859f000e205c11784dd0d4205c40a9815103b6461c8808173238224fc52686cb04c628c434688eb045a0a447ab8cb1119a2324af28ef4927f137480b910325d209ec39288c104a60ba433082ff037e232449f91f51c7524fe8fa8f48919330f41628c2e900b16740b88153220259942cb859f02a2076c8c3817307ba296c0dd81e104da232434686cb054e43ea117d5c904d907860dd815103b6098c87d82a71499001e5bf82e502e2054c8809665000e201426e8173008e23840b8815302a2076c0f090112b9107862ce859f09ba09b40f087e104a608bc4758c63125920160b881532202599400382e502e616740b888052b92457c32f480589ba05cc02388e10696) (ReplayFast.packedGroup 6 0x28f4521959b0a0a0e1444e878b21ba43c4765908b1cb237548064049800e18543f98d99069e57742108267016a01240b2822506d658acb138c030ad10dae1b58b81022a0b2461345698056589c4a687e1006a45943af87f50ad20c8a112cdaf2a9226fa024c0b5000e18543f98d99069e5774210848504ce09ac06c816b257201240a883e91462089417d82ef20a623541b48d2b119217a2112c615000e57740b58151146209ac06c80b50fe601243c7834f25720fa48ff8d990842121413382250b5a371c46a8e8706d217a22d6c26b135e026c402836d21ba14140e488b905aa3aca112c615000e57740b58151146209ac06c80b50fe601243c7834f25720fa46cc859b0b2a10842428267044a13ac1768805125e0da42d688c9090516b63f08bb72a9e14fa05ac00704d629ac00386150fe636641a795dd0b36165421082670afa09ac06c816b23fe4ae40a5815107d228c405a82fb0b260bbc065871120a60e4c1e08ad3119216b458b48c99c962322569cad31a4e3c1c7754ad3ac3e392caf08d7114cf0b2c1628ce0816b05ac0a88a31013e001c242826704d6299c06594d305da22e405a88c9175502d66e78be50169299e13580d9044a205e06180bb0f1d1fce3f98d8b24391fce003861505f20bac17b95dd08421214133826b20a61fcc28280cb113a299c1b647f384ce185417595dd20a6001c17c8a6305ee0a4c210848504d617fc1c988170e06102c68d84eb079e14041bc8d2b207e587caf68d632bc22b4cb0885a7280a36dc3f94ad3ac522b4c73080f31c4d34ae3f08e7f1a4f2c846e780a515292b4e58182c915a5346e1548a4982ca1a7e39393248843166c210869f243a4784b22869726da046415091692a42349a34fc421000e577424282670c2a15f413585ff0d3e1be417c82fb05de032c8298e5b1a351a7e210859b0c2a09ac6a7869f1a4e534c6da8a489a4f3a44524d0dd1f1d1a7e30a84212bba099c135829305ee0bac06590531afd108630a869f05f20bbc210921d2c8a24fe08c872a884317fc2be8007090a1a7c37c82f905f6346caee86151b3216fc210826b01b2164c388840d05de0d3c133905315fe396c04f947307820f8c6e4893f1a6a389249fc53b0c3209ac2ff8d2b1b9d1a7e2cd859504ce185413580d90d3e48748f0964517ba18cc08c82a122d2522c1768a3c8d3f166c30a80071a9e57742ca848504d603642ff869f044a0bb4402893f079e06ec06180bb11b124fe1c981c109ee37e472d893f0905205e2cd859504d6036440b84eb1a4e0f12112c26704d6036417f82251492151439187030816255c28083cf078a386c04889c1264a47fa4abca3f2dce4aba34fc59b0c2a353caee859504ce09ac06c82f705d6414c34f85450e06102c4ab83cf078a51cc04888cd0551255e17582f7052609ac4ab85011d7e35fe003848504d617fc72d903f1afe399cb0f8f531baa38b275fc3c10552132404693248d3f09ac06c853b147a205c34f4cf19916088c6784d51870e3542439c0911e311fce73c95e10ba221cc3f98e69109e385a25cc47109713a1e3f08e4b17ca313a725ce4b1c4939feb13853f087208b2725ce2104223baa241cba3176a2e945d58baf09062eb205acd091a16320c669873101692dfe8be8b7e9c931c2c1994475a39211d26c9c26b01b2364a6e7cbbb17ce088c6e74e478d82001a721ca7307ea2cda717cfff163e02945484e1b9a765b9c1e649df83ce009a4eec9df1dee2774780499f933e3a3a707c26b0bfe383c70d8a909acf076c6b34e1b9c5e267c0798e472dfe390a4cfce1b1d0e00d44cf8e7e9c5f392c0798e8e9c130fd45d4499f8ac63a3c4cf8e86880310045dc4a138b9a13947644389872650f444e8ea923920e2470484b5142517a65d98b9f151217a45d44e0f9c9240e48118feb2dfe3a2a5fccbef15222c7cbb08bf89bf71ce46e841e997de2ee454881e9163d313662683f51549284e6c38095142511d630b85eb079211d404c8d1088eb0d841358d87001211d46e481dc9b6f452cb814c1f927a4bcc60f4b7f9bf62dfc1da8db69bf740ac824839d2065361e30b836100125bd218dc3230636267a49fc93f2a8a361a6fcd051200a40b47268dd51d25361eb0f8d870b4e3d4a6e7cbbb152a4aec5fd4be5ac3e57b41d58d6294cf1f8473e8bf9163e2a445338be49b8f1f84549962a9b032a141fa8b849ae3371c70f8e2f2c0a38da6b1d1a31c5d349e13594d30782070434f4d1b9a4e346a5dbc115178e2edc54585e98e7217a234fc26b01b2298447a869e9a57587c6bf90572bda57841848d3b07560c7c7a987f303da169c3c68f7f0ace3cf2693d61f1afe57b41d5893e9a372ecc5d08bab0d722c5a036c1d700d92f868f2858a96ff40a41d1902095fb04542448bca88431c0c2104a638dce5aea52dca5b15f9297652d8a0387ea280c24684871a4d296e24684871611280e69083f50916346a4abc5950b3609ac06c859311ea14022b6c115091a15b21cac395205658bc811493fac3e35fc28e85511b01241600e901291770a9c8dd459197622ed42e28ba689472a946288b3518a6313c6158c4703c620ea1b6cc57174e0b2461d42d585aa02ac0548a7c85ab2dc40528ae4845f0c846d141e18d5e14fa05cc121051901a6023850a800f02e40b99219000e06ec08240078172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5a77fd02906263bfa2bdc4c90e4a15ea71fce3f1d6e3e7a351d64523fe1a8a3f9c7f31f113bae25f838e9c43396c7a4802a9a5b587c72d802b2c4e3d048168eb69787278cab98a30834f069c23549139cb61d8c01582171a5901c60159627129a014c03848d38a52244a434c6e92a3111ae7758e251c4248bc03b87570ebe1e444348bc311a60ab4235503fa1e20ee48454d2d8ec600ac4a6901f1a5a507281cd039022a2cbc61a8c1b1742161c85f5039985a0fcc61a50359cae4b8a80bc0532065363e90e91e10c66363a502ca0509ca405a502ca05195101c601a93a700e140ce038803527d538ce7198e3ea06359cc8cc9444a05b468c10894e4a04b0a6c9ef450389ba140a1c5c4b50715224e90e88931599408e89894311d01408680f8fdf0a9e3f8280fc54b0a923f8a80bc4e716b52836b1283f914191c7e424884b112221f438f86b493e31804a88406d899201b44f850138b2658e2808c25113a932866508114a01b1cd428c415ba696056a804c33d1d3540160218992a00301942614bc795160fd45e34fff99560fd45624ff587ea30027f9cc3d18ce31a461782b118913ee65a883f514e93e6e04580ec9eef05142824f5d9eba3b727b2c43720493d7614a8f6e9eaf317432589e89e73370439189f083f707ec85d4f2da52623249da493580fa24d2573c48b15cd3c862f895f89a8f16546a3420f8642083a78ac34907c91f763498e7e8e6310b476f46ff8e621bfa267c7dd2b0e133c6634f079a264f341c44af187da0fec578457b83be15ec47a49b99372327c2708ca89373137c2728cbc84b7096c4dc493383b624cc0b74f0187ea122c67d4ef784263f026c5cf831c6a085c7e047f38fe638ea5f2c36129d201225dfcbbf17c9295694a8a5491071ccc44148d38426234a139d3d51b15062e2428272805300a40c5446587661192074c0e926153bbe0718f5684bf16c412f498f83ea263a51ac0d904d628d2529c0d904d6294a4afc0d904d6257a342c7350d093b3639895b0935707c44d54dbd91ea36f247fc16911fd107e296841e9d97078c94e4021860a0082523c729148d0bc617895969187010c4614ec9888e482a441c3f711051ae624686b899330ed464c48b3916651524f4d19d07fe27a2763c5fb1d7f28bc1a0c3411b6d2e0ea9794c893af275c73f4a7b97060ffc53d8b829d6757fc6fa4e879f5a077a73fcd67057d39b60538aa89cc7029c5d34e599d8e3a02183c30707f60fe45564e4b814a30aa5f0c0a914e9097e12f9548976f2edc5f048d38d5a234a722c5350d2e55c2465c07f1195365e6cb95fe95fb40d486686af0d62436a0c2cafd0309389e46a81709c4704841444e1b990238667e784311dd117de19f85f707c532862458ca0943f139c53a46378c6e566450f4cff87ce53a467f4e0fa9ba070a705cedd006e39ba6fccf21219210dc86b4def9e5a43b421e90de9b9f1a548e243b788e611c41db4dc98ac615348eb4dc787f20fec5894db7923e0fa26dac8f1071128be016891f145d36be48f88f907c9362e06c940111f135a6b078d68991f1a0c6474d87920a082a479c8f3268d2f365e68ef49aff1a04a284d718e3649b2676c3ff07ea33b26b1ca7507fe2d5a6afcd5f1ad1351e19f8360940f079428c49db983213a459449d993b6138c4ec44d589aa281a69bc7390d6d28968b9850b144a0522695c0350076387a693cd090916340a68dce570ce933fe1f283e301d257e24e7c9cf19fd33861038f3922e532d67118dee99471ce439a873b1a8d247e072891e980704843974a7b87e629ea34ccbc9196a31ec65c869919192fe621684451f9d2f367e384391fad2f2e7bb8f3b042a38aa5e1ce21245e507c77546998e6e223a26ac7250d3106165e08bc517862f2c5e684d50309112e5fc844b1805309e38191ec980759ac7d04bf99fba59a47cd4be5997a134465b4be1996e133c64f4bbf899a13846634bb789be1334651460d8b0e18323dac587299512ee6fb87b48247048c25d444b889610cc7e74b81814e03e2569ce6d27a6398a535c7230e52281a521d3751d723a0251ece811d7244c23dacc8315ca334c6848d070f6a2fc2509c9af1c1522b64568d36935f0fe4b87499fa4ca3ae41ae49699c2e085c73b492f918a05aa354c6a90ba1201610483210dd62012464c5290a6614d4a458a6e900b08241038a210642006c00e89688fe7085c7ec4049809211d624b8006880306c48ff438991ea13220f4d54f1d9a0452024c389009207a4aee81b11b0d0eb601a805127c50e268ff92b9224601246c341e980921fcc1d684752bfe201417782f904ce09aca1e91c923c20dac1c4840103d1226e028856317c111d63f980492bfe11d47488e0e88eb099c23a488995322a341638a8a8bd333441fa8ad0875b001c2428267100a0eb43f9804904d614148e488891192226c1b485e91c3239141dd83b9210e084c7fa48c9abfe2e9a444c26b2bfe38bc5fc8a1318322a6c2c18bbe86df079c1b743ad8fe6012413585ff2bfe22241d6899f079e38bc5d348898a0a2016024826708ea1fce024826b28e658e48e48d528b5b1ce43594569a7961bd431c442193ae4782112c093111102d600a94cc8093099c30a826b01b217fc2ca859b0fe63664024921d23c259140aa8bdd0d2e363ca45811915e60bbc17682dd0292) (ReplayFast.packedGroup 6 0x161c38f86511671233639c889f03ce145c425876f05f22cbc1338b17165a0b2c06980fd00de001c2498b3b1afe2ce2463c73914e6079c44f84e50a2e211c43b88c7165e476438c8b170596514c59c48c794e6079c1758b330db23abc59c48c38b8a139444f804b18fa29ca44fc3f907f62cfc1358a72907f1ce439a8c768f871ceca95479785120a2c01194428f17306c6cf8ba08e9b4d7474342298b4e08a2378ca4d2ad103c601c80f125a51a6641c929a8b6b409c8149041085a41122c8c77506a65b02281d11101f1047e8f491ed023e05ba24ec2a1101111ce02d80ec88d736c42c843ef8e720fba21cc0511e850fbe39d8c7283ff134c65b414dadc653c206ec6091339036e9c08d190b8e3452060c47313c502f62b181fe810316fc4b9871080e31b141c6404b81b60534025826b010202f40dd807102e502f6040804b01b602dc06080bd123224bc46c8a3701ba230a082c8c502dd036e0a680812b9249dc24e81710096020408280db2b9209ac24b96df125d0f7665c8cbd0b8a327a1c6c93925f50536040804b029a125c0b98145027e45a424b92190209058616e8e22829b012c0a68145028604fc8b491a5020a231c90c84dd0a0605841f7894312be25944a88651058e0fcc81e414d809603bc0b992b9071a35cc00b81f10a6207d43fb82f702990e366bd804a85230a445e6404b8102012c003438b82a236ca1c4cd6105510aee15d8e0523210dc67e986091fa90a465fc8ef4851b410c7ca41c989fe22720e3c0991dd64e2a0e2c4250551069e1c58ea88097020402541859cb61d8c10987c6817f3c6c52140b1aa8a530461c406589c613845a1404b81620594032804b02020f7469a8ffd2ac226cc47f834904ca4f04b73819305f256ca058c0b100ca012c04781f304d6236402282651a76125c84b836081630194025810102d6054c132808f1a764c342998a1480e3125cb6f404b892e02fc0b28065008601c41aa810104d6099428588ff022e1c9c49c96df01620a4c4838493069e47b4466804b2ac2477c15582eb1b0e126415080cf072603bc0c28eb71c8238dc71584391ac906161c98f971eaa3da486087c3103e1d34a0993d308960f047c940bf80ca01c41aa8101092e59140b5826502a215f4242826b127202c41a780cf2a4a05ac0ab89e32c8a02e405f40cf94ae468205fc16b02ae591478b826b01de02fc34c8114817f59cca22901729f102c613589390aaa071c97d4071892e0194080809f090a01c4b8982651b2e02c402181650a1623fc08b89b30e4e0e4c0ba82f905d6370c0ca80bf11e207144af89670b8e252a05fc26b01de012c71f8ca32e5e4e4a058c06500e202c417c82651b2e0d8424984970202027c242826b05d6033c32296bd017e14149108dc317ce05ec59040cfa3fe59142ad828d05520cfc0fa842518063c5c0678dc316420e245f440b182d65914032807106c20994a748d970926125c080826b01de061433982ff034e07d405c8a41017e14d4067850501624ce20d3ca3f0e5a14046b4846b2eba2f220c2c16b02a605448ff964500ca01c41b0826529d2365c24984970202121413580ef05de388c0a680bf034e0cfc0e4864523761c2c262878b030a14841488f88830b06145e442919fb63f643048a2683935c4c077855b107e1c4426584ff039212b42358bc917762f9c5d582231d49072613580ef0f2e17640e48bc5179e52ac2e48ba0839359cc81895fb0a41069e6a98bc30dd258ec0e4414d8926150c0b083ef13c6069a038c26500ca0404038849704d605342ac8e570cea071e17c866e829b09942498065020201c40228349294e125c04f848504d603bc0a682f905d60a340b2814111fe26cc150872717860e4c1e18175032a126426087231b820a446c587f313b20dc416481c686e30dc427084e916c10dc666e83f319c90a461358dc31abe328cb9793931fb50a36b22816b0552054460195730521053602294a704d6142c0b591ff029a0544aff8bc3039202fc1e1816112a2257c4b289430ca20fcc6fc41c98392541c27f878b1f7d071e6c58f8b1f1a071c7ac8f810c120dc20a6c1f1008a1a8c05f8d7c81bf3f8c22784351e5101c6a538f1480cb041406f826b029a0194aa4825f0b6a175c84b4065a34a041406e814d069e57240b583550afa037c06d927704d6125c2498939212e3d7cb6f91ed0de2233497d8065120201c41c681c880e3132c13580ef072613d4038891302320a342108547113e3eac81c8f0b059619447c74acd85963e3a44fcd2d113d244e51f82fe92034a8c27f4065879e01942619507141a1e2c710489f8056589c52b919880e309ac07780712c0d1bc6b1595ed1f550536ae4816b020a037c06e80db234a49dc0a681f32a9208c4b7385330a5614ec24995911b7a497c48083ca829b041406f80dd01b657240b591a504d603bc24b8493029a0d84ac897131b2e48ec29485330a721084466889f2c5600acb138af72a0d053624b8493020a037c06e80db2b9205ac93b8349008e263c0a686f10a522b320a6c10501b6572406e816b234a57fc48988cd038a25440a6895e959b288437885331599244e08280db2b9205ac06e8047131e037c8d2826b2bfe0aec44f90351225227e5d58b1717662eb45d0961b06d6079444f491384d603bcb158e5b122638541638bdf07e6)) (q (ReplayFast.packedGroup 6 0x1a6617b869880cb02cc03284e918d11dce07e8773222d2d061a99374967f316c2e38d22967b3f042a68f9496772b1c9558abc867f06241bc896b067e4c7259cc9e909c2317259bc63f1bdd2cd6a23940b109d2cce1aa800690eb0e9c43a45d78bae001a598c03d2d2d2cbeb7c8fd8965b3a2c0d08ef8962f18b40604af783b60afc50c42bda4760af2539c04904d92236391872911191b7608d93c284f31b7413c931a8b23056c21243dd85b25c6a0a9c04b01b2125c0b7817300fe1e3c0ab8153239e1b3cb8a930705da09b405f86cd0dce0bd434794150ab227620a9ca73092e05cc0a9804b01b205bc03f878f06b2165c98394fd0b2229b42ce82ed04da0bdc05f89d91d0618b4373825307ba27a45c182d92c390f76290962b185e30c42438fbc82a7012c06c849714e605bc0b9807f0f1e0d4c1ac8597260e53f40a8815303aa29b42ce881711f236bc4e7826d05f60bdc4ec94d31d0618b431584c52b4214845df818b07ba4352539c49702e629b42cb859d092e4c1c932804b01b2125c03e807f180a1b2c34689d904d91cc6049873087db31341fd83ed154d0dd602580d906ea238252bc3e304be0f92524d4f7079129066a58f7c946f07544df4a27a4ae3e2a505c1f50136282a511c2931bc528561358bb083a317842e381d093b315144608eee93533f242188ee2933b1c3c3644283850639124b9c6d90e6a1344b30929e8c9f187c6bc46418c82193c8ad4967a39e5c5470841bd837a244a4afc1db200a264c01e929688f729ac23d422b8046004c11588ec92a33d1c136494b9ace3a9c16048cf88a2233a4a1c29b03b124be0cb94b49233012c09f80b49227012c524489382aa224a486c04b04d9242e30a8db681bb03cc06e458b8a92162c95f9152921300f4483c7ff1203360c045850891ff019cb3248cd807600e472f488d83be0ccc982888c918f1c24334840f0b41230e06c8015003a501c49148a19c1e501c147489f818207723b0c9a90e211cc69ae825f03bd1c7e7368c4e8dd700fc0b746e5a45a3e2234cc2eb0329190eb7d86b10d5e3f8226fcefd1e623cbc36793de85b30b64223873085b33e5c2188ed682bf45bc9d29358827b05f491240e19e4a0a3c011847281672ce40258a73016603841ff8b3e8167012c53981e7027a1214246848716822cec34896c102ae470c1988b3701aa02cc5a180652b5e177cb278b3e81671a44059890b0dca077a09ec04b14e6079c09e8b43201a212c3b7815f167e099c58b8b2d01a603f403780070926125c59d8b3916821a043258065210a085c4fe413d82be2cfc0258a7303ce02cc4858b1705b20be41778267165a034c09e8b412a72212c3b780fd00de59148b988c9041657b209ec65d0e1604f216cc2f902be2cfc58b8b31165e0b14059826705de2cb44028f631665057e16c86f902be2d040258a7303ce545c425887d121a242458b860d0b0e577cb2584df05f2176c2ee854f22b6190c59742d99686057c5a0804b14e62c5c2c3964b0c962ce20afc04b14e6079ca8b88450fb620e4425876f02be2cc442487cd01660b6417c82ef165e2ccc9a78b3d1b2a1a4459d9595058a2c5a16cc04b14e6079ca8b88450fb620e4425876f02be2cc44238877109220ac5a186eb0d222cec31184030d322ccc36c82d88d33012c4618b35101a29cc1758b2f0d321b5c59e92af06d20de46ee8b368dd72d0c0258a7303ce545c42287db1072212c3b7815f1662211c43b8849105602cc0ef86d105b20bac59786998d862ce216ccb4311862cd418188390e762ccc17f887b16761a249558859066217842ef8b2d166e44c41b48379167a4e34b9a415f809629cc0f380b302aa48dc137815f0cba1b4450d8b3305fe0b6415081cd2665057e91b80b30cba1bac3748b3916662cf431c84cd244e5bcc59d40e184d602cc485889f02be390c59a832b01c24c0451780b50e3d04f632e813d10d5101e511867281671ca434c8b3f016624945a040b3880e012c7218b37016629ca34cc5ff0ec2101c59b804b14e60fdc059c0d503ce1a6405980fa8ec32cfc4508761167122865a08729092e1b323b0c04b14e615f42ec872903ce0ffca3495df090e10fc59d958d06963e521f9c73b07e649d46e944078bde17ec8b088a08167231c0f38699235e035439c85d92a724d54422880d07b60cc40299539109220ac04380310e522434484958d16762ce434084df0166101c3b048c7891a2ce234cc0d50bb21ca43b4876f101a212c1ed95390662122cac68b3a81c3038434c815f167e0ffc450c04b14e51a6644f8b35077a1a641a483552d4e29cc1ff91c9167d1a6659c804b14e60ffc59f9659168212347e840e181c20f8c53983ff167e057c1a5861682bf09ac721815f0bde185c9808595069e0d6c450820b0091057e2f7889f166a231c34c800706a651ec1f1836906f20dec0af8b3c8d334c041ae833d1e05057e2f7826b14e6079c485859f0b2a166c5a08545000e01fc1a98db702be0fa44508b3b2a92122c143963516661a6442248c78bde09ac48584cb0e3e5a2c9929361252e351c1b391072d52166c9c6837b0a8a1b9c4c3471f899617bc485871f078f0de41e3932f0bee0ca447a471f967a133459c44df8096137c4638b4289bf1c7c26f8b388e3f2c5c17c8b2f05961ce444f804b14e6079c28b88cd167e) (q (ReplayFast.packedGroup 6 0x4740b740798c5e0a8c25188e500f24bec1b3465d939e3efa03cc2a30096385433384a30e1618bc0fa865d00f23e9a472c04b11c9128e02588e50e1e328444e83cf05f63884151862f05de52841478e51002a008c2008121046229b424988d3094631f4b1588e9030a50f465a4e218546385617793c69b4b18bc151867491cb3284151870f0c5e07d42ac82ef051e0a2c7288015004619d488e88e5079533662ac96590ce92cb6596903699430bbc31782a305f602d41474c8b8642082a472c70b0cba2394727423184a208c2644c2b70aee083400e872e990f4444b2448ab84d603644554c858022006c00e837480130024b8248c1848a02b44604c8384a6560263dc59f1b2530ee0b18165000d2c1e38581de93f3010488e426184c208ba4afc06704191ebe1ff860c8f5305544c84671a06e412430490468b07053c1818849108a20ac3a7954b0c45154e2aa86e70a89148e2a6832484e7040c13941e18376244a078c553293e47e43f6852310c1039601c8551282d017602580d901e20d6c63f802306a60394136859f0c2a0bec63d82ed05ee1ebc3958671243a0dac0f0805d03821ea44af815713ca22e44fc8a671362327c2b6858302290786078804b04da167c1ad962b2c3a078402c47af8b3e08ca1dcc2dd243903c663d80f11a7a29041dc83b503821b92078c2ed05ee03c48aa8231030a30ac16282cb18765b5c62b40f1921a0bb48e480f1092e059c1198dc30e4e06141f640f1921a012c8e4808318f60bdc520971305da065c75887af046603c45ca87a902aa055c65082c505963362119c2331a5a1cf4299853b02aa2c1a3d7c7af121903c604f818501e131fe03f807d118a260a63dc35706b23ac46e1804b069a03944e7943d124a47849a3805905960b2417b8ca107f62af2072c0e5243609b22e6cda5186a32942e68cca9887155436285a0849b09346cc4c21ac721c42461c04b027e230a5ddc6b11cb527b672c890c926b004400d89348e9b285c500952314ce400a082c9ed0e99039602580d903b6016c072810487730ee45204ab98b3e18f4a1f46eb82ae26443759186936324344d889b78b3e1eba4d8c04b157226dc1fd83f5190632144d8890d169347244ddc34f06aa35fc1ad80489363243464480ad1886321c24589b11f0d26de7c189b1984224342ff8c89136e26ec0258ab9015a0fec1fa8c83190a310c5dd8c870596122c63d82f905ee0bac6458b4918fe17cc4d880a50bcd26c64868c211912012c55c80ad07f60fd46418c8518862eec64382cb091631ec17c82eb191626c463f4c219912012c55c8bbb18420b2c63d82f905ee0bac6458b4918fe02946db4e0f92f61fa220ec02d083a2602703c5c724d938161c686151b3126a6ac68c6c885726a421584431dbd37be6f7863f2c263ba26fdce5d04763b426fcce17034238ea6f7c63f1bde3ba421a8f229bc7370c7c14dd9972a399a520ca411f39370e77b8f429b7b4554459c08b011a265a1dcc8b3172a0ee469ecfdf04263d325cace7704263982459cf8d0772399a36fcee500763e722fcca7916de0fdc5bb45b184ae588a178ca7916f237ec5b742a5854a202211bc8b309a6138c2748d3c83e736f46e181f3281e0bac70941f3811e07cc2d8881705da0514178816f1c0e08da2d8c04b011e48049b081730d8217e42d88b948bf3023c0f982350bc61b7c2fc4dc38096023c33992c91c260bb4900936102e61b043a64dbd8096032c6de92c905da384a6dec04b05ee032a6dbc4e903ca4b3c8c59282947328e43644db38026449a51cc6cd1413392402580d90cce1984460890c905300fc404440190525b5c504865d0642100412b92932c8a45ccafc4a0982aa48dc3928a09092e4c1a200d6d70cba0c8412b9293080208ba504ca39127d19b63918a088ccb199433685449b6308946024daf8662571a6d5c1550031361e0838d869b3f2c0c1ff8d3e9b2f11142238ee89b0f065c13e4a57a6ea5b9c52b4d7f8bde4dd48174d7d877e5a5a6bdc06f000d35e62ab87f69ae7093c5198341045d1c7e0238043079d0b5616a871f0165254e321895292df0ef44b74d698d0634da6b3c54d262d359620786cc88df11bc9f74d61852e4ee2591cb1d164a44845914d4b923e0f9259bc48b2c69085610a96fc8c7f2cdc31f844f086e43826a3cca30a2d34ee025913488230c2c2084d359dba00cc71a47cba31e1f2c74c4d2dab02299268cd3190b8e1ccc92144ed8e6e13b214fd321053d339629a955f041928361e194d292df37643fb8013002a25ba1f6ca0d04d60fb266ec8e70ec532f6151947c9963056c4ad45438a860e647e045438a8642a251bc04b0195276602594d28a870e647da4025804a150a20fc53b083d136601289d88683075c51b413d89b204f200fc01f068131f6031943284b7018c12d4a318096530a501c5f51ddd256613580d91b550c6e2a4831a84f7155413d48c9a42e39fa25cc4b914611aa62a886a881df03bc50145438036256220fc543083d0d0600883408a7314e44644c4d8aaa32c2252c6d709a21292621d6b726460dec535859b287930fe0258a8897f315141bf8a6097cf073485d4bd79886122c61f4571a3c615c2091c12307992f360239114978738bc0598e6315112d0eb048b431dd210dc7e74b43886a113c76f417180de05c20e8c73303a1) (ReplayFast.packedGroup 6 0x3b9a53ccedf006e39c2525cee5006e39da508ce6b006e3b624d5ce69006e3b5a4d3d6270ec625340c289938ac2359a4c6c5f10bda17bc6df959c92ef463c3ed82b2924312e4a32491580963872483c3c328e60124449d2871b1902669d5809903b9223e0ef91cf189a1b2a42ccaf11b7521562f885ef2a6d1ff636296ba8ff7171c703871b13ed10be5e08be30caa2f62058c0b1299d105621784148f7f3a9c464449f86f63a6a05ec7bf0f220ab4109849f001602f23f4c2c9299519de151862f00f219da3e7c0310e95013e35680f0809b013402792e48f97215498a85228f6f0554a5f40c780fa01fc06347b3814e02a4059479f814a4b923cdc21d17c202ca3ccc6732a8a3ba23b9d529055204523a7c34d26ea24323a6c04b0d750376018854901b90c4e77f83131ec91b86a098f848c6b00eca6b45319f323e5c7c88f690ffa3cfa1e8d43702d50e5e6fd8ee685c32adc55a40df898251943704089946e01141ab911d05ee022205bc1df05c21caa044ca37037628dc05b93c90a5645f429685470a620d540228349036a1d340ed889f1e2a18d43a780df1fb628c404440df836a1d340ed889f22fa037c5a183af0e9a076c8be8d0519f20e5c24d83d11f490e5e74482ed1e49037e06f8fcd1f6e126c1cb8d048e9f4f242958b4322fa327c65b8cab176e429a31acdc5176e3efa298c0b72919040602589ce819b0ffc68b40b793b203340c4804506924f242968531016e1aec06487491ad6022c44f40b78312040405b889f28ca37c480040cd808a574406580cd2b12529c080808d13a235ac31a889e811338ec77180331f923f747ec8fb31ec23d647d4830f021e187c2b0808903da1eca3a6c98d13251b46651851881730adc05c46bb808a35f231fc0b5226a23b2310c1e70ee50cd67b78f951f8a0cd476e45f987923aa410e458186b22cca10fc34d043d15e624989a68aeb0b74709808f0a7608c47924567a7e60f442c087fa8413082451091b71ae9145601c80351c2d128631082992b6d0d1e716943b1c3d01ae2bc806b13550af68a483470aea0af223ad0c521a210f478e4467800e0bc61aa8048856705ec111846684571c6c124421f8692001a10ec47504d6128411586a1043a15f410f91c905e10a060fc82b30f9e1e6c10c421f963e08742be847504d6032c53c828100de399c0798d8a843b11d41338b4704d6032c53c81e704561ce42508b1f050208745b994cb111e0fd45ae8b6f043e01bc079910113763a3a10fc22b0e722c7c10e8b7309420a0434086bb11321e7c10f44a1843a159c5b94475843a2dcc115847504561a8458f8ded16ee0a0410e8b730d02296444b884d0096145453c447589122dc2140c4750456012c53c8b1f05962d3c17c8b7b050202ca23ac26b14f208ac58f82cb169e0be41758b7b16d21b6448d8b70843b0874aee422b88ea2ddc0258a7907fe079c39d8b791242125424b8b7304562dbc06a85df0802001c5ae806f00fe01f4181814f0d1246bc48a8769099620343a788591bba1b44250836913a22dd2115cb7908ea012c490826d092e03ac2fd8401000e01fc03e8c050bf21c8c508822b017d17e624b86cd0d9615541a986e71be511d65bc84750f0a2dba23acb790bf201bc23a45f984d629e41fa81e716f246bc3b4918f163e17e42008b5c8bf309ac53c965704ce2d1a2b3c48716e11456245964885032ddc9a28b70843b2c7c03e8493246a12545bc821d04ce2d1c105950d16ba0b240fc95d91fd9087624a8b7900fa01fc2499235009603640ab821d041622d41728f37260e292c77683530fd2452407385f915fa528414087b6843b2ddc24a8b79163e01bca868b5d0a2a0b245a387cb03f21e6410e45158ace2ddc24a8b79163e012c53c806f0592145448a4495892a1dd22b3c04b14f201f403f80d901a203548918b6f11e20cf4811451596f22c7c0258a7900fa01fc037849301b2079c28a8b771bda25dc5b7833d1dda0b945ae912d168e03ac8988e81224623c4a18451589262c7c91a826725262d1cb6d8b5d03f23fb42868fea89bf349c24684871a1d109e01f8103120d07de1098f4e831f063c02f930702de49948f981510a6a07dc17c952512ce344a0fbc18f02de076c983913323e614d44f185730aee4994133806f03ee02e436688d3084e15b42b38c810e99109e36688d31402045426f8c8f084e18fc6468cb917920b2478944278e1a1454280418f80be063c0df88931c31063e02f816902c6012c06c818f028a00641768f2c831f058c02f8e2f031e0aec103418f80be00fc0b4804b01b2063c12a8c04831f00fc011814902c605a4717805f19ca012c06c80e30a1223c42138f3705f208dc393822504ae063c3918e111fa22524636418f81c646440ef8f09031d38be01f849c9127017c01f8c7d04aa14a41038893093a38ae0a282ed0a71386601f804b01b2142c28482f911e214022b3c485260e4ed48f9853504aa499489989e3090a4c1c0b781512a4a15b405c8e190e9908062b382009c4330645f182c717a53856771829b1fb9140e2819538945f3b844e0c4511fad240e13580d9145d23961da83ab1f7d19b613580d90cda27022e8c9030ba10ae615c81dc8673059439380d912260ce403188c48947320c39580230462048208ec08f26c101e6251862f05460bec03c88292a42)))) (q (q (ReplayFast.packedGroup 6 0x774073873d0376016c72d869714de002433981ad085e14fc01082c514ce551467341ad8e521c8c0df8c3b027e050c0d881dd01ce1cf402d81450376252417d8bbf06ea24840d6442f858e0b2c217853e80131ca439181bf187604fc0a181b103ba039c39e805b028a06ec4a482fb009609b472d869714de4d3406c891f0d4212543468009184e51945df822d086a1b041268cd9090606148fa97270a6110d6174853f052e10d430f8f510b0a3de2241c68d0d421ca4391824d19b20614b9389a680b7051417d81bf00b6166424187230e521a446139465114a3e222ccc67301623e3a241c13f1876050c0d881dd01ce012c492826c80b7051409f8c3b028606c40ee80e70d2e29bc025826d06d62494025813f028630ec0d881dd01ce09b40a282fb0d2e29bc1b58495037e03643918729184e5194452805b118a5c5c2cc86e51992120a02dc05b190a175c3f98485090529be9a891e08d2f06c40a28ce11c56368a160c69705810dd609f8143028a132c5df89b903124cec1ba4a5f86fa0f2206ecff11c9a414482780dd2079289e4cb91232829253e64c85250b551bce3568fc48c6714b437940bd852e02f205cc6330171240e2f789028673012c19c46bd828a054a347c3ff129d085601a82148b671a3c6b2441183d6104220fc24f1ff5071e2d981c6804b004c01242318d2a107a049c093046103062ac86bc803f076c060401d803a007a42ac26b10a9286e72b854493e3012c06c49db9bb62fe20e4c39303910cfe27b833e8e8f15343a3498d87f63c024bbd6bd1e0d25d669e8f8c8577055415d43b7876e27924b9c1db162d12a62548ec683ef07dc4838451148102de4ba82b7016d259614b829b1da51b863708f66924f08dc37241f79f1e07dc7f049079daa3b941098ece90270aa45e3954f0ff73ba47bd8295142d1ece0f885350de60832219c7b31e663c3c2198f268f67590c22690e28de714ec3178a6e8ddf19cc672866e88c3289c7c642e99cce286c73d4209900a0822063c04b01b2031c03f901105d10dbe0528aeb0b8e2bba1afce4b158108f611e879a85671ecc55780ab150908f63d980ab153d036e06d8c5680432ecc11e82b313b6306459487fb182a09ac54c802102570dbc96781cd0256211a010c2b3047a2ca43fd8c1504d62a645d980a513b6099c5de80d300422fb4a8d89770ef900861af87fb182a0acc60c823d165209ac54c8bb3014a4d945ff802114ae47241a78353000d00863fd8c150566306411e8b2904d62a645d980a526ca2ffc1fd8bf704ce2ef42f7873513b6259451f8c1302fa37f49c780210efa20e437995c10dde204c2308c0e86bf1fec60a82b3183208f4594826b15322ecc052936517fe0fec5fb82670bde2594205835f120e1bce2f791c914f21bcc52f4907adce295c63191c886bf08f43fd8c1504d60acc60c8b2915322ecc052936517fe17bcb45936106be0fec5fb8267177a1cd44ed8907182605f49c78021090a052c0b6490784d617bcb45936106f2241c65347fb8566306411e8b29176622840258b9685672ecc11e8b2913e20aca3ddc0a51bba1d6693492f285670acc60a823d1652012c65d8a98878f1d648c58928856709ac54c83c717ee0fec5d9823d1652139c49387bb0fc6099c5de80d305661fea1e3c26b153208f45948bb3014a0f1c5ff92f30ed203541778bed12ee2cca1e3cbb312ca404cadd83c718251fee1778bec878f099c5de826b153208f459480a505de4da45f6423d847a2fdc5d982ed05f62fb460c86d9131a09960f383fb251908f65d9896504ca012c54c8b9707ea30545ff85ef05f6099c17682f718322ef45f681150db2088c4b9823d078e1fea11ec22304ce08f2132c265182a0bec1768bed05ee04541338bbd1766088c4b98c19181219ccaa784e11fb925ce60c84f70ff7304caa7897284cb099417d8c1884cb2ecc5b78bbd04ca2a640f38c0909c21fea5b7cbb3115e0bb45f64b698e6a56fa599c267177927c62718c08931b012c54c48a183ca13a42e38e070e365ca2363c63d0e6615f44f8867b0d8d2056a4588a0843f087c30b8359043e2ccc30b47f786aa362a10fc8150fee087c4e686152d42156457e8bf71bc635246c548158be217bc3fb826b139a1214044835506ae362c5fb8a9117722fbca9c8845231e4b5c110962b174d1fde10f826b16d20d541ab943d2c722dbc2f685ef0be22a4caff8c8b1b522634008801d2ae21fdc296958d084a5484a1384c1102a1fca5b7cb6906aa185a5b4c21f04d616044e7c365139e32d48e48a92939f0d344e689cf287a563426f852f16bb16c430b49cf939e0d348054b4fa016273a4e6c581169e0d5c02089cc969f125c367925b02e52d1e0b983590d9d2d0e1a6800695cf2b9c5764b1f811e567a57ac35b08cd2bc67c384471da92ade14d8ee6835f02ec4c181af12320dd23e5c54d0f951a5e90e86972915286e14b8e64857f1c8c50d82bf054224fa55ac32906b929e62ca8da094971cbc1544a118c2a154a298c531007239dc6e48e6093ff25ec6c849ab8d1e1b32000d0f713fe26ac00083571bcd00de3168a1c800327fc4d5848521ee0d643678a4b069a28442b08e0b00021a8401b8a790a921824316858910be1cfc19d845d090a047a53cc001149629e401b8a1108be1524304856115ea0cea01bce79006e) (q (ReplayFast.packedGroup 6 0x1a3617c8c16853f012c54b829f0d1a25740f189610be6211c8c4837517d61a5e1758bce8d1b301c246849500410a7e39a8c0709c6055c0258a9703c60a7c01096c10662470c5fe8df501aa4d4c967871b108e21dc36144d78be6208426b429f980e195409984e300962a5c0f189fd11620b1c4248bdf0f921a7414f40578012015a095c4e9025518ee346863a8ca705ecb9741a7834e227227ed42912ee13f2324c55500e2231c20c45f58512215471145e7a9d235fa2e8c04b01df03bc52d427b891a121c5c941c5a7de071200cc497000e01fc2e88497000e01f403f840101b215f493285970b3a167c740827b149a4b14476826302a229b449980230032109c4c780c705fe03644c384cb050e396c0d68e1d2c550a1e09e952f0c462a7c7068c2c84f7165c24b80070802036413d89331e12178a13dc59f02a616742cb8497000e100493280d904f6008c50184d92b4e23ec31580c705fd09ee2cf81530b2e125c003807d00fe0364016827b125a23ec14382fe84f717d413d45d1892e001c200807d0a7a0364b8a86cf11da008c63f826708b514f6932896688b701fc06c878f092e5c5431f91cf0b661dd403e8401180a05bcb638c271012075c0758251232a031c17f870f226e14f409e80b32a5e378c22d453d830a2544b15445b97462e945d78ba11756079499541538012054a056c245015a36c4131445785764ed2118c32b0462482220cc6c51a26310a115c493084906c608c8009029104f6632804b155a06c463581e7090e08ac63a951f108e21dc09e8c4b0db21b0c20c413d827a0bb405943f989ee330209ecc6500962ab40f381b118d6121c1158c752a3e2124411845717060c1c4cc8995027a31bc1bc845b18964abc1fc869688b71cd40f3853d0bcd08ae025845717060c1c0d8845b016604f463784f506f221a4a1c862d0b7d04f663284e30096115c5c18aad07ea0fec0d88c6b090e079c0be813d18e61004620814f01461c544138845242904f60be81b118d6101427184870cd61a04890898b10922114198882b231e20e49ba8469094e04f461181cf111608aa22dc04b08ae2e0c18381b118d631942438aad03ce1d14961890d09f631bc9ba80eb080a0cc4396898b21be125c6394457836231ac63284570166121c17b82ed05f630d4625934118e9115e0258aad08ae315422d853118e9115e22b8c7508b7012c55681e318ca06c463584e3090e144c423918905f230d4ab782ef1895115e1c992cf108e21dc42488230e6a06c46358c65090e13bc0258aad0d2e04cc32a86530c92540c22d86d501421aa220ccc3505ee1a5c059435f917a2e020d8cc6506be02cc0d8849518e506c60d882f9186a04cc20c84e30cd6123432888491046115c20196c4883306c433d869d0d223104639866b091a212444882f9186a0b1c3288d3686bf0bec0d8cc750362138463241b198ca31d40d8877f01661cd40258aad03ce117424a8c730cd612343258849108a211c1af8891231221dc32985310266106438381ab0e321c6c38e86d52cce3b34050874686bf30d40258aad1332265481d8c4b2a6a310424a835f18e5106639a81e70a32211c43b91891092208c32985310266195426b92ad213e250436986d52cce10642a885d08eff319424a849318e612347c3474589c2133463a92c318dd1a5e4cc8995186a40ec1758c4a86bf0b245d8423d8f3608f41af4623a9b63e0a30fca1712ca1fea2e2c3e7121916667dc96a91ac516160a6858481b74e0406d458598ca053463485c5189d120e47586cc886b241464540fb81f60becb9341798c9a1fea07dc3931aa9009e265843501f605e45d384f5187e009c04f8179174e0ffc7048bb106f25ce48e4834b13d5009e5da8bab02f22e9c05981e500962a241ff8e0917620de4b9c833d175a121c0138849108e208c8c49283174a0bac9578ba107f3100c26b417987f60fe450a8a8881f710d405981e50996012c544817909ea2e9c5e18bab085e120c07d81cd01a655ec5cf873b04ce2ec2241c76b231206aa0bcc04b151210d424c80b303ca24dc49d84cb176a1cd49678845108e212c8c7880d231221dc3b7848317421dfc9568531174e2eac3298655026646d438d86d50c92540c0e68179014203f42a08b9f0b0a33145d4458587b24d4cb4180530e89150643f87a7049114c639a8be726cd120e5d5829301662ed49678847231221143ed88491056012c54481e5126e24ec241812905d62e9436c85e727423abc9a4826f0042112421e92372e662e8c3118bac89070794265923305d62e9221acc3f099602cc5d7817d0a022eac21a8bb107fe1cec21786da886b14045d580b3175e05f421784351c121e149158020886b02cc2808bab175e132c21a80b3175610bc0be81e505f22e849b5922b0efa008441c8495027a2eb221ac42f02fa1c4c36d442f82660be45d0437589d240ec05292828377012c06c878f00fa11cc4c841b18012055c249816e828b14cc6a8414381120d8209fc04b01b224d202dcafd0041002617682fb1876051409f8143009606c40ee80e704da002402d89250ce5016e00481bf187604fc0a181b103ba039c39e805b028a06ec4a482fb009609b472d869714de4d340d68925022a0dd41648c9309c232321bacfe517a506b6174853f052e1502004c14505f630ec09f81430362) (ReplayFast.packedGroup 6 0x3e21b1c04b1602029c2738e748487090c632423180964c444f440f780962c041fd80af13d234fc040931106f24c744158d332b9650e2040cd3f0e722124408804b1602294c37484f5267603dc1b4837906fe347c4f480d52aea0f5c1ec848509160cc42ec8d3302ae48d411880810aa60d8c03e83db80fe107207bc4f528721ba469f87391092012c58080f72aea347c98880370b7d03de27a94391a7e20443b6804b1602079c242848b1a664c4468f89e901aa03dc198847707b617646ca40f789ea50e420d870103aa1ba424087290e225b1c12692e3079a0d8c04f806f01ed090e17d804b160202bc0548d41029a090c3d8884d03ce0fec5b44441814a31921fbc00902d50e7e389871b0c210c5e004849c850300245e641ef83de3dba130cd9720dd07d637c8798836f46b4425876f03ce06dc10b8e0c8287050c1b241b787ee46ba057c04b15ca079c0db8d09092e07d46858735189e098464f82f705d6087416a87a119d204ac0578ab91bed09860db8d090802334c5f882c503ea342c0db8d09092a340c24b8bf1189e10040038cd300de0a044d882672cf6341a0fac1b71a12012c5f88a2d05f20bec64f866301960b54b298cd2836f2fc40db81f50926340c34084850d42012c5728bf11a16098462783171692216218bc1e70256087417b8c9f0596538a130cd0b00962b940f38d071bee37ac368884b1e6a313a0fac1f50d42012c5f8826105ee327c86e8673159909866278d0b0d422b9410e80cb05aa14143d0812b1d1a3b0c42c82c909be3bb466941f597e206de17c8c9f0596012c17d80cb05aa399a039cfad0c2d007e47c957c801b35ccb0e40058ef6001401d87c5001a111c7b980730ef60014228803b0f8a00347bd8135020e10ec220801f1ee20d6c9f7846f08ba06dcb68803b06325c4c79d8f6d1ed63de41cf831722d506de01d901d1fce40548b5873f0fd646ac80c401f820e3dc431693ef2e32007c2388f75095e12c413040738ef6001401d87c5001a10ec7b8875f00761dec3e28441000a111c21d81350016041c00684511ef63dd431693ef1ee611c403981b7179612ea039c77b000a00ec09a810708a21f140068f7b088e11047ba862d2e3212bc7b9846f27de11c4039831906c101ce362855512b2484a006c77b001a04a40028073045647aa039c00d04560034039851300761dec09a81070016001421d84410ebe1d440fa85371d7238dc7c28fa511ba3f2c324826723bd14de18c85372bfe12ea0fac319055607d429b8e371e8a507c7e54537809219220fac62f056e38dc7c28075042e3f2c0dbc6490ffa1c24206400d8ef6001421d84471f8e01cc289803b0ef604d4083800d000a5c6424c84470252270cb688fb11c723f542a8839f2d0644ac3f5884e80e7144c01d877b026a041c0068005088e1d9c09483190b6a18cc4e296d1036e01cc18c8e731d3a4b4a039c0732c3906deb6893ef03ea00f4081853700be00b40ab808b036e3ef415185988a6f4fbca8685368c6708ac2dac51300761dec09a8107000a10ec2208fc90546569c20091ba8a271dec0028513087611441158fce8a27111c4e044d78206047225dc03b00ea38f471d8e370a9a5b449f7846f08ba38c42b0833b0e7e1fac719970088831134002438d948e3a9c57f407b871a144c03d835900962cc4146438d86b239f403dc04b09ae11041a9804b00f60e3431985b526ea12ea319d0070ad6155490991e08b6b11042aa804b01b20d6c1a9838d212e23cc31e806f0afa16d43198fbd29da2b9c33482c90e6e1a0c35a889510fa374c0f386548cd31884680465599f61fa4680463397ea2a443108bee8b6b1aa4568438d80f60d4c025806f0afa2fc46838ae50c4233e49ba929513625b5c8968cd280f711042aa835b06a6012c06c85f500f6425c47984de80f701ec22086690d7a14143d08fbe80f717d4220835b06a6012c06c83590afa0e34b608bf30d1a24c4319862d02a6087428287a10caa01ec2da82c519a91a3617d8661043a19540998f951dba10b48f68fba8beb0d6c7de444186b617d434e868d00fe0d4c025857d0d8601f434e8009043a1a340a0807f06a6012c06c857d13fe352c2208ae32d022baa220c69d00960364346807f06a605044ff8d4b06b211042be8487091a1b4c7068d0d2d823452369ccfb2d823402361c14101b201bc6838ae50c4201f467c89ff1a951aa666b862119a11a761ad92910d1a0aa4090930705d60aa4a92872f0a5a1bc2310c0d50bbe1882346c07f06b60d4c1ac804b0afa01f434680230d2e371464f86552c0241bc10e8591091a054c3b94697801223da346c0d918fe087432a8623131e371232acbc5194a2b0464f968125c232749ba8c788beb3ef4289c04b09af0d4c5a743758bea202a14fc29f164e0dd417d8c1686eb301c14f8b2700962a5c1768beb0db2246c0a98020853f0dd434b8375180e0a7c6068487032e012c54b8513182e1cd4407865509ae3044b64840303261bd426292af0e3614141b4837926aa2ff2289c2ef06eb301c14f8c0d090e138c0258a9703c62fac1ba8bcf2ade20ec8c48c11108e144c65a8c371be90dd65f58c07053e3034243804b152e25844ae82930d1a078c2f9918b06e90a7e0258a9703c6301c271829f182e1a745e78495004222c442391892ade0bbc5f5469d853e))) (q (ReplayFast.packedGroup 6 0x3dbc7c185811f820a5c356811526c63d0c14b96d4817b3e540eb858105263e0c7e08f431ede1ab405e82ad059d075e7ca81d706750f5e004806883af16046c58de3001205a41eb81d718fa0954510857707b24dfc41443d78b02362c0238de300be00241a684dd0a12045c47888f71b16378c0b4805f05ca0a9c1508afd0e5a3ef47dd8fa31ede10547e2433b87ae3e541ed841908363b741a68fa306b23f042b0805f06ae3ef47c186b106763eec17284410d9e10943b9444180be0d341ab82e504aa191220ed4b51cdd0cee22f843123a620bc41b873f0ef6244419d441b9f2a0f6c1ac8de2883337142ac86770a41103e1a48fbc87af3e541eb83da87f735cc6f143d786b20f5c6f143db87b63e521f5cd8b04863f121edc7f702e50f6622b8de287af4ed41ab930687ab027cb1580f300550e9e4599360874b365c76b84491f410e867d98fdb074e39d21cfc3d51f190e564b48e6687230aa417593ca86c759cc6cb8a008627477c5394303ac1a3e3a158c5b707410a7633a93050c5a11ea14cd3cd0cde18a423f42878dd25b0a129c39501223a42121c25304860be4702424380960364121425380e2165c2cf86bf009609b400c8253111d09ee00c890c84ef09ec416424d8a760dec80442438aaa344ca078a110b4108c621d822c83970c4c76a41758c6a3b5a038c355069e012c03886c50aaa072c3248c43083215ac1e283cf012205d20e5c6c50c2a366417c8a62835326cc0a0819482eb03640ba8593081905d6ab4909704da4dd46ca839080e30d3c02580d902ea06a40e582310a0a13fc38484ad07d6103c2a986650bde01c2118c17505f61b14a078d13009603645088648835306a40e5c1750aaa1b1427e81cb00960d54754822785f6032a0d4c2270352012c0e58355019639f20d4c1750c92165402580d90d8a13e40d4422783960d548c98e7c83e73fe403a417582ea10642ca81750096036436281a882eb012c0f980d906aa072c44e859501960bf40ba8a108397072c362835b06aa15540f9804904ce369417c91df1c8a355a0f9c6c50aaa310cab4856b160d072e36284190bfe165451a81a9a81e28420d1ce351f46362476e41758d8a4c120b6c0492dde0fda0afc369074903de0a9808101ee100453e8e5516c21cec0f3826d164205b417c82ef16a62dac162827102ea1f7c42491770a2e2e2c265815f201d05d613887c90f9a0a74aca863d117e2e220b6c73b08022d8418180b31722171c99384cb0f4208dc0b682ff16d621ec36c8b890d1221e42ec85df16fa03ac1bc89e5147a25549ae84c082db329c6608369074a2df207bc26d01ee065c040816d18d22c1465d80a509961e8411b8cc51a461eec20483690afa125c00c83cb03e61b3a0b6c49708020bbc0ba82f9032e001c0c780bf02da0bbc17c84010102132c3878a4d0d9e202c2be8623050e32ec562416d82da05e690686ca82db001c38586610cce16cc26c88c1049a116a07bc401010209b4122816d01ee0b4c0ba86d902f64b3c45097291b6e46344228847130a262461e85bb0b82089c3ed918910ee1a143d2939f0bba09dc42b4175817e27a20b6c0811756394c45040f784da020407b83d713d103de27484010e661be496788a11092211c4258985131230f45548c490f9a21dc43e82eb185e0b1407b946f24d638341cf85d90bb617742e08b3f239a03ac31e8647117e1e3463089e5103e4cf4137829912821b8207bc57d092e006400391cf05ba031a040c08102da2e340258b011a8203dc0958c64810305b45c6804b01ee02040d480af01960d8a0b6c16d05f635020b6c04b1602079c0b684cb01ee1cd428b8845108e212c3ed883910ee1dbc121813d09ee34e417686d719de060494d8705253e4b1c1b4823b13624bcc1f38d1e82db05b417d8d4100120bb4677813d01ee012c58081e72ab634e49ce84d1108a1f6c48e929e82db090c17d8d410e6a002407b804b1602079c529809f036a205c0ee80d1127a1dbc4258519090a05ba0a7c1572385020607b81a900962c0422080f705de33bc0258b010102347c06a814f1a7e05ec18081e314a64b94765893d0296134c3b5876f1a72462442586e9034654e499d8129090a122c0b6813f07b634ca0a7c17b0602012c58081e314a6198c24a8cdf1a6604f40a7879e8103012c04083d71a7d020607b86a10e7205d469c86e926220de404084c11a664c744158403091636ba0bac04b16025bc442391891e56319207bc0f7171a0bec0ba80f7171a002402589e907ae34fc1768cef02f20bdc65c41799a821b640258b0103ce1d6c158934319be1214983417581ee2e34004804b160227a41eb8d3f07f602bc26582fb1a82134469c818904620de417b84c312b632e4339817881ef012c4f483d702ea132c28684e909a6350407b8d3882eb04f402589e907ae34fc1ec804b16020294a8d8cef07f602bc4f481e31aba3cac0e581751a721bd411883791a6613243408b37091648f21ecd189108e1df441c804b1602078c1fd89e9015e0f5c69f9635166e1214699833d2d6608c4b5b84031d8234e21ebc497080209b40038a4301d602fc03f89d4835304f40d480af00962c0405284f51a7237f43c0876f02fa132ca9380f9090a35ea0d4c4cb035205ec1778cee8353012c58083fb027a02940f181a92a4e1e04242876f1af6) (q (ReplayFast.packedGroup 6 0x75c18c85ff03ce4b34425876f06720fee73780e507d601247e18d7308f50ce61338313099609ac04f84db11a2307c06896a886270c4c19c83eb81ca38d219cc3390776075c18c8215048609ac1f58dc507f6032c17d82f718710fee10a83bb03ae0c6413580d9078a024471a803d06b606bc9b043eb84d6360c32c8ea0867308541218fbf1f861bf47e2431380de0eec0eb8319042a09ac2ff8267000e0c4c0248fc32c8a35cc19c847b1cdd0eee10a83bb0b023e521ddc21504860eec0138f8305ee00244d28ba087770eec010873904d62a241338b9f01a60c641f58ba701f6227404f88d087d7085413582670632090c1e783c50122360c52a8dc500922e8417b94b48777167c10a431b9376001a10ac0871f8106f6043821521a60bec0de8026842b1be413580d90486185413382ef0b3e16542cd85810b26261c7ca82f91f060dac1198bdd0b72168c26d80e51cfa3f0c13a8e34837b362c30b85b11bc5068e06c89d124fe51ca043c08700b63b740eb8f95034639bc0728e350062099c05e85ff042a0eec786831b12de217c7dd830f021e5b9c7ad96cd00a601440de4215810e075c0d18e6f01ca38d401882671f8602f42ff831b10c6451c8a98f5b1ae60faa043c1a301ca38d47378fc30bfe3b1410a8dd5010e3d0a1f5c89b1e850c6e9f896d3037b3e8ca748f42834706f40d18edd04d624220dec57d03463b741358d8300b63a840488319078a06f41b341a3834609ac18d8a0d1f290c6e18d857d1f06068c05e85ff07d60e4cb8087ed0e8612721f5c26b29a50c6e2be8f831b160fac7ca831b072621cc14643eb83460f0c1fd431b863215f471a85ff025234d405e8fc304d65c044d1831b2d0e1fd43f68fa30df2002c3a189430a360d9c7e286a10ce60a4cb02800508de3eea0d1c129017a17fc7df840f0c7a120c7ca803b089a0c943fa87ed0ebe1d0c7c18491095e0fac7f481a2895f17fc2be80bd1f7e120c7ca844d00760c943f687431f0612765ae84918afa3d0c6e196d2890715f47df840f0ab2120c31688ab0c2d120e2be8fbf1f8609ac35d8faf0746169418c81d7017a17fc7dd848310be4fc4b698fa31e860d243fc4483893644ac9e983771eb6020c039440f9f8602f413585ff1f8a120c7ca86bb081e3eba241cfc5025200ec64c894f0b4e0a4ca9485751eb5103e37e85a5074632642e78f9503ae21b43a193f10a363e8c355840e88ff15f435886cd004111be237819701690fee2be943d01121b3401086b11f7907ae6b9962a81cb07ac1ac8f95048641cc13385ff1cde3f0c7e28e7d01ca1fc43f78887228e454c7ad85f51f060d647ca86af088a35847b7861505ba0d040498945180507ae73781eb1d8a07ac0eb8f95072650f41ab86cd004227e457e41eb84ce17fc737847f1f825b9c1fd8d731e8607ac2b189b51f2a087c7e18faf0a920c342d296d310be214c30c943d14ca0ca4455447f84ce17fc737847f0072120a23fc47f0907075c7ad8fc11f86162c2ae856325263d0a23fd5fd06461fbc8a38f5b22a63f0a23dcdd51eb511de14980b088e300fc152445b84860d72056c03f0042012cb8a896702c6006412880ac88830c640eb442b82aa099c85b81de81af1b6406b441fa60e54921e8c00907a1106e004955a8833075c0104415852637143118119016d0ea694886ea87072fec1fa8a9484db2b2c514813c827f0eacafd83a91cfa3f6c18e8ee680d3105491b804b01b2125c034813f02e64a440208359180a1b3c2ac826c84f704cc2158ee084db0364241826d0a7a280a034c4970096106403486cf0ab209ec06c85b7090501a602581530832011c24b80d90aae165c1ac921911c201a46bc838311d6178c36544198b0210640238153092e1b3c153850a8833125c90c81db02a6012c34f849706b21b3c92d832f0795105620a804700120a9424b85810d9d105624b8b470c5e4c1c0b792910f6e0bac7fb40f7809603da197c581092e1b3c2ac832f0d9e012c06c8483054e1c3c964432f892e1b3c2ac91cf133605cc1a680412d820cbc20a84c90c5a047a20ac4972e2a1b3c30b815328ed0f6e70d8f1086c75804149859106c50e961d28a2f1f310eee7378fc307763efa1eccfc51f823e0c7d186ad13250e3618c90730aa2153412190d8868735c4418433b8d5a0082185c5c91d290ab635780208503046c1a191e883e30a4ca52411182060442043cd731eb5016e04380091226075c7ca805b010e07c400482f905d6107cb158065004e3efa0f8c047036200240a48753004607c46e082078aee31f20f8c009008e1d4c8b98255040d021e7ca81d700b63ef404386a1090a0ab40f882a725c60a046e741f18d4212140f8804715fa155c1a58d792e9223cc9a3853b23f60dfc6b9838c855b0c54043c0870042121402382ad054e002490c850a855b12143678a4d258a175a089c8f51301021e02f848506b2259c010405b83ae3e540438113090a1604367805a84ff012c5064113854e15642e582811f0612147a18f6f1f760ab42c78b431f4502f62a48fc2810f3e540eb80bd1e863ef42c0835706923e0c7e28fc11c6a156415384910b96158c7dd8f6f0c4e044c156935f0f261f0413f82d31f460c2c02881eb059e39bc3e78085010e3d6c8ed8fae859f24648b44297808e06c205ecf95008e0c5c7ca81d7017a) (ReplayFast.packedGroup 6 0xee60258aec8753012c56143a780962b2a1d0c04b15550e3e0258ac086eb012c53a433980962a6a19bc04b15ad0cd60258b148667012c541431d809629da189c04b15090c0e0258ad485e3012c58842db80962c4a166c04b15d50aee0258a7e855b012c56c42ab80962c2a140c04b15dd09ae0258ac884a7012c574422f846e14044a442119c3e084476742278d96089612186cc8413172405741bdabfe090c1818e40802f005c282849705ee19ca00bd11d002e004c2ac83570692496c0de89cd279a503c6898209043e012c95c91ff0f423af41c783e50cb9082692d8089286e0d5cada8672837b06f424b87a1223a005c00980890ab20d5c92d93cd281e344c1d0838f23fe3af20dec08906ae0f420aec11b0d2d0476025831c81b3099c06f807901b20aec13380df00f2036472282f905de1c2c0ae82fb25c6012421a822f19160644008867522e6543a06cc0df048650f417d8267100a037c38582ef05f21c3c12180cb04d6036419b81df1a5a17bc2f689f5010e0474059836b07da37841e780c106565b145128c6d1daa06f47c3842f02ce57fa0dec16f06ae05aa08ec26b1cb606144a4888900420e0c5e383f509c60b1c5af40df81be185413382ef01960be417d811d046608240de8e5b0a7e08941cb829b022a1abc57a961c844b032c29f893f035a0454357961d02d20bc2104c209044e29520dec0df15ea047417c80df010e185417780cb0df217fc0038359019e06f449f921d06d63e1c748822505d23df4b8187ef228e14747c64225822a123461741bda60e05bc1ba836b02ae187c16d8f86823b167c06fc0df04ce0bbc0658233023a396c3b181bd030a0084356853e837b0be413382ef0466032c08e87631cb60bec1048227072e409429f411d823a0bec11282fb05f2099c104811d05de06f4b228227a2e614e41054225837a57fc0138c20837b4724065816706ae021c61083ed09ea0f2404c8d6e823b0bec17c8267023a001c01f826b2392289208ec6cf05de0be498383750c3e254c08a40dfa87a1b22065c2fb04d6037c06583c328e6089408e8267250e012208ec2250b36165417d826b01be036480980cb09ea0f0c1e080b528e600f408e936106b60d4c48189ad14c2022c284853b11e6108c0de85f1141e23b20dec26b01b2021c94384210486185417796010e5e0be40de422585f609ac06f80d92026032c1e1947323924a2430b8d531f3617b401e89ad144d037e06f826b044d037e13580d920261c4406f82432511037e13580d920261c44121826b01b2404c17d87111942021c8e48225287a185c2ec85ed11ae0b3ca3980b505de55c47cd8c8b01be007c01e88f91336448c4e8803704a60454690827b1b01094e1408bc70706094c59142818dca143429740df84d60124aff80c101be00845e3838304a62c6c58e8b250e724e52129c02102662fa491542259b26308210ac1551ae60ee439e41bb82aa01741fb40dd81ba3a4a0c5cd6d0665040e08183a68273182437b40fd8c123472077c62d050103860258a8680bb0bb402e8057072609ac133807d136e08cc043889302720d648e48a9307da25d472d83af29a61b9202ec9b705da0bdc135805d04ce115c94992950a6a4724070405d84ce0bec02b839300120bdc135806f00ba03bc0aa921d02de29bc090953706b64722077d727004209ac444873919220daa02bc2f704d6036402b807d00fe062c0c180ef01fa26dc13382fb05da0dac22b8233042a08941ab835b132e47249d581ba844b00240d7961d0ce6187c2b6421580ba2f520f5d3b1108903f6176837481df01fc03e800904d603643d48a6d2c7250f4215405780ae09ac06c807d00fe062c04380fd18fe3e1c3c48023120603ba07ec05700fa09ac06c807f03060d5c1ad8997275600b442a861680af087c0048ed504d6036402b803d0e9203240458183132e3e1c7be8447015d015e133821f001217fc02b8f7d1cb601f46b982ed046634b4350859f0f0a125cb828f8b15e207aa02bc00905ee09ac06c806f183a2a9461580d303ce015c1f693010f0a01fc0c5892318ae314426582fb0916553462c405784d62a940f380fd0ede212c17d8c59201a4b3424284cb00ad07ae51d850e837b187c7ff418b8926062a09cc3930271062e004807d075104e61358253297a3a42088c22508e626fa085c2dd094503960c580ae811f00fc6d84087810e3f04072808f1f06119c1218fc506b63ef42cf82ac81cb04e413581eb042a15bc63e93bf1d5651cc1339286811f04e410a82430c2a039420a856f18fa023cb15809f1f8a3e0c0eb826b277e3aaca3980cb041a0e4c1558af32c323b748a189430fea042c3ec80050222001c7e184850bfe253ca93411184863f141ad8fbd0d5e0b32072c139011e58ac0eb831904d6012401e87ff12023e0c10a82431f8a075c18c804906b63ef4357859f0c2a0e346e28edd066a3b2408a840b020e107a047c21503ae0c6413580d91ae60124072803d06b6044404789828273085418984cb037a0eec0eb831904d617fc13381391562309406983fb0996027c468859f107d04e610a83131f06090c13583390272027c0e080b32a0636dc4be8aa305d62a7a09cc21504ce09ac54e83bb03ae3e0c1c683190bfe39bc072851507d601247e182110bce21d409c8aa686730c4c26587350776))))) (q (q (q (ReplayFast.packedGroup 6 0x198438786cd239e36b44d583850aa61a4c8f983870bd201f4348811313d91a460a8816e870b154c50e93ef2c7e00543488385223a5052378c6670aa60bec36ac03d296a34ec52844c584865c52089c4c5022600fc8e046918d22585c2a946b782aa29ba344c3591a5119d606181ae819b19d406645978012165a318c0871219127e295849e8c571ca464445ef9446187a2f3c56b13b50dbe29687b2815702ac1b742bf8e4a0afa29cce09187d03360668280893f14ec24f44bd80121c1a258c0090de1112e1cb84510a7d10d61f3809b0b91098e131890c885f0ffc643893c88570ffc09e442389a632ea206c257016d0ec651b83b087c347cc8e0895e87a725fc77043b987fe3bccb2443b1847a39ba159c2b3043a315c05283b8875f13449934337839a234218dcfa105363b5a0a9c9b702a50bce1a89374832b18ac7424123832a12c40914261a6ea1662105c24306b60d647ca82611f0658646e2808700f60e4c7e28edd1f7a250c3578107021e47e438b8fbb0c324fa20e4c1970dd506a67e086f31f05069e18280d30f0d044624981570b3600a4133918702de044403e83532e92563439f85e68053472418d802923920d4c536921a828f5a2ca5a40298bde185c0a0802901bf00fc00340298bde185c12181410b36165400e8009000e0d4c18b973914ae1b543a8802901be0bfa0a0c141028d02661e480991a21051e0b48355009215bc004917304ce082a0a0c9bb092607840b48355009215bc00480710282051c45b89b3039206a40d380af05e6112c39689e3097a18c420642f385f23dda0d4c9b302ca00241e483cf013212d40d441c983260bcca2d850103920f3c22580ae859b0f84ace42718e1e1412129c2fb00ba054c33942479ea2088e11d8e648343088c44c8851066e068419a82470e721a0c35b84150a7219ac27c82f701c1088e3e9833703420cd411184f904e2124c15584150a724cf46ad8253112e0384426866a84470cdc0d08335044609c67c38247891a1052111c48505ee0384175847b02f60cd40f2847b09861f943de8337067209c421a81f9258e088c38d824684e30ce413382db07e602fc217425385ee0bb427c827108f5068619a82c9067103f618086d92a3e3abc424884d084610ac181882b0d124aac42e85df07a6021c1784017a512224a009c0170e1e447400a808924b6004c73a8e5d1cf20ebc05784371ce2124c9f740138762005c38783570112496c1d989cd015e004c0798e3b1c3e37e421b821d0f0a38da009c3b3002e1c3c88e801306920d5407e8fd91f52182468e82cd1e323eca07ec3b3015e273400b870b0e1e4474009834906aa022492d80fd1e320b343048ee5165e10dc10e87851f9503f61d98253043a06845978edb01fa3b62129d27f099a094a1d8c0170e1e1e347ed83b1015d1e3692d8ee7002e1c3c7ed83b1034210dc4e6821d1f9a1e1617e80c0851b5c8c14641759a5605d23c0c619108517a64f888ca81df27c4077404b809617a2088c04b022104fe025813e84db012c136477f809636020d1c04b03451df60258eb28707012c1c1408f93e2023a089c9f102250a764f8829c8eeb012ca79424d93e20932007c9f1001d007e4f8801e8ee727c4713476d93e2286a3b3c04b1025006602580188eb727c43df41af93e206ba3a8c9f113fd0ace02582b286df012c1b7474980962b9a3a3c04b139d127e4f8849e8e8b012c58f423d809608f231fc04b0c7d1cfe4f88e0e8e7b012c69042d580960b52399c04b1b3d1c760258bc28e3327c44e5471593e236c2389c9f113211c264f88daa8e0f27c446c470593e2223237bc04b16711bd60258b3a8de327c449146eb8096567a19fc9f1067d1b864f8894a8dab27c448546d3809620522bdc9f10af51b2e0258f568d8b012c42c406d93e201b2361c04b178d1afe4f88f388d7b27c44e846bb93e23afa35ac9f113ad1aa64f887dc860f012c183469f8096380212dc04b04b51a760258d628d2f012c50f468d80961ee2342c9f11b6919d60258dc68cdf012c5094669809626ba332c04b1449198e4f88a6a89ab27c426a40b5809602d232ec04b11111966025869e8cab012c579464993e2205a322c04b14b918d64f88ccc85c3012c170405980960162319c04b152518a602594728bff012c62e45f5809639522f8c04b14f5179e4f88a468bc7012c4f445cf93e237a22e5c04b196917264f88c048b6b27c44b545a393e2274a2ccc04b1be9165e4f889828b27012c4d6459193e2198a2c7c9f11259162e0258b828aef27c447c457593e248222b5c9f111e915764f888f0830727c40c145578096501a2aac9f111dd154e4f888ea8a8b27c446a4539809656b229bc04b0ffd147602594f48a37012c9b8451580964dda289c9f11005032602580c8818b012c06240ed809603b2287c04b11bd143602588da89ff012c56244fd80962afa27cc04b159d13a60258abc89bf012c563402d93e200b226ec04b1515136e0258a8c89b3012c53844c980962aa2261c04b156112ee0258a9e895f012c557449d80962a82248c04b15b9120e0258ade88f7012c570447380962a3a237c9f10a89119e0258ab2886b012c55d442f80962bea215c04b15f1108e0258b088843012c53e441f80962a5220ac04b1609103e0258b0287f7012c56d43eb8096296a1ddc04b15c5) (ReplayFast.packedGroup 6 0xa40118d49012a0ca43448357069a037404c807304be5b9cac0809707964d1c284850105ba0bac4bb861f0ece15b429740dd809250f404380290a7226a42974099809250f4011961d030a11fc3b140958026012430b85eb0052008c04a81d50131025600980230792012430b85ed04ce00a403e8095144d01b602c80130092185c2f585ed04ce00a40118e2d002e0c641e4807f00fa025431a8a2680b30124014808700de099c01180f3072a14e45f2838300ae357c0038349136e03740108ff50c9601b402c94a50d8617bc29f406d8026012430b85ed0bd60ca4237832b04ce58e402b80232abe0bac6ba8c83129214fc1de8501279a151403640f3810e03cc06ec0dd0026012430b85ed0bd6099c0378be5065211bc00384852c72015c0438029136e57740a0955f05d635d40d095ff0e6a0e0c26c847303ca03f20a0c9b70092099c5f286170bda015c01480592c8a1a8caff865c81bb0124133806f17ca185c2f680570052008c4db81410ce6016435195ff03d203720a0c0130092185c2f685eb04ce2f94194846f2c72021c01480232abe0bac6ba8c832bfe396c29c40498b02004c01183cf079216542cd805701b2099cb7385010c2a0e042f384b5081629147af82ff15ea01241c585e880af004c1c9805702820cac01183f7136e0f441de854504ce0bb4119414180260e4c02b800702820d840dd82988283004c1c9805702d9044627b841a80bb2adc7f14059808e1992025c4f906ea463427e401b8a02249a009c2790046021c014804b1d2e2d6400980590b02006c1ab81a50d623ad200dc023010e09e40258e970b0200a4319801b2bfd012e01480870c66099c13c821f00ba26dc02c82c9009608541f6811104ee2f92088c155004601fc03e90b71126185c2cd86e080bb26dc02e8141000d0176014808700b2044402e835b1f0e26343a4405d804609e410f805d0bf20444043802904ce0b8431980d90c2e17b41f6941504e6121405283bb050209a4ab682ad05d60e3a088c21f010e00a413382e10c661e0c088805917ca185c6a4950d00960b240fc8f3c828305dc10f8029010e09e4249923b0d8a0d842cd859500e2050471289dd0c2a1d043818d7314c1004e043859f0f1250f400986c884f300a413c83ed010d09e614e8029054a09e40438023161e18ca152c27904ee0a7601485d284ef00a40038023028201c4043858104ed09e604380230052174c13c859f06b6090cb0e853f1cb61abc02c42798052174c0148087004618cc5ae81848287139c1af40ff95e2005a065c48d015d008e4db80ff0196050c08885950b360d6c02e803d0c2a090ca5a8d3b0046023421393070cda292c17f40ff8286017403e8029007a032ca5a8d3b146e023404580910726265c13386171126448c2f696f5282a2ad413f85a3046e372c37280fe828709e40dd8279000e00241fb91ff0c9202240248eb911fe050a14cc3491d72012213cca37072618a400380cb04ce021c44980490e8a1d3413c8581069257fc6af8fd91c763ea47b085671f6503b625e80c4812b0254076425b8dce5afa0bcc11302f1083e12d80670572083a13cc3c3146d09de21586c4844b407c72d853f0056253435691e6834b150c1cd8e7682370af475c40ef8486002408d81a50ab24db4112835701de1664297818f08ad08961218225034a03bc5868598844b046c0d28559008e0024121877d054e4db428588d30e0a2bda0d2c243034a0d9c1b0877d092648ea0d2c2430bc6046c004807d02d211c42cc835d057a3ae42978a41087e22ec372411b80d2090c24b8367034a01f4b82822481df090c02385590202121403485d102ae0a6413b862d276e046c2ba84f5050e0dfc07785e906c909de91a804700120a948a49419068a0d34106877c84e737646b98e5a84c724345a0858a802f005c7be408f84a2023a00bce2d1f1a0d5c7c182791f0e005c13183c304e63e241e183bf069a09dc2cb8675069a0d649a593470e461ca417a823706521b5426a42778d42010498e83290ba2055cb3a807d0b4509ce00b826307860d64b1c805d01963e2411b933b2969098e1ac801704c60d343a383991f01098e0208272802f0d34350835904c650f49a38f8700fa0c5400b805d04ee0fac1ac854084c70a741a68f8706b20cdc0ab934b116a0b940ab834d08fa120434a8729269622d403e85750e7e16dc9488262866f1a843a785d085cb172c3a383b31bb10a767c3833705ca15542ac834d0d42165c14e82f91b71165e35085c50ba115561a686a106b250f402e9347062a0fac13b85419bb2029463642e599fe017c1a682e50d42174219bcf8706b2190a13cce2d04f200a41ac943d0d9a0d347c3873d268e191213cc74f00d21452139c2730122165a08fc05f06de0d34172811e846b0a4c17f401b84ce021c30b91c929d2224c2d885eb07da050c00d8235161d08a608986ce82ef087c02440d381a605ec0bb85408063169c042803100ea1d2c3ab912910a609e411440a789ce029c19b90ba8aa71d648ac424b8bb2092a262c1130ec1112e08985bf015d10ae2259626870f10ac25d438582261c442aa87608227090c63d81131c8e28e2089c11300e20e1c30b8384803f0f3c05a8629003d0e1e333866111560e165048113898a090c30b80690e1e1b348e786f1079e26ac6d694150cce)) (q (ReplayFast.packedGroup 6 0x1c9c15c85e9018a07dc083819705f619cc1498134804700dc1ad801f1bc60d5c055816906a201249ba83c9079e124c03f816700fa020c400802d054a061401185b7248e282c093401f82d2012412a8d730b62017c1a8937501560d5c249807f02ce265c389855d0b26007c280872d05f21c3c38680b91e2e187c15c962b185d00de072811d026e18c41ab80ab033e00dc1e4809b23b64d74a2080c6833f00dcb154137853e12140378ba9187e03541dc411d81ca0ab2086cefb1f3d02ae055810101cb0bcc02440ab9b7a39bc1ab80ab05f6039444e8385043a04340b48b2c821b0be438e82b3059608f2072ce6f02d20bec38782f91b8a08f2055c3571f2a36f4737803906a20d6c24b807f02ce01f402480ab0a0a06e417b8255294a378c1ec81e91d7502ae73784b1113a0acc3d0871d043a434c86a8587015604f2030c009038500de03080331f2a0d4407880e51dba027c037848500e23f0401b810d089a04747df410d9f8202042c38503083d01867de842704163f0476e80610d623e0a072c16908b502f618c810c806f3e8c2b080370afa01847de81291f2a586459e80f1007a027c7c180bd1bc6059c02f8493092e0dbc393802d01ca1fd43f6877b0e86162408e8fbf089a238c2078f6f085e0344090411d82ce1c9c3b240e59f8604a47ca96192e020c9414688e527c23a7a05ecfc31f46158401b81291f2a58646b3828d2d222392030c0370afa12141ae8061017a3efc09480371f2a586422385230fe220cc2be8b3d091e11740728dcd1e861f2c7c140e5a4fa361c2bb40bd825200dc7ca9619088e148c3fa877b017a02442bb8107125e04da05ec4cb025200dc7ca9619088e148c3f5912b01e200f47d7839d017a18b41e28a311eb64f4c38b849909a6117410e88c3085102f67ca8faf073a132c1e280e4806f03c401993cf1f8602f47de8fbf088604747df8faf1f7a0c640eb857d069a3e8ca0e885f10ce20d40cf8fbb0c5a123c22e963f006e21a48e7865e833f0e8c209411da1e603c60788f950e9a109c1058fc11f8a03c47ca819f1f7a1aac76e84491f86075c2a58faf069a3e8ca0e885f10ca2064443881d1ede09fc7df86fd12c6147c7dd8293196103c60788427041606a2078c4271dba3f1446787f1110e1144b0c831904163f042a584a11ede371432780f11f76378c1159307133d0436146811d11c90226044854d1dba114446787f1110e1fb43a18f8301db0a6c9fe86ad2d390226105808121b6114478f4083895a4f84714853b1b0900ce07683570066078469a40338392067c1a483570ab203b418c81d701120efc76e8faf1c6a3e8c18680530cee07bc7b7810d0a4200cc041874a839303b418c805a833f067c0768fc4833f0784076808907863efc0768edd089e03b404483bf07263f0c7d786fd0b4a067c7dd89630936206c403884106ee13cc041c0830391067e07683551f8202247e186fd089e0c640eb83bf008a14dc605844f01023ebc2d2830d0a9e1c0431c952903de2f4424b88a3110a214c2bf819f05fa0452076c34904120224194835506ae0f0c15c80ed05f20bec1f684c5059e0b7416d82830ca204cc24996451dd2101c12b836681db0d241ab80ec88af0be417b8457057103b6104835501120ae41e180ed0176115c3f982ac81db01140764209a6ea01220cdc19b01b900ce01981350eee45920cec0811a463ab420a419b89f23ab4659407584120202026c84f0fea1d7c0ce819b2332013403a446b8d26089a22bc2db09de0b9221fc00902dd10e621c8897109a14445039539083e138426c82fb067110e69c28d6917b50fde17d829300420a7c163865d17b22c6c2718cbb17450fbeb8983ef087238d21f7cf952bd25a1c71a40ef87ce0122009c01301dd098e0098262870f004c1c3426180260982034c01300d109b6009826c87db004c3be40f7802603da040c013010101ee009807a853f004c14f43eb8026161206dc01301b50f46009876c827b004c09e40ab802602aa1ddc01307dd0ece00986d0819b004c06643a7802617321cdc0130e650e660098d46872b004c37b438380261f0a1c0c01308d50536009814c86cf004c68d436580261b2a183c013060d0d7e009869e868b004c34e4337802633b2199c0130cdd0c56009866885e3004c65142e5802617fa170c0130be90406009810085bb004c48a42db802617c215ec01312710ae600985e2855b004c2cc42a58026162a12ec01304b90a7600994ec8533004c28d428380261452140c013242509e600985a084ef004c2fe427380262d5a134c0130921099e0098c9684bf004c5b64233802633d210fc013195d08560098cda83f3004c67941bb802634920d2c013074d05de009833282db004c65f414180260bc207ec01305b503ce0098cce81bb004c66540d98026351204cc01316c5025e0098ce2812b004c5cd408780262e62039c013194901b60098cea80b3004c67b40578026330a024c013121900a62b180510ae21632011ca5728fd004e06c80130092185c2f585ed04ce58e402b806d17ca0ca423780231aea3c8414191732c89008e00980490c2e17b42f5826700da2f94194846f000e0d2402c943d00ae021c01480232bfe14e4015825f2dce56041a082dd05d626cc1e586c30a025114316857a80db01b400980490c2e099ca1e8057010e) (q (ReplayFast.packedGroup 6 0x57c653411d822616fa088c273022a04441f98b18822304542468b52821b0bec086811119664d146554111821a1cec17682fb03ce0b742ef80d507fa047404f811119520e9c64a9319258237fc36c887d090a1c84065867b044d047608682fb03ce0b7497892f30812220c0cd957f0ed21dc42be8485101a22046ee83692a7a2f4c8e78dd3022904360c482ed05f6079c16e8267043e037436c928d00e613dc08684e10101043639a80d511a2027c03040ff83ce0b7407f810d05f60474133821f00ae037436c818101aa1cd49ce84d1270e2114468823b26dd047608e8cb3075e32b208ec2dd0bbe0494440811d2632331a092c73b03ce21345df8516823b03542ef873b03ce0b743f188812632594430889ef13e6326c2e185bd06020604371929f22ee217411d86250abe066c2a992e50a4e1a9423182af0d15043616e81e701fe0bfc1398b5116aa2d3439d85df03021b8c1808b19021a220442e86111ba619ec2be8115133a1312086c0d504e61cec0f3884d0ee2074c28c91af029612140b840ff85da0bbc1398b55149e2d6a065c0cb022903be13682731bfa015a074c017000d028e00b8e2c80070ffc27f8003022a03a427c8113092e05e419982dd0b7e13ec39d826b068a028c0a784de8147121c90a88491056028c2c884e881d303a41358003022a0ccc16e837901de470c0ed861281df0ccc074826b05ba0de426f848701de13f41fc92af068a10942f98a3f070e211c11085c70f5a08fa077c0e904d60ccc16e8cc509c2119c0e884ba81d3000c08a82dd029e137c40781530689000e1ff83330d4213fc24680e904d613340018319065203bc27c86d72a8a03fc26f8681080a08e422986ff104a182444b85ac81ff0b74199833d049a198cac640ef85f60b7427f83450cd6211441c80ff06d203ba001c3ff021a000c002c2fb09f1000e001810d07fe13fc350800903e9000e08e8369021a065c1ff80e904d613fc24683150666143c28687370d420494b6e867309f21b5caa281270c12180c2e385c10b7600146ef8ea310b619f40014005825223348d580050fe9049e36b84cd211a1bfc21d88a90fce1292092c11d021a0ffc27f80e904d6133419986a107820e1c17d867309f2171c4e3411d81de0b72086c3ff09fe03a413584cd091a0c5416e83450cd6079442488451056463c41c80ff06d20f9c23385e12d6e137c3408405131611a419881cf07c6092c2d4824881ff05f426682dd240a129c26f8403067a5d22074c3ff09fe0b7419987370d420de407483c509ee13d41a284f90cd62124423889110ee5adc07f84de81d30b74199837901d217dc24686a106320cac194855d067e16d43428701068a132c20184f90cd65514424882308a50426662804881ff1a0448795450912182435940ed89fa22bc25d40e584ae09da062ce81009102e60fe805113f502ae90e91e100f24832044c017003e020c1d2808901560174062808e8157020c00f808906ba0cc41d28953002e02ac0868080815702ac1d280b91dd23b9c09f86091c06375a05cc0ab074a408405c8fe3018b182404040b980760c943f687430fe220cc443864f0cb603b430d861d06e21824302860b1d92369c42e810908da123a055c3a520423f4c7ce8fdf1dca3f8436f83ab1d9256dcb028717020e18649f48fca81133f0400b89a5003e020c1d2895320423e5476e8fc31b363f14044924b2b6e180430386fd0df6186c41e86791251020e00f89530d9e0c6420c834d003e005c04182930c3e01740ad808f0c12020421283da811f3b9414d8fe08107020c00f89530d9e023c77280ab1fc1023e08a808f1dce3f8c055c4490735023e154834d003e1824040808f07b5020e00f89530d9e005c7ea8ee112fe3f4c7de81150c1202041a68041003e020c05584750506295cb0e829881570aa400f808f824a07149a5839081070aa43a6827f0a6e37bc09281c50c724d2c2b484c6802f3e0c05c806f002e02ac00f8f8d06320eac04186a104863e2c09c8f3d0802267a041c06f002e007c7c683ab0172023c948899b00fa01fc18c8f87048611841ae8049260e1724891814501060a7428e97068173023c05580b906a6082c05ec209057102e6055801f1f0e1b3c321839b1f05023e7c6801f015601f4047806f017a02e41218461010102f600b8319017a3a42047c1630caa01240478e5a817302e403780170aa202ac18f87ef228e1fc444387eb10323e3c03e803f003e3e1c43885d51f0214943a8873f0cae06c47c286431ece4ef422f83531efd02e603780170aa202ac18f87f1110e3e3c00f8f870df202e406286cf0c8604549dc82a11ecd03160b180ab00de005c18c807b1f06195400489eb057102e67c786fd1f121be403780170aa202ac18f87f11066002418c801f1f0e0a4c326864701720d4c7bf91d31f0a1b744f040b980de005c2a8831f0fde451c3f687430fd60c243678f8b00420c4479e8219084e35cc3ce8e671ea621344958465259d02ae0378017003e3e1c2228f8f00de007c07f82a700de007c07f80171f0e10b40ae8f8481370ffc39b86210d623742041c01f06ba267c77840378736103c5c7812b05f2350a011c01f0d9e29341a9820b07d20ae200fc037004600f40b380ab07260d5c1ad801f14825c4c0b489072e021fd43bd803b1bc60d440249375092e) (ReplayFast.packedGroup 6 0x14ec2968285116e173a039c08101ee0a2c3cb8e231fe6102c7a98f8d04b2171c67840558012244c21380068097012c0f0804b05da040c02a82eb05de529202ac04b00660bac001804905da0bbc2f780b50c3e10340678245146e0e4c1a3805500e6587c8d18f4b037a450c1a7829b1ea63cf43f58f7f0b4e1e442088781040101ce06780731efa3e3c8a187eb1e7a1e4459a81fd1efe0d3c7c5407386360a6c1d68f4e80ab0d1c76a831b04223b3c4378b35011e0d3c76c404b8096061c0ea8659011a52d48e3404b800e012c17782eb0eea022c0ee85090ce6000c30f8089057a1eda028c2510091012e176800709ae00c600c804880532d2c83e8094803b1a042449566800b473c12192c48007000c0028c2e8007001425d800301660bec1768c3918521b6448d810c80070074001800503ca138c10d8845231e029c08a8073048a178401484970226406c25d878b10fd00a62718073003a0794001821b0e76012c9658bd300e6138c00e804b02fe029c0f2873b0006086c96585e1109621f488b812f108a463c43f856315024ecc3b7868f2362045418288491046001402a85631502152402881ed0fb6121401486c700620c3c22c405589c605fc03781e50436212c3b7868f014221f439d93b3108a463c8d885a7010a07b42f088491046214405481290332069c0a5816a809702fc27180a7022a01cc0f2801d0006086c4238877231221143ed918f109220ac0cb80050a1e13e402584fd02f61b649cf8db724661eac8e6826f025a04c42249237092a25e427486f509ba01548bf40bf800a12ec16984e3014e01cc00e85e103ca000c10d884b10fa1dbc422918f0e7646c4347887f25964ecc88b91d10ac6152443087a28153138c36d8455061e034a039c073014e045400284951862121c24b8f8680e7007439d8003000a01cc05480bf014e04540f2801d0006138c10d88451072001425d8c39092a30c45d09271036e30cc6628c2c817f029c08a81e5003a000c271821b108a20e40028497022604742b282ef186630c49138c288153001460d40a7814e0e4c24681e5003a000c271821b109621f400284bb12e225b45d085870f5e13b4b2585dd0bb6192c32040a7803a1cec001800500e712ec0538c2a80d71a0c164858714b1015e424882b25560cc41f283e301a21c942c1401d827a00160028197003a000c450805709f20bfc65d84cb140a134c6638cc1194e32cc1b487ba80af007439d8005032e0bbc02b806b00e613f40bd80bf071e0de408e911b050e16fc27a80a9287206340608123013e5cbc27f40bf85de01cc27e801d000600140cb8697078d02a608e8115091a13fa039c04900d6001400e8cbb09ce138c22581150dd2132c388863d00ae01cc242964b0b0e33145e2407380d6001400e8cbb09ce138c2258115014a015c0018197000e01bc281807303221072039d11b019501ae02b82ef003a1cec001800500e613f4135817b0dc65bc448b884506d21f6c96383e708cd015e00e8003000a015c03585df00e609ac26e84d328de15f42c38115092e08a2039ccbb09c607fa035c3a9084632b202bc00500ae0294035405780ae01ae1d48005003a177c47e838f023a045426e85872d0213fa02bc01d000a32ec271805710961dbc9798caa80af001400e8cbb09ce138c2259649090a001c655806f022a026c00b401d800a07940cb81a504da007416e821f025601cc979401d800a065c13681a503ca0124035800700de007402b812b01f201ce06e876b05de4624133928309c6020202bccc5066500760358007009217ec14f8005032e09b40f2805701de134c8c4884726ea460400e8147002e0d4c0b68b9512ce2cdc08a406b800a065c136848500e6042402b91a700d501ce002819704da06941998073025657c406e817b05de099a035c4970229001606a8005034a09cc17d82ed01ba099c36c826500e601246628049000a069413982fb01ba0bb413380d500ae13440c0806b090a277c422883925de49ca035c00504e6012417680d500124c1c05f400581fe01ac002837480d703fc09282fb17a6049403582fb01fe03540248cc51952000c0768153022204542c3830a80d703b407f812505f60bb464d80490e76000c06a8cc703021b8c0358ca9074e133c0548241192212ac110806f06d228f4004964480d703ac2fd81350176030c1f481af00d60d3c6f1412581fe000c06a8b5b05de2d340928b550bca2d142fd80eb1632049c1f485fb028e001c1a78d8a824f03b409280ff16b60bbc5a68b550bca2d1458c81270dc6060439d800301aa04d61f381d706d20df41bd83190956132c930412780060ec2092c0ff16b6000c1d886e901aa0de42df84f5023a130406083c481ff000c07680d50df2171c9c380ff264e132c0928b5505fe3304502412581fe4c9c37c80d500922efc088c0eb0996062420d81dd0c9226e207fc00301da171c1ba82ed09fa1b644fb84fe81db03540f381a506ea000c17d82ed09f203b427e85c708ce03ac26e80ff07e2229c43e860d021b054c08a40ff89f2132c34684e508360e3c3248eaa81ab0b7406a81a507520dd42ef82fb05da13e427e86d91a32138427f40d585ba079c07f810d04e62d4439d85df01aa0ff410e8111099613d47038b5a822309cc2ef81e70e7603541fe821d022204745ad82ff0b8e)))) (q (q (ReplayFast.packedGroup 6 0x10c6b98011072e00341189626801b010c6b9804f0a7e003400883971cb6009417b82f9052601141c9800b05a21f543eb912b0eba08b421b8431129258742808357093200ac56983d500ed00366b98043048600441cb8b0f045a10c421d800d06ae589a027c0431ae600441cb843d045901367a882231ef1009600180111ae6010c0268e5b072e0a5414d80250a7e18dc12a8e82809b000c0088d730086396c1cb82950536009429f862f056a537404281dc804b091c1cf40118022037c00880251ae60114021800b009e019c46980630099019e0218d73004a396c00183170359018e98288bb062e542c35a404f800a0c84235804da3e61dca008c0251ae6010c0058011009a013c18b86a9041a14a419081952481013e02280430016013a026c025008a010c0058d73009a013c18b88c9040e1d4a008c01100c61d4a026c025009a286410680110ea501360128d730ae6234c03a4025854235cc022804300160be417b804d2292012412b82550406309c012822e80c308dc4a44025804a1afc027c0470791013617b82f9008635cc153853f1cb60a84022800b0092095c12a83cb00ce0edc0b48501009a1bb4296863b00c1013617b82f90016010c02283cb054e0124033850102d2095c6b9804f2482257c25b832f0bae0132033c18f000d013e0218d73054e14fc72d8169009e01861408b0f06761d8a027c2f705f2140402482570a52257c25b857903bd011602296a30016013a022c00b008a013e0278cff0201013e021962a808b093c52b8a33068209741078a648087010c022804f03c2012c0308557146e276465e82fb05ee01740018ed51efa3e241cf844d07d50186021804b009e0114121800b149202d43148103197a01241f3811b06c1013e0228043048648fc02a8049000e259c12b803d0dce14dc98383e10a0e14a46384045808635640248033008a001c0d7818e809b16e42ad846e8087002c0248d7300aa012c12b8255005e18ac0ef81210e5e0ad41b981b50e4e010c51b86eb0789010e1738536805f0aa430f80028017010c02780910016017ca5a803d009219240c1825503b9002e005804904aa095c021804f012200bc4738071016a18a402682432cca0d1c00182a906e60adc34c84bf03bd01360278043077e00bcb2289a08017002c473804f00863e0c02483c1077e00bc76a8f7d1f121134033400b805e010c02783bf02ea0f0404f839300c25c4c039821701163b747df8f95089a5a1c0058d9b009a09f2045c073042e012401782612c8a3ae2039c061000e012412b8043009e0f041df8091005e239c7e08071016a019c25c843280e3030c25e4067857259145214061800e013c017805d0c525914b32405d85ee0172027c8e7005e013c8ff962b0092591447f8eb9161e0982027c8e7005e0124b15801f2c3a017c0b7930702ae14f452185d0805f010c473804f00aa00bc121856f009231f412b9375022e01cc1a5800905f227aa017c0090086013c1be8055010a045c2f48379005e0bac17c8905005a011c4f5402f91ce013c0218055161e021408b876306f20524017871f28ee08941ef8074809f018402780710086239c02a83cf2c56019c03ac0551cb6000c0398119035901c62d7857301c9019e4738055037e14fc02182a105f25c942808365096a12cc1bf828300ce18ec2c787951c210186027804311ce0cac1de83bf1292396cb158317035a115c001404f91ce0154009c0132c55010e027804904aa010c0308a371d560bdc17d8d2f277d01860218061009e090c473801f161e01c445d894900123552038c04904ae59140b591ff277e141c294870b1a9d018602780430486239c003969b001a396c3b186b100c20234159870f1cf239d4903807480c30bdc129404f8086090c027800700be259a027c0430226012412a825711ce1b040c581c703ba25cc027894900c21e82027c1130aae28dc3a68055009632f417b800300ba0e7c0e5814c8087013c04880c9008628dcb4d82f7007605ca027c8e700e2013c29f8e5b0ec61ab4024825704aa045c03982f705f2023443592410115023615980db1cf1022e8f98b0f0e3a0e0473c40739cb6000c05b81ac80e3012412b88e70ade31f403d8007069e58ac1f48100809f239c72d853f072e0a6c00182a9009e15bc0248c7d05d6095c090872f0c56071c1b9404f8112239c3b1853f072e396c14d90f7161e013c6988224809f43dc4738cdd0a7e589c215804e80bb00ec0e082fb00060154025867301ee01742ab8cbd00e613840668f5c80bb19cc16b81c1036a000c02e917b0c5a25cc44f96d900e62864019808b072601c476b8ee51d9e21bc00f8e1e81170a542268f6880e73b8c14a8f7480bb07040199220807707040da82fb000600cc02a804b0c3e45ec45c803b00ba01cc94782b91b8901ce02a8003038200cc025861f22f622e401d8e1501020bec6e283ff0d1901761f5805c807700cc0e080550096000c30f917b117206d401d85570da602bc89f853b16fd00ee05d80c300960bec00180550c3e0704019917b117201cc2898eab0076021612a80488077000c02a861f00960bec0e0803322f622e476a8073018602ec2898eab010a0a3c08383931efa00ec04080f7032e022c2a39411064d022e05d80c311d21a6c001805505f6012413c80eb1b8a0e5433840858a6a) (q (ReplayFast.packedGroup 6 0x9600082430016001c00b806f014a00e46ec870b0e1e044c17780251906476c0498b070dce0f2c055807d00fe012438a8479053e00841c186bd2096026c4f381fb09a633f2012c2430016587401280208073002c00382f90006065c31480b50e161c3c089800b007a15dc2139307002e068cb8c83f704f6299a01bc48d090e0362019c2ab09160cd2014c003000248740aa86b7058201e405a8028805b0bdc00140279f0e003476a400f892e003a011c2090549003e00382430b3a16041a9807b003e009c00780030046082c1b182b88047000c00f807d0046109c1e44023807e25ec39f898f0c460a4415c400f8486007c526800500f616742c08023079219d401e8d3b0b72003a011c02300fa1d42013c49f001d008e121801f06a61604b608a6d0712008a00ac3d31f0d0036006800b060e00540048db303c2009c08c822b005a00cc44e80371d5206cc16689b2806f0bbc39540338012002c0598027045600b4273800d060e005424b81e1294a02c4282903f1ce900b6005800d060e00240598497025200b41dd85051bca25049d28c52804f003400581e1004d00b618380af05de0eec2718a69188d009e18380090166000c737862305aa09c42718fbe802b000c92d82970c45003624b800b009200cc0068047052e0f5c073825502b20daa006c033005a012400491731b66125c0f08003079e009c1c98f95071a39bc01c83230fea1d7c0b4800d002a0954af583ef069e07cc71a4015892e05a44d98d110a6614ac15882812b2100361e7800913d60de400680eb0e1e00544d982df0c45009e00582990596009a019c49700160784004800300660f3c7c182a506be0a644f586510e1e3e3a019c00b027a0d54230402d8092002c0f083c907ce0c64152805a80570a7c61f8bb51756192cb25401383ce050a006c0eb0bf6045c35d400b801a124c00982ef001614040c9802d02ca26cc0158a3f0cfe09446138956805700b4009800d05de002c282839305d652940258001003e042c14b87e100561f1cb1380cf075900b600682ef05d65294001804b0059002e00682ef05d65294001804b001600b630f8003021600a2005c00d05d60bbc02584930026002c0858d7700c1002e00682ef05d6529424b84930002487401689b300161cc44e4924680170bac0058002805b0bac00182e3001500a629f83970536396a006c02905f2125c0068003005a1cec2498001003e1c3c055863d0002121402481bd006e0ab401083f70871003601482f9092e124c00f80332c8a0032019c003002600046d9816505824d34082800a805b00a40168032801700bc02a800a8067020417c8003092e000400f829f037a194414195ec805b00dc02440298926004c00f8485092e0bc40168029012a03f40408059014a194a014c01f0926125c01682f1005200cc19a847b082a05ec91581292c8a0682019c48520fa029421781cd006600dcb9789b080675cbc0ce4029802612140708b9d0052079c01b8b2b07e62e1a016c013090a00b42e3803300760b845b58421115e079c4d891b3006e2df201dd34509c20c7418982bb06021b6432586810c1d00ce2e381e525621a1c6a683fb0c96120a016c08109c200b42f9884710ee00cc0a080d704d100ce2f9884723120794052812b0a623cac0d59283066e01b4119812903f20de4b22805701e500b612f808702ee1b6448d402980520382009c2ed05ee004c00484a300060beca52861e8027004c17b8003005a396c29f829b00120e5a009c049048618f4176802d0002091401b801f037a1d8c00980010f8e00ac87b80b8805b0bec2428001013e00cc02a804b009200dc00f817505ee01740e0803b1daa38b41218f4b053e3df47c4844d005a171c6008ead067100de000964c805b028c122800120563fbc826854d296e0c92012cbbb0ec500461758002801b00bc95c8e22801706b472d40019ae6010c72d80010016007cb0e86b10d5e0032005c0450086002c00384eb000e00043508d730086396c01282f90ec61ab429f8011006e095c12d4011808635cc72d80010ec61ab429f8007005a00441cb96270462013201bc5591a26503c1a4820907a100b600086a11ae6010c72d802505f200b432f853f06aa1ab43b140018002012412b8255006e0edc00340378092095412b800100220edc016811f06b2020a016c043008a002c1e4400d8a7e090c3b14001810a00340218d7300220e5c72d80250526002c000809d006e0b443eb91bf008200b487a40418276043c1164037808635cc0088397004a0a4c0228393045a043c0168007161e090c1aa853f03b2589a016c01f1335000600680431ae6004401282f7009e08b40168001006d00b60218d7300220e5c0128293021e50240248257008635cc0088397004a0bac022839300be080c1028041005e14fc090862b06e6450c01681df0d32589c196856a8083010c6b98011072e009402283930016090c1518763161e0b0cb13855900821d6a02fc04904ae010c6b98011072e009417582f9008a0e4c601802f04861d8c58782c300be0bd48f996270e4614a41ab86cd0ddd013e00680431ae600441cb8e5b004a0a4c02782d10fae1de4116404f8022010c0008020809b35cc02182430ec600941518011072e0bdc022839300160f34b1382c30fd6013411688190c4e105c24c9476801b) (ReplayFast.packedGroup 5 0x125c0a98005046a001c018806d00a2013a001c0030016001c02b807d00221604121802500f6004c983805a8027015403840118002002c02b80070bd201fc0268045002e01bc0158011003614bc4ba899b260e00b489180130b8e00dc0404013806600545b34011853e008400886b11fbe0e042e3804b06723004156862080230a7c0058038800700442c082430006001c03d826300ae17a410580f112f60f22001c011004a090c2c0801f069e124c10480030046278c8398f95027a3f147c18fc31f4638d4782803500a62eac81981b718b500460228011000e015c026802b005e17a400b801b13364c1c891803f002612ba01fc13d0b0e0b245eb8fd28037013400380090a12019c0c8801a802704f41ff80070882005c02b85e900de4c1c009802d0165004e09e83ff0e76367400987d1036e0db404f8a5f18bd00be003806f027a30fc5da802103ce0ffc00b807f12a6026c31e8ba900962e9c1c080fb068500aeb8a849500d2279407b803f07b900460228010803b01ac6224011827a125c0088c3f098612bc2c38493005a13241d080b300ca192c34081e52109004624b801f090a04f40f383ff2c9221244488d8b027a1cec2428bb50042124c5d5802b175a192c270801d0d4e0d0c300802f00222e9203ac6b11fbd01c603883c8807f00fc3674029852600a2006c2930019009e1498026809340440244003809226f4001407385260b02038c751000501b6063804880cf063c02440638526128a030c2931c41017e1498a2a80bb1c24024405baa4a000a02cc2931b1d015e1c58002809f0a4c0b0404d809224cc001404b89520122023c29306d5011617c80028087038c024404185260a2201fc2a7000500f604080b318ce31841af81e50f6900ee14f8021175602cc5d68c3f0ca207942784035806a0ed42d586fd0a4a09d201cc3711f7900be0f58518804b003c15e4019807e0c5a00ac00b000e029400c83ff002a003c0058001032e012414f97151bb200f431f401580320ffc00a80a50002065c024829f004a0b942fd9375028e0d4c6ec402580320ffc14f804907ea01bc00580a50002078c01285f30eaa212c0e680f4804b005c03e807f004a0a0c164848b042a54340dd402581d610d4740401980de005405281e301f204ac3b7884b00320ecc1cc84e30092065c03f8e6f016a164c07391231159006600a800b014a00040cb86a1001e550c024807d00fe006400297150b6634ec12890111bb2172460182ff015a280c38c4015804a02940cb803905de002c17c8003007600bc044801522f61604105835305b202f201dc2f900060154174810b00524d3201cc00b000d))) (q (ReplayFast.packedGroup 4 0x4001800f0d42001c00b82c7059601f400882fb05de2c6c983815500e50046030805d1655003e00280150012002c0008003000e005c03e800d00420b1400782fb05de2d9401480632439003e5ce805d19cd0036002800b000e01fc001800f02a600c4114804904690026002800b00060024006800700260a7a006c009000a00540058003000e0a7c00b807d058a00340a9805d012d0036043800f010e550c04c40098df2001400580010006171c003807d1faa3d3400480110c9a0032004c003001210fc176805d073e05440204011800a002c003807f002e01bc00a8001000608d40248031018a00843bf8b8504261882006cfe31f1a090c03a4005801a000c61f8005000e004425780138596005a008c007187e000c00780172a860b1424e4005801a30fc09e8003000a130c17d80b3092e12bc16585870d721322006c011000a000c0068007002e011c009801905de017c636401998ee0b2c5da4013928e04f2006c011000a04f40018485001a007c2499645008e009cb2488491122004c17d80b3007604cc01e4013827a31dc00e8bb480230014001800f092e001c1149543002e2ed41628c44800b001437c80030022001c00b804700fa4c1c0aa805d00320afc03682348023000c006801f03e2591423b80471f1d001637c80030802) (q (ReplayFast.packedGroup 1 0x487402c807f00fa003a006c005001603a4002800b00120004001800d000e008403f807d058a0c0c983921d00b2003e021898e8013001400a80090016) (ReplayFast.packedGroup 0 0x5001600340748005001600240008003058e0b2c26d8007260e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36267 : (runProg 6 (evenMask 217) (s36267,get4 s36267 0) p36267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h82 h84 h86 h88 h94 h96 h100 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7394,(R u1 Z3 1)⟩,⟨Z943,Z4448,Z943,Z943⟩,⟨(R Z2053 u36 36),(R Z5291 u84 84),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2860,(R (R Z6648 u104 104) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3831,Z7759,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1262,Z4763,Z1262,Z1262⟩,⟨Z2240,Z5473,Z2240,Z2240⟩,⟨(R u63 Z3024 63),Z6929,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4046,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4886 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5794,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3199 u30 30),(R Z7117 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4282 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1906,Z5167,Z1906,Z1906⟩,⟨Z2654,(R Z6144 u104 104),Z2654,Z2654⟩,⟨Z3455,(R (R (R Z7230 u18 18) u82 82) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7644 u92 92),(R u65 Z27 65)⟩,⟨Z1023,Z4504,Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R (R Z5320 u86 86) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),Z6738,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z3874,Z7793,Z258⟩,⟨(R u94 Z1320 94),(R Z4786 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2305,Z5553,Z2305,Z2305⟩,⟨Z3071,(R Z6999 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1734 u36 36),(R (R Z5066 u84 84) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2514 49),(R Z5821 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7157 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z689,(R Z4310 u86 86),Z689,Z689⟩,⟨Z1931,(R (R Z5194 u84 84) u86 86),Z1931,Z1931⟩,⟨(R Z2695 u84 84),(R (R Z6216 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3517,(R (R Z7256 u18 18) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R Z7674 u92 92),(R u65 Z65 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4628,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2148,(R Z5349 u86 86),Z2148,Z2148⟩,⟨Z2968,(R (R Z6763 u18 18) u82 82),Z2968,Z2968⟩⟩,⟨⟨Z288,Z3914,Z7816,Z288⟩,⟨(R (R Z1392 u92 92) u95 95),Z4817,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2342,Z5575,Z2342,Z2342⟩,⟨Z3100,Z7026,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z488 76),(R Z4196 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u100 Z1798 100),(R Z5086 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2537 113),(R Z5851 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R (R Z7179 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z717 94),Z4348,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1959,(R Z5222 u84 84),Z1959,Z1959⟩,⟨Z2764,Z6428,Z2764,Z2764⟩,⟨Z3559,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7741 u104 104),(R u65 Z118 65)⟩,⟨Z1174,Z4692,Z1174,Z1174⟩,⟨Z2193,(R (R Z5397 u86 86) u106 106),Z2193,Z2193⟩,⟨Z2992,(R (R Z6901 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),Z3996,Z7836,(R u79 Z335 79)⟩,⟨(R u94 Z1480 94),Z4848,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u48 Z2360 48),(R Z5636 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3139 63),(R (R Z7048 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4243 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5120 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2597 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R Z7198 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4396 u106 106),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2019,(R Z5245 u84 84),Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6568,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3594,(R (R Z7291 u18 18) u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7478,(R u1 Z8 1)⟩,⟨(R Z965 u84 84),Z4460,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2089,(R (R Z5296 u84 84) u106 106),Z2089,Z2089⟩,⟨Z2871,(R Z6668 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R Z7764 u118 118),(R u1 Z213 1)⟩,⟨Z1282,(R (R Z4768 u84 84) u86 86),Z1282,Z1282⟩,⟨Z2245,(R Z5492 u106 106),Z2245,Z2245⟩,⟨(R u63 Z3037 63),(R Z6974 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4125 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4892,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5800 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,Z7131,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4287 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1918,(R Z5172 u106 106),Z1918,Z1918⟩,⟨(R Z2668 u36 36),(R Z6164 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,(R (R (R Z7234 u18 18) u82 82) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7648 u92 92),(R u65 Z31 65)⟩,⟨Z1048,Z4590,Z1048,Z1048⟩,⟨Z2135,(R Z5328 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z263,Z3878,(R Z7800 u104 104),Z263⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4792 u86 86) u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2318 u47 47),Z5558,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3082,(R Z7009 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨(R u100 Z1750 100),(R Z5071 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2525 113),Z5829,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7161 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4318,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1935,(R (R Z5200 u84 84) u86 86),Z1935,Z1935⟩,⟨(R u49 Z2712 49),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,(R (R Z7261 u18 18) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3760,(R (R Z7683 u92 92) u118 118),(R Z87 u82 82)⟩,⟨(R Z1153 u24 24),Z4640,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2152,(R (R Z5356 u86 86) u106 106),Z2152,Z2152⟩,⟨Z2976,(R (R Z6822 u92 92) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z296 u86 86),Z3954,(R Z7822 u104 104),(R Z296 u86 86)⟩,⟨Z1403,Z4821,Z1403,Z1403⟩,⟨Z2347,Z5584,Z2347,Z2347⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7032 u118 118),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4204 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u100 Z1846 100),(R Z5095 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2542 49),Z5882,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R (R Z7184 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),Z4360,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5228 u84 84) u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2769,(R Z6464 u92 92),Z2769,Z2769⟩,⟨Z3566,(R (R Z7279 u18 18) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R Z7746 u118 118),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),Z4708,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2212 u47 47),(R (R Z5402 u86 86) u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3004,(R (R Z6907 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z344 79),Z4004,Z7841,(R u79 Z344 79)⟩,⟨(R Z1499 u95 95),Z4871,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2364 48),(R Z5673 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3153 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4252 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1871,Z5129,Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z6072,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R (R Z7217 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z811,Z4412,Z811,Z811⟩,⟨(R Z2028 u104 104),(R Z5253 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2826 63),Z6584,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,(R Z7334 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,Z7591,(R u65 Z19 65)⟩,⟨Z978,Z4480,Z978,Z978⟩,⟨Z2104,(R Z5304 u84 84),Z2104,Z2104⟩,⟨(R Z2884 u24 24),Z6688,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7776 u104 104),(R u65 Z227 65)⟩,⟨Z1287,(R Z4775 u84 84),Z1287,Z1287⟩,⟨(R u100 Z2276 100),Z5519,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3050 127),(R (R Z6980 u92 92) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4901,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z5808,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R (R Z3224 u118 118) u128 128),Z7136,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4294 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1923,(R Z5177 u106 106),Z1923,Z1923⟩,⟨(R Z2673 u36 36),(R (R Z6184 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3498,(R (R Z7248 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R Z7663 u92 92),(R u1 Z36 1)⟩,⟨(R Z1070 u86 86),Z4600,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2140,(R Z5334 u86 86),Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z271,Z3882,(R Z7806 u118 118),Z271⟩,⟨Z1364,(R Z4798 u86 86),Z1364,Z1364⟩,⟨Z2328,Z5564,Z2328,Z2328⟩,⟨Z3091,(R Z7014 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z477,Z4184,Z477,Z477⟩,⟨Z1765,(R Z5075 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2529 113),(R Z5838 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z7166,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4336,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1939,(R (R Z5205 u84 84) u86 86),Z1939,Z1939⟩,⟨(R u113 Z2739 113),Z6292,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3533,(R (R Z7267 u18 18) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R (R Z7687 u92 92) u118 118),(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),(R Z4656 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,(R Z5384 u86 86),Z2156,Z2156⟩,⟨Z2981,Z6847,Z2981,Z2981⟩⟩,⟨⟨Z300,(R Z3984 u84 84),(R Z7826 u104 104),Z300⟩,⟨(R (R Z1420 u12 12) u32 32),Z4829,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u48 Z2351 48),Z5617,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3124,(R (R Z7038 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4222 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u100 Z1853 100),Z5107,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2547 49),(R (R Z5964 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R (R Z7189 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z738 15),Z4368,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1978,(R Z5233 u84 84),Z1978,Z1978⟩,⟨Z2776,(R (R Z6488 u92 92) u118 118),Z2776,Z2776⟩,⟨Z3578,(R (R Z7283 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3814,(R Z7750 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨Z1236,(R Z4751 u84 84),Z1236,Z1236⟩,⟨Z2218,(R Z5411 u86 86),Z2218,Z2218⟩,⟨Z3013,(R (R Z6911 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z364,(R Z4024 u106 106),(R Z7851 u118 118),Z364⟩,⟨(R u94 Z1532 94),(R Z4876 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2368,(R Z5692 u106 106),Z2368,Z2368⟩,⟨(R u127 Z3164 127),Z7097,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z4259 u86 86),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1892,(R Z5158 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2632 113),(R Z6096 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R (R Z7221 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4418,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2034,(R (R Z5278 u84 84) u106 106),Z2034,Z2034⟩,⟨(R u127 Z2841 127),Z6612,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3637,(R Z7342 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R Z7614 u104 104),(R u65 Z23 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4488 u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2109,(R Z5312 u84 84),Z2109,Z2109⟩,⟨Z2912,Z6715,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3864,Z7783,(R u65 Z238 65)⟩,⟨Z1298,(R Z4782 u84 84),Z1298,Z1298⟩,⟨Z2295,Z5530,Z2295,Z2295⟩,⟨(R u127 Z3061 127),(R Z6994 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,(R Z5059 u84 84),Z1712,Z1712⟩,⟨(R u48 (R Z2479 u47 47) 48),Z5816,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u63 Z3237 63),Z7151,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,(R Z4303 u86 86),Z676,Z676⟩,⟨Z1927,Z5190,Z1927,Z1927⟩,⟨Z2684,(R (R Z6204 u18 18) u82 82),Z2684,Z2684⟩,⟨Z3508,(R (R Z7252 u18 18) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R (R Z7670 u92 92) u104 104),(R u1 Z42 1)⟩,⟨Z1075,Z4616,Z1075,Z1075⟩,⟨Z2144,(R Z5339 u86 86),Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z277,Z3886,Z7811,Z277⟩,⟨Z1387,(R Z4806 u106 106),Z1387,Z1387⟩,⟨Z2338,(R Z5569 u106 106),Z2338,Z2338⟩,⟨Z3095,(R (R Z7020 u104 104) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4190 u84 84) u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1788 u36 36),(R (R Z5081 u86 86) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2533 113),(R Z5844 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7173 u18 18) u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4342 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1943,(R Z5213 u84 84),Z1943,Z1943⟩,⟨(R Z2750 u118 118),Z6412,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3540,(R (R Z7271 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7736,(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),(R Z4672 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2161,(R Z5389 u86 86),Z2161,Z2161⟩,⟨Z2988,Z6880,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R (R Z7830 u104 104) u118 118),(R u15 Z320 15)⟩,⟨(R Z1470 u30 30),Z4840,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2355,Z5623,Z2355,Z2355⟩,⟨(R u63 Z3128 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4232 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1860 100),Z5113,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2575 113),Z6008,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R (R Z7194 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),Z4376,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u47 47),(R (R Z5240 u84 84) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,Z6548,Z2806,Z2806⟩,⟨Z3587,(R (R Z7287 u18 18) u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3826,Z7755,(R (R Z167 u12 12) u36 36)⟩,⟨Z1254,Z4759,Z1254,Z1254⟩,⟨Z2235,Z5422,Z2235,Z2235⟩,⟨(R Z3017 u106 106),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z376 u24 24),Z4032,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z4881,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2384,(R Z5789 u106 106),Z2384,Z2384⟩,⟨Z3177,(R (R Z7111 u92 92) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),(R Z4266 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1899,Z5163,Z1899,Z1899⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z922,Z4424,Z922,Z922⟩,⟨(R u48 Z2044 48),(R Z5284 u84 84),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z2850 127),(R Z6632 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,(R Z7363 u104 104),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7395 u118 118),(R u1 Z4 1)⟩,⟨Z960,Z4450,Z960,Z960⟩,⟨Z2083,(R (R Z5292 u84 84) u106 106),Z2083,Z2083⟩,⟨Z2862,(R Z6652 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z194,Z3832,(R Z7761 u118 118),Z194⟩,⟨Z1265,Z4765,Z1265,Z1265⟩,⟨Z2241,(R Z5474 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z6933,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4048,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4887 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u112 112),(R Z5796 u106 106),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R Z3200 u30 30),Z7128,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4284 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1907,Z5169,Z1907,Z1907⟩,⟨Z2658,Z6148,Z2658,Z2658⟩,⟨Z3456,(R (R (R (R Z7231 u18 18) u82 82) u92 92) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R (R Z7645 u92 92) u104 104),(R u65 Z28 65)⟩,⟨Z1025,Z4508,Z1025,Z1025⟩,⟨(R Z2131 u106 106),(R Z5324 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2926 49),Z6742,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z259,Z3875,(R Z7797 u104 104),Z259⟩,⟨(R u94 Z1321 94),(R Z4787 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2312,Z5554,Z2312,Z2312⟩,⟨Z3073,Z7000,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1735 u36 36),(R Z5067 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2515 49),(R Z5822 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z7158,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4312 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1932,(R (R Z5195 u84 84) u86 86),Z1932,Z1932⟩,⟨Z2700,(R (R Z6220 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3519,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7677 u92 92),(R u65 Z66 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),Z4632,(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2149,(R Z5350 u86 86),Z2149,Z2149⟩,⟨Z2969,(R Z6767 u92 92),Z2969,Z2969⟩⟩,⟨⟨Z291,Z3926,(R Z7817 u118 118),Z291⟩,⟨(R Z1393 u95 95),Z4818,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2343,Z5578,Z2343,Z2343⟩,⟨Z3105,Z7027,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z496 76),(R Z4198 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u100 Z1799 100),(R Z5087 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2538 113),(R Z5852 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z719 u80 80),Z4350,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1968,(R Z5223 u84 84),Z1968,Z1968⟩,⟨Z2766,Z6448,Z2766,Z2766⟩,⟨Z3560,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,Z7742,(R u65 Z126 65)⟩,⟨(R Z1181 u95 95),Z4700,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2197,(R (R Z5398 u86 86) u106 106),Z2197,Z2197⟩,⟨Z2995,(R (R Z6902 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z340 79),Z3998,Z7837,(R u79 Z340 79)⟩,⟨(R u94 Z1481 94),Z4868,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u48 Z2361 48),Z5650,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3140 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4244 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u100 Z1868 100),Z5124,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2598 49),(R Z6056 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R (R Z7199 u18 18) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),Z4400,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),(R Z5246 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2820 63),Z6572,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3595,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z7479,(R u1 Z9 1)⟩,⟨(R Z966 u84 84),Z4462,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2093,(R (R Z5297 u84 84) u106 106),Z2093,Z2093⟩,⟨Z2876,Z6672,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7765,(R u65 Z221 65)⟩,⟨Z1283,(R Z4770 u84 84),Z1283,Z1283⟩,⟨(R u48 Z2248 48),(R Z5493 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3042,(R (R Z6975 u92 92) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z411 1),(R Z4126 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4893,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5801 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3210 94),Z7132,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4288 u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1919,(R Z5173 u106 106),Z1919,Z1919⟩,⟨(R Z2670 u36 36),Z6168,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3464,(R (R (R Z7235 u18 18) u82 82) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7650 u92 92) u118 118),(R u65 Z32 65)⟩,⟨Z1063,Z4592,Z1063,Z1063⟩,⟨Z2137,(R Z5331 u86 86),Z2137,Z2137⟩,⟨(R u113 Z2943 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z267,Z3879,(R (R Z7801 u104 104) u118 118),Z267⟩,⟨Z1341,(R Z4793 u86 86),Z1341,Z1341⟩,⟨(R Z2319 u47 47),(R Z5559 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3085,Z7010,Z3085,Z3085⟩⟩,⟨⟨Z465,Z4170,Z465,Z465⟩,⟨(R u100 Z1751 100),(R Z5072 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2526 113),Z5831,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z7162,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4320,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1936,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1936,Z1936⟩,⟨(R u49 Z2717 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3527,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7684 u92 92),Z88⟩,⟨(R Z1154 u24 24),Z4644,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R Z5360 u86 86),Z2153,Z2153⟩,⟨Z2977,(R Z6826 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R Z297 u86 86),Z3978,(R Z7823 u104 104),(R Z297 u86 86)⟩,⟨Z1409,Z4823,Z1409,Z1409⟩,⟨Z2348,Z5585,Z2348,Z2348⟩,⟨(R (R Z3120 u92 92) u128 128),Z7033,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z512,(R Z4206 u84 84),Z512,Z512⟩,⟨(R u100 Z1847 100),Z5101,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2543 49),Z5922,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R (R Z7185 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),Z4362,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5229 u84 84),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2771,(R (R Z6468 u92 92) u104 104),Z2771,Z2771⟩,⟨Z3572,(R (R Z7280 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7747,(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4724,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2214 u47 47),(R Z5405 u86 86),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3006,(R (R Z6908 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),Z4016,(R Z7842 u118 118),(R u79 Z346 79)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z4873,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2365,Z5677,Z2365,Z2365⟩,⟨(R u127 Z3154 127),Z7058,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z4254 u86 86),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1873,(R Z5131 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2622 113),(R Z6076 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,(R (R Z7218 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4414,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z5255 u84 84),Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6600,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,(R (R Z7336 u92 92) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7596,(R u65 Z20 65)⟩,⟨Z979,Z4482,Z979,Z979⟩,⟨Z2105,(R Z5305 u84 84),Z2105,Z2105⟩,⟨(R Z2885 u24 24),(R Z6696 u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7778 u104 104),(R u65 Z232 65)⟩,⟨Z1288,(R Z4776 u84 84),Z1288,Z1288⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5520,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 Z3051 127),(R Z6981 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4902,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z5810,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u63 Z3232 63),Z7139,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4296 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1924,Z5181,Z1924,Z1924⟩,⟨Z2678,(R (R (R Z6188 u18 18) u82 82) u92 92),Z2678,Z2678⟩,⟨Z3503,(R (R Z7249 u18 18) u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R (R Z7665 u92 92) u118 118),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),Z4604,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2141,(R Z5335 u86 86),Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z272,Z3883,Z7807,Z272⟩,⟨Z1366,Z4799,Z1366,Z1366⟩,⟨Z2329,Z5565,Z2329,Z2329⟩,⟨Z3092,Z7015,Z3092,Z3092⟩⟩,⟨⟨Z478,Z4186,Z478,Z478⟩,⟨Z1782,(R Z5076 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2530 113),(R Z5840 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7167,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4338,Z704,Z704⟩,⟨Z1940,(R (R Z5206 u84 84) u86 86),Z1940,Z1940⟩,⟨(R u113 Z2743 113),Z6312,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3534,(R (R Z7268 u18 18) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7733,(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R Z4662 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2157,(R Z5385 u86 86),Z2157,Z2157⟩,⟨Z2983,(R Z6863 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z308 15),(R Z3986 u86 86),(R Z7827 u104 104),(R u15 Z308 15)⟩,⟨Z1447,(R Z4831 u106 106),Z1447,Z1447⟩,⟨(R u48 Z2352 48),(R Z5618 u106 106),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3125 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4226 u84 84) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u100 Z1854 100),(R Z5108 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2549 49),(R Z5984 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,(R (R (R Z7190 u18 18) u82 82) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4370,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1983,(R Z5234 u84 84),Z1983,Z1983⟩,⟨Z2777,Z6536,Z2777,Z2777⟩,⟨Z3579,(R (R Z7284 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,(R (R Z7752 u104 104) u118 118),(R Z164 u36 36)⟩,⟨Z1238,(R Z4752 u86 86),Z1238,Z1238⟩,⟨Z2219,(R Z5415 u86 86),Z2219,Z2219⟩,⟨(R Z3014 u106 106),(R (R Z6912 u18 18) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z366,Z4026,Z366,Z366⟩,⟨(R u94 Z1533 94),Z4877,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2373,Z5695,Z2373,Z2373⟩,⟨(R u127 Z3165 127),Z7101,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R Z4260 u86 86),(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1893,Z5159,Z1893,Z1893⟩,⟨(R u113 Z2633 113),Z6100,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,(R (R Z7222 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4419,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u48 Z2038 48),(R Z5279 u84 84),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z2846 127),Z6616,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,Z7356,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,Z7622,(R u65 Z24 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z4492,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2121,(R Z5313 u86 86),Z2121,Z2121⟩,⟨(R u49 Z2914 49),(R Z6719 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7786,(R u65 Z239 65)⟩,⟨Z1304,(R Z4783 u84 84),Z1304,Z1304⟩,⟨Z2300,Z5531,Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6995,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1729,(R Z5060 u84 84),Z1729,Z1729⟩,⟨(R u49 Z2509 49),(R Z5817 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),(R Z7152 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z678,(R Z4304 u86 86),Z678,Z678⟩,⟨Z1928,Z5191,Z1928,Z1928⟩,⟨(R u100 Z2685 100),(R (R (R Z6205 u18 18) u82 82) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3512,(R (R Z7253 u18 18) u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R (R (R Z7671 u92 92) u104 104) u118 118),(R u1 Z44 1)⟩,⟨Z1086,Z4617,Z1086,Z1086⟩,⟨Z2145,(R Z5343 u86 86),Z2145,Z2145⟩,⟨Z2961,(R (R Z6760 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z282,Z3895,(R Z7813 u118 118),Z282⟩,⟨(R (R Z1388 u92 92) u95 95),Z4812,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2339,(R Z5570 u106 106),Z2339,Z2339⟩,⟨Z3096,(R Z7021 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4191 u84 84) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1789 u36 36),(R Z5082 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2534 113),(R Z5845 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7175 u18 18) u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4343 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1944,(R (R Z5215 u84 84) u106 106),Z1944,Z1944⟩,⟨Z2755,Z6416,Z2755,Z2755⟩,⟨Z3542,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7737,(R u65 Z115 65)⟩,⟨Z1167,Z4676,Z1167,Z1167⟩,⟨Z2162,(R (R Z5390 u86 86) u106 106),Z2162,Z2162⟩,⟨Z2989,(R Z6881 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z328 79),Z3993,(R Z7831 u104 104),(R u79 Z328 79)⟩,⟨(R Z1471 u30 30),(R Z4842 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2356,Z5629,Z2356,Z2356⟩,⟨(R u63 Z3136 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4236 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1864 100),Z5114,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6016,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3353,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),Z4388,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u47 47),(R Z5241 u84 84),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z2808 63),Z6552,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3827,Z7756,(R u76 Z172 76)⟩,⟨Z1259,Z4760,Z1259,Z1259⟩,⟨Z2236,(R Z5424 u106 106),Z2236,Z2236⟩,⟨Z3018,(R (R Z6916 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z377 u24 24),Z4038,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z4882,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2394,Z5790,Z2394,Z2394⟩,⟨Z3182,(R Z7112 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R Z4268 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1900,Z5164,Z1900,Z1900⟩,⟨Z2645,Z6132,Z2645,Z2645⟩,⟨Z3420,(R (R Z7226 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨Z937,Z4436,Z937,Z937⟩,⟨(R u48 Z2045 48),(R (R Z5285 u84 84) u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z2852 127),(R Z6636 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3645,(R Z7382 u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7433 u92 92),(R u1 Z5 1)⟩,⟨Z961,Z4452,Z961,Z961⟩,⟨Z2084,(R (R Z5293 u84 84) u106 106),Z2084,Z2084⟩,⟨Z2865,Z6656,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z200 1),Z3842,Z7762,(R u1 Z200 1)⟩,⟨Z1277,Z4766,Z1277,Z1277⟩,⟨Z2242,(R Z5481 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3031 63),(R Z6934 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4122 u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4888 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z5797 u106 106),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R Z3201 u30 30),Z7129,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4285 u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1911,Z5170,Z1911,Z1911⟩,⟨Z2660,Z6152,Z2660,Z2660⟩,⟨Z3458,(R (R (R Z7232 u18 18) u82 82) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7646 u92 92),(R u65 Z29 65)⟩,⟨Z1038,Z4510,Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R Z5326 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),Z6747,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z261,Z3876,(R Z7798 u104 104),Z261⟩,⟨Z1324,(R Z4790 u86 86),Z1324,Z1324⟩,⟨(R Z2316 u47 47),Z5556,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3079,Z7001,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1736 u36 36),(R Z5068 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2518 49),Z5825,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4314,Z693,Z693⟩,⟨Z1933,(R (R Z5196 u84 84) u86 86),Z1933,Z1933⟩,⟨(R u49 Z2706 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R (R Z7259 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7678 u92 92),(R u65 Z68 65)⟩,⟨Z1129,Z4637,Z1129,Z1129⟩,⟨Z2150,(R Z5351 u86 86),Z2150,Z2150⟩,⟨Z2971,(R Z6777 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R Z294 u86 86),(R Z3946 u106 106),(R Z7818 u104 104),(R Z294 u86 86)⟩,⟨Z1396,(R Z4819 u106 106),Z1396,Z1396⟩,⟨Z2344,Z5579,Z2344,Z2344⟩,⟨Z3111,(R Z7029 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u76 Z497 76),(R Z4200 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u100 Z1800 100),Z5088,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2540 113),Z5860,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R (R Z7182 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),Z4352,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5226 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2767,(R Z6456 u92 92),Z2767,Z2767⟩,⟨Z3561,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,Z7743,(R u65 Z127 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4704,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2204,(R (R Z5400 u86 86) u106 106),Z2204,Z2204⟩,⟨Z2998,(R (R Z6904 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z341 79),Z4000,(R Z7838 u118 118),(R u79 Z341 79)⟩,⟨(R u94 Z1482 94),(R Z4869 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u48 Z2362 48),Z5651,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3151 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4246 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5125,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u49 Z2608 49),Z6064,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,(R (R Z7201 u18 18) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4404,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z2025 u104 104),(R Z5249 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2823 63),(R Z6576 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3596,(R Z7320 u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z7485,(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z4466,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2095,(R Z5300 u84 84),Z2095,Z2095⟩,⟨(R Z2882 u24 24),Z6676,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3855,(R Z7768 u118 118),(R u65 Z225 65)⟩,⟨Z1285,(R Z4771 u84 84),Z1285,Z1285⟩,⟨(R u48 Z2254 48),(R Z5514 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3045 127),(R Z6978 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4127 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4895,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2465 48),Z5804,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u94 Z3213 94),Z7133,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4290 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1920,(R Z5175 u106 106),Z1920,Z1920⟩,⟨(R Z2671 u36 36),(R (R Z6172 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3465,(R (R (R (R Z7236 u18 18) u82 82) u92 92) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7651 u92 92),(R u65 Z34 65)⟩,⟨Z1064,(R Z4594 u106 106),Z1064,Z1064⟩,⟨Z2138,(R Z5332 u86 86),Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R (R (R Z6752 u18 18) u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z269,Z3880,(R Z7802 u104 104),Z269⟩,⟨Z1343,(R Z4796 u86 86),Z1343,Z1343⟩,⟨Z2326,Z5561,Z2326,Z2326⟩,⟨Z3086,Z7011,Z3086,Z3086⟩⟩,⟨⟨Z466,Z4172,Z466,Z466⟩,⟨(R u100 Z1754 100),(R Z5073 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2527 113),Z5835,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z7163,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4322,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1937,(R (R Z5202 u84 84) u86 86),Z1937,Z1937⟩,⟨(R u49 Z2719 49),Z6264,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,(R (R Z7264 u18 18) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R (R Z7685 u92 92) u118 118),(R u1 Z89 1)⟩,⟨Z1155,Z4648,Z1155,Z1155⟩,⟨Z2154,(R Z5382 u86 86),Z2154,Z2154⟩,⟨Z2978,(R Z6828 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z298 u86 86),Z3980,(R Z7824 u104 104),(R Z298 u86 86)⟩,⟨(R (R Z1417 u12 12) u32 32),Z4824,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u48 Z2349 48),Z5586,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3122 u92 92) u128 128),(R Z7036 u118 118),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4208 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1848 100),Z5103,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2544 49),Z5956,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),Z4364,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1975 u118 118),(R Z5230 u84 84),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2773,(R Z6472 u92 92),Z2773,Z2773⟩,⟨Z3575,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3811,(R Z7748 u104 104),Z139⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4728,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2215 u47 47),(R Z5406 u86 86),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3009,(R (R Z6909 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z349,Z4018,Z7845,Z349⟩,⟨(R u96 (R u94 Z1529 94) 96),Z4874,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2366,Z5684,Z2366,Z2366⟩,⟨(R u127 Z3162 127),Z7062,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4257 u86 86),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1885,Z5135,Z1885,Z1885⟩,⟨(R u113 Z2623 113),Z6080,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,(R (R Z7219 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4416,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u48 Z2032 48),(R Z5256 u84 84),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z2837 127),(R Z6604 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,(R Z7338 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z7601,(R u65 Z21 65)⟩,⟨Z980,Z4484,Z980,Z980⟩,⟨Z2107,(R Z5310 u84 84),Z2107,Z2107⟩,⟨(R u88 Z2892 88),(R Z6712 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R Z7781 u104 104),(R u65 Z233 65)⟩,⟨Z1291,(R (R Z4777 u84 84) u106 106),Z1291,Z1291⟩,⟨(R u76 Z2278 76),Z5523,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3056 127),Z6992,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4903,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5814,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3233 63),Z7144,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4301 u86 86),Z669,Z669⟩,⟨Z1925,Z5184,Z1925,Z1925⟩,⟨(R u100 Z2679 100),(R (R Z6196 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3505,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R (R Z7668 u92 92) u104 104),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z4610,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2142,(R Z5337 u86 86),Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z273,Z3884,Z7808,Z273⟩,⟨Z1381,Z4804,Z1381,Z1381⟩,⟨Z2330,(R Z5566 u106 106),Z2330,Z2330⟩,⟨Z3093,(R Z7017 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R Z480 u12 12),Z4188,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1783,(R Z5079 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2531 113),(R Z5841 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7169,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4340,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1941,(R (R Z5207 u84 84) u86 86),Z1941,Z1941⟩,⟨(R u113 Z2744 113),Z6332,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,(R (R Z7269 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7734 u104 104),(R u1 Z101 1)⟩,⟨(R u88 Z1161 88),(R Z4664 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2158,(R Z5387 u86 86),Z2158,Z2158⟩,⟨Z2984,Z6870,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z309 15),(R Z3988 u86 86),(R (R Z7828 u104 104) u118 118),(R u15 Z309 15)⟩,⟨(R Z1468 u30 30),Z4836,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2353,Z5619,Z2353,Z2353⟩,⟨(R u63 Z3126 63),(R (R (R Z7041 u18 18) u82 82) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4228 u84 84) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u100 Z1858 100),Z5110,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2569 113),Z6000,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3341,(R (R Z7192 u18 18) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z747 79),Z4372,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,(R Z5238 u84 84),Z1989,Z1989⟩,⟨Z2778,Z6540,Z2778,Z2778⟩,⟨Z3581,(R (R (R Z7285 u18 18) u82 82) u118 118),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3817,(R Z7753 u104 104),(R (R Z165 u12 12) u36 36)⟩,⟨Z1239,Z4754,Z1239,Z1239⟩,⟨Z2224,(R Z5416 u86 86),Z2224,Z2224⟩,⟨(R Z3015 u106 106),(R (R Z6913 u18 18) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4028,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1536 94),Z4878,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2382,Z5699,Z2382,Z2382⟩,⟨(R u127 Z3166 127),Z7106,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4262 u86 86),Z618,Z618⟩,⟨Z1894,Z5160,Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R (R Z7223 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4420,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u48 Z2039 48),(R Z5282 u84 84),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z2847 127),(R Z6624 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,Z7358,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R Z7628 u118 118),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),Z4496,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2122,(R Z5318 u86 86),Z2122,Z2122⟩,⟨(R u49 Z2917 49),Z6728,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z244,Z3868,Z7787,Z244⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z4784 u86 86),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2302,Z5551,Z2302,Z2302⟩,⟨(R u127 Z3063 127),Z6996,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1730,(R Z5061 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2510 49),(R Z5818 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),(R Z7153 u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z684,(R Z4306 u86 86),Z684,Z684⟩,⟨Z1929,Z5192,Z1929,Z1929⟩,⟨(R u100 Z2687 100),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3514,(R (R Z7254 u18 18) u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R (R Z7672 u92 92) u104 104),(R u65 Z62 65)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),Z4620,(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2146,(R (R Z5345 u86 86) u106 106),Z2146,Z2146⟩,⟨Z2965,(R (R Z6761 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z284,(R Z3910 u86 86),Z7814,Z284⟩,⟨(R (R Z1389 u92 92) u95 95),Z4813,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2340,(R Z5571 u106 106),Z2340,Z2340⟩,⟨Z3097,Z7023,Z3097,Z3097⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4192 u84 84) u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u100 Z1796 100),(R Z5083 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2535 113),(R Z5846 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R (R Z7176 u18 18) u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z715,(R Z4344 u106 106),Z715,Z715⟩,⟨Z1955,(R Z5220 u84 84),Z1955,Z1955⟩,⟨Z2757,Z6420,Z2757,Z2757⟩,⟨Z3543,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7739 u118 118),(R u65 Z116 65)⟩,⟨Z1168,Z4684,Z1168,Z1168⟩,⟨Z2189,(R Z5394 u86 86),Z2189,Z2189⟩,⟨Z2990,(R (R Z6884 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z331 79),Z3994,(R (R Z7832 u104 104) u118 118),(R u79 Z331 79)⟩,⟨(R u94 Z1478 94),Z4846,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2358,Z5631,Z2358,Z2358⟩,⟨(R u63 Z3137 63),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4241 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5118,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2594,(R Z6024 u118 118),Z2594,Z2594⟩,⟨Z3357,(R (R Z7196 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4390,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2003 u47 47),(R Z5242 u84 84),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z2811 63),(R Z6564 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,(R (R Z7289 u18 18) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3829,(R Z7757 u118 118),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1260,(R Z4761 u106 106),Z1260,Z1260⟩,⟨Z2237,Z5429,Z2237,Z2237⟩,⟨(R u63 Z3019 63),Z6917,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4040,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1545 94),(R Z4883 u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5791,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3194,(R Z7113 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R Z4278 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1901,(R Z5165 u106 106),Z1901,Z1901⟩,⟨Z2647,Z6136,Z2647,Z2647⟩,⟨Z3451,(R (R (R Z7228 u18 18) u82 82) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z940,Z4440,Z940,Z940⟩,⟨Z2046,(R Z5289 u84 84),Z2046,Z2046⟩,⟨Z2855,(R Z6640 u104 104),Z2855,Z2855⟩,⟨Z3647,Z7387,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7475,(R u1 Z6 1)⟩,⟨(R Z964 u84 84),Z4458,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2087,(R (R Z5295 u84 84) u106 106),Z2087,Z2087⟩,⟨Z2870,Z6660,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z201 1),Z3847,Z7763,(R u1 Z201 1)⟩,⟨Z1280,Z4767,Z1280,Z1280⟩,⟨(R u48 Z2243 48),(R Z5488 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3036 63),(R Z6972 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z406,(R Z4124 u84 84),Z406,Z406⟩,⟨Z1659,Z4891,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5799 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3203 u30 30),(R Z7130 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4286 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1913,Z5171,Z1913,Z1913⟩,⟨Z2665,Z6156,Z2665,Z2665⟩,⟨Z3460,(R (R (R Z7233 u18 18) u82 82) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7647 u92 92),(R u65 Z30 65)⟩,⟨Z1046,Z4512,Z1046,Z1046⟩,⟨(R Z2134 u106 106),(R Z5327 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z262,Z3877,(R Z7799 u104 104),Z262⟩,⟨(R u94 Z1333 94),(R Z4791 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2317 u47 47),Z5557,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3080,(R Z7007 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z455,(R Z4164 u106 106),Z455,Z455⟩,⟨Z1737,(R Z5070 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z5826,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z7160,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4316,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1934,(R (R Z5199 u84 84) u86 86),Z1934,Z1934⟩,⟨(R u49 Z2707 49),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R (R Z7260 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7682 u92 92),(R u65 Z70 65)⟩,⟨(R Z1151 u24 24),Z4638,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2151,(R Z5354 u86 86),Z2151,Z2151⟩,⟨Z2972,(R Z6819 u92 92),Z2972,Z2972⟩⟩,⟨⟨Z295,Z3950,(R Z7819 u104 104),Z295⟩,⟨Z1398,Z4820,Z1398,Z1398⟩,⟨Z2345,Z5580,Z2345,Z2345⟩,⟨(R Z3118 u128 128),Z7031,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4202 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1817,Z5093,Z1817,Z1817⟩,⟨Z2541,Z5872,Z2541,Z2541⟩,⟨Z3322,(R (R Z7183 u18 18) u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),Z4358,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1972 u104 104),(R Z5227 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2768,(R Z6460 u92 92),Z2768,Z2768⟩,⟨Z3563,(R (R Z7278 u18 18) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7744,(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4706,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2210 u47 47),(R (R Z5401 u86 86) u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3002,(R (R (R Z6905 u18 18) u82 82) u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),Z4002,Z7839,(R u79 Z343 79)⟩,⟨(R u94 Z1483 94),Z4870,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 Z2363 48),Z5652,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3152 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4250 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5126,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u49 Z2610 49),Z6068,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R (R (R Z7215 u18 18) u82 82) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4410,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2027 u104 104),(R (R Z5251 u84 84) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2824 63),Z6580,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,Z7328,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R (R Z7571 u92 92) u104 104),(R u1 Z18 1)⟩,⟨Z969,Z4468,Z969,Z969⟩,⟨Z2102,(R Z5301 u84 84),Z2102,Z2102⟩,⟨(R Z2883 u24 24),(R Z6684 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7774 u118 118),(R u65 Z226 65)⟩,⟨Z1286,(R Z4772 u84 84),Z1286,Z1286⟩,⟨(R (R Z2266 u12 12) u36 36),Z5515,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3049 127),(R Z6979 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4128 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4897,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2469 48),Z5805,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u94 Z3222 94),Z7134,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4292 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1922,(R Z5176 u106 106),Z1922,Z1922⟩,⟨(R Z2672 u36 36),(R (R Z6176 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3467,(R (R (R Z7237 u18 18) u82 82) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R (R Z7660 u92 92) u104 104),Z35⟩,⟨Z1065,(R Z4596 u106 106),Z1065,Z1065⟩,⟨Z2139,(R (R Z5333 u86 86) u106 106),Z2139,Z2139⟩,⟨(R u113 Z2947 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z270,Z3881,Z7804,Z270⟩,⟨Z1357,(R Z4797 u86 86),Z1357,Z1357⟩,⟨Z2327,Z5563,Z2327,Z2327⟩,⟨Z3087,Z7012,Z3087,Z3087⟩⟩,⟨⟨Z476,Z4180,Z476,Z476⟩,⟨(R Z1763 u106 106),(R Z5074 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2528 113),Z5836,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7164,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z702,Z4334,Z702,Z702⟩,⟨Z1938,(R (R Z5203 u84 84) u86 86),Z1938,Z1938⟩,⟨(R u113 Z2738 113),(R Z6268 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R Z7686 u92 92),(R u1 Z90 1)⟩,⟨(R u88 Z1156 88),(R Z4652 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,(R (R Z5383 u86 86) u106 106),Z2155,Z2155⟩,⟨Z2979,Z6842,Z2979,Z2979⟩⟩,⟨⟨(R Z299 u86 86),(R Z3982 u84 84),(R (R Z7825 u104 104) u118 118),(R Z299 u86 86)⟩,⟨(R Z1418 u12 12),Z4825,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u48 Z2350 48),Z5595,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R Z7037 u18 18) u82 82),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4220 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1852 100),Z5106,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2546 49),Z5960,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R Z7187 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),Z4366,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5232 u84 84),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2774,(R Z6476 u92 92),Z2774,Z2774⟩,⟨Z3577,(R (R Z7282 u18 18) u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R Z7749 u104 104),Z141⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨Z2217,(R Z5409 u86 86),Z2217,Z2217⟩,⟨(R Z3012 u106 106),(R (R (R Z6910 u18 18) u82 82) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z353,Z4020,Z7850,Z353⟩,⟨(R u96 (R u94 Z1530 94) 96),Z4875,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2367,(R Z5690 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3163 127),Z7067,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z4258 u86 86),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1886,Z5157,Z1886,Z1886⟩,⟨(R u113 Z2624 113),Z6084,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4417,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2033,(R Z5277 u84 84),Z2033,Z2033⟩,⟨(R u127 Z2840 127),Z6608,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3635,(R (R Z7341 u92 92) u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7612 u104 104),(R u65 Z22 65)⟩,⟨Z990,(R Z4486 u106 106),Z990,Z990⟩,⟨Z2108,(R Z5311 u84 84),Z2108,Z2108⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R Z6714 u18 18) u82 82),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,Z7782,(R u65 Z237 65)⟩,⟨Z1292,(R Z4781 u84 84),Z1292,Z1292⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5529,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3057 127),Z6993,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5057 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z5815,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3234 63),Z7146,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4302 u86 86),Z671,Z671⟩,⟨Z1926,Z5186,Z1926,Z1926⟩,⟨(R u100 Z2681 100),(R (R Z6200 u18 18) u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3506,(R (R Z7251 u18 18) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R (R Z7669 u92 92) u104 104),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z4612,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2143,(R Z5338 u86 86),Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z3885,(R Z7810 u118 118),Z275⟩,⟨Z1382,Z4805,Z1382,Z1382⟩,⟨Z2331,(R Z5567 u106 106),Z2331,Z2331⟩,⟨Z3094,(R Z7018 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4189 u84 84) u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1786 u36 36),(R Z5080 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2532 113),(R Z5842 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7171,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,(R Z4341 u106 106),Z706,Z706⟩,⟨Z1942,(R Z5208 u84 84),Z1942,Z1942⟩,⟨(R u113 Z2745 113),Z6348,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3538,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,Z7735,(R u1 Z103 1)⟩,⟨(R u88 Z1162 88),(R Z4668 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2159,(R Z5388 u86 86),Z2159,Z2159⟩,⟨Z2986,Z6873,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z315 15),Z3990,(R Z7829 u104 104),(R u15 Z315 15)⟩,⟨(R Z1469 u30 30),Z4837,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2354,Z5622,Z2354,Z2354⟩,⟨(R u63 Z3127 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4230 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u100 Z1859 100),Z5112,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2570 113),(R Z6004 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R (R Z7193 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),Z4374,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1999 u47 47),(R Z5239 u84 84),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2779,(R Z6544 u104 104),Z2779,Z2779⟩,⟨Z3586,(R (R Z7286 u18 18) u82 82),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3823,Z7754,(R (R Z166 u12 12) u36 36)⟩,⟨Z1248,Z4756,Z1248,Z1248⟩,⟨Z2229,(R Z5417 u86 86),Z2229,Z2229⟩,⟨(R Z3016 u106 106),(R (R Z6914 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z375,Z4030,Z375,Z375⟩,⟨(R u96 (R u94 Z1538 94) 96),Z4880,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨Z2383,Z5706,Z2383,Z2383⟩,⟨Z3175,(R Z7108 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),(R Z4264 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1896,Z5162,Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6108,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,(R (R Z7224 u18 18) u82 82),Z3413,Z3413⟩⟩,⟨⟨Z917,Z4422,Z917,Z917⟩,⟨Z2040,(R Z5283 u84 84),Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6628,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,Z7361,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3704,Z7629,(R u65 Z26 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4502,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2125,(R Z5319 u86 86),Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z3873,Z7790,Z247⟩,⟨(R (R Z1313 u18 18) u30 30),(R Z4785 u86 86),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2303,(R Z5552 u106 106),Z2303,Z2303⟩,⟨Z3068,Z6997,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1733 u36 36),(R Z5064 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2511 49),(R Z5820 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z7155 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z686,(R Z4308 u86 86),Z686,Z686⟩,⟨Z1930,(R (R Z5193 u84 84) u86 86),Z1930,Z1930⟩,⟨(R u100 Z2690 100),(R (R Z6212 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3515,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7673 u92 92),(R u65 Z63 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R Z4624 u106 106),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2147,(R Z5346 u86 86),Z2147,Z2147⟩,⟨Z2966,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z286,(R Z3911 u86 86),(R Z7815 u118 118),Z286⟩,⟨(R (R Z1390 u92 92) u95 95),Z4814,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2341,Z5574,Z2341,Z2341⟩,⟨Z3099,(R Z7025 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z486 76),(R Z4194 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u100 Z1797 100),(R Z5085 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2536 113),(R Z5850 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7178 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z716 94),Z4346,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1957,(R Z5221 u84 84),Z1957,Z1957⟩,⟨Z2762,(R Z6424 u104 104),Z2762,Z2762⟩,⟨Z3553,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,Z7740,(R u65 Z117 65)⟩,⟨Z1171,Z4688,Z1171,Z1171⟩,⟨Z2191,(R Z5395 u86 86),Z2191,Z2191⟩,⟨Z2991,Z6900,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z334 79),Z3995,Z7833,(R u79 Z334 79)⟩,⟨(R u94 Z1479 94),Z4847,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 Z2359 48),(R Z5635 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3138 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4242 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5119,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2596 49),Z6028,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R (R Z7197 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),Z4392,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R Z5244 u84 84),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6565,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3830,Z7758,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1261,Z4762,Z1261,Z1261⟩,⟨Z2238,(R Z5447 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3023 63),(R Z6920 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4044,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z4884 u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R (R Z2396 u106 106) u112 112),Z5793,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3198,(R Z7114 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),(R Z4280 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1905,Z5166,Z1905,Z1905⟩,⟨Z2652,Z6140,Z2652,Z2652⟩,⟨Z3452,(R (R (R Z7229 u18 18) u82 82) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z941,(R Z4444 u106 106),Z941,Z941⟩,⟨(R u48 Z2050 48),(R Z5290 u84 84),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2859,(R (R Z6645 u104 104) u118 118),Z2859,Z2859⟩,⟨Z3649,Z7388,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36267 ok36267)
