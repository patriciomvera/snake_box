import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s24201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5637505059) (lf 57349) (lf 57349)) (node (lf 7315234829) (lf 963872580610506796) (lf 7315234829) (lf 7315234829)) (node (lf 64327403610181) (lf 1004418179181199434) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 9003074065242245660740) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 1008919579315667022) (lf 42334217805837) (lf 42334217805837)) (node (lf 11511308769138242404404) (lf 9150666020136072118318) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332555817037) (lf 891820483057057800) (lf 53332555817037) (lf 53332555817037)) (lf 1056865)) (node (node (lf 1237015) (lf 8265006115321614434320) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 8855337977568157040698) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1089999768121016514) (lf 9396092940) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3326259)) (node (node (lf 221207) (lf 8855301932278463594524) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 1080987063388209236) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 11409358890) (lf 7449731119) (lf 7449731119)) (lf 3539297))) (node (node (node (lf 873778601320824964) (lf 927848737299611694) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1974465) (lf 981894675969933356) (lf 1974465) (lf 1974465)) (node (lf 119311441649815) (lf 16376127604) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477912) (lf 9002956974950468698186) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1171471) (lf 1117015865977405536) (lf 1171471) (lf 1171471)) (node (lf 532539) (lf 7896071253637961613364) (lf 532539) (lf 532539)) (node (lf 51132995575837) (lf 990907372917112840) (lf 51132995575837) (lf 51132995575837)) (lf 3187075)) (node (node (lf 10738647188) (lf 9150666003643397701648) (lf 10738647188) (lf 10738647188)) (node (lf 8486466157489772093634) (lf 8855355995265201438784) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 97866467393556) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 1826967) (lf 7896134290838605381660) (lf 1826967) (lf 1826967)) (node (lf 130305886822541) (lf 134153237331976) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200706664) (lf 909834881834975288) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 900827140340645946) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177462849682) (lf 1080981565829988396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 66526963769429) (lf 76969572139016) (lf 66526963769429) (lf 66526963769429)) (node (lf 8657936477) (lf 134156257230956) (lf 8657936477) (lf 8657936477))) (node (node (lf 10035172900632860393480) (lf 864770297587662864) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516155) (lf 963869282075836468) (lf 516155) (lf 516155)) (node (lf 778327) (lf 76972793577484) (lf 778327) (lf 778327)) (lf 3326221)) (node (node (lf 12550643867) (lf 6862972507520915324956) (lf 12550643867) (lf 12550643867)) (node (lf 12101532535098123534344) (lf 8855355999663247949896) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7181262891) (lf 9932963860) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 1843361) (lf 810743593928343596) (lf 1843361) (lf 1843361)) (node (lf 999912930287337614) (lf 122606955462698) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 16375513144) (lf 16309182643) (lf 16309182643)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 1116999922857476160) (lf 9597722763) (lf 9597722763)) (node (lf 16443154581) (lf 837765193840148526) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278219) (lf 134148203528200) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 14161207443) (lf 810727103401459728) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 918834385179476022) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 76972793724940) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211559)) (node (node (lf 121506572230805) (lf 819740899725983772) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416455883) (lf 1117004865827668044) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016382146554406048989228) (lf 945863679390810150) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490135)) (node (node (lf 32438747488267) (lf 98961684070444) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 122609103093816) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136355885498548) (lf 13154189380) (lf 136355885498548) (lf 136355885498548)) (lf 1116999919636250640)))) (node (node (node (node (lf 548869) (lf 119859854393388) (lf 548869) (lf 548869)) (node (lf 11142328850567594852366) (lf 900825483422728236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 14093639762) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 120959567364166) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 112709673787531) (lf 119859854393428) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959840811) (lf 8264961099116549947444) (lf 3959840811) (lf 3959840811)) (node (lf 6241869909) (lf 990899676335603720) (lf 6241869909) (lf 6241869909)) (lf 8658034753)) (node (node (lf 5838921751) (lf 8265042144118633463824) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821735768226848834) (lf 9150593969139103825978) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 8707836057283482812428) (lf 7047258181) (lf 7047258181)) (lf 3178809)) (node (node (lf 86441664369572614215221262) (lf 900805693018800156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 9150593984532266614870) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 7305793456577180106802) (lf 16175194287) (lf 16175194287)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 1116999921649516590) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 112155823800364) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1004423677276291154) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007723) (lf 14093713490) (lf 1007723) (lf 1007723))) (node (node (lf 5301739535) (lf 6641530507245635469328) (lf 5301739535) (lf 5301739535)) (node (lf 483373) (lf 9150449850652492824628) (lf 483373) (lf 483373)) (node (lf 123709890977997) (lf 1062968266563715080) (lf 123709890977997) (lf 123709890977997)) (lf 3285391)) (node (node (lf 14496825494) (lf 837755296490553372) (lf 14496825494) (lf 14496825494)) (node (lf 8486466157489704943750) (lf 963875879145603136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135255904018630) (lf 9932570644) (lf 135255904018630) (lf 135255904018630)) (lf 3211591)) (node (node (lf 2214830097) (lf 963856087936303132) (lf 2214830097) (lf 2214830097)) (node (lf 1062962225558880396) (lf 9932890132) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 107759119401016) (lf 1990771) (lf 1990771)) (lf 3309941))) (node (node (node (lf 40133315338247) (lf 963877535123947578) (lf 40133315338247) (lf 40133315338247)) (node (lf 3825639475) (lf 1080987063388209196) (lf 3825639475) (lf 3825639475)) (node (lf 12691792317210438565960) (lf 945832893064773640) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 958557) (lf 8707854110164899299410) (lf 958557) (lf 958557))) (node (node (lf 1224996691971768328) (lf 981863889644126224) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564859) (lf 8265105214304626065460) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 93467883945996) (lf 1827031) (lf 1827031)) (lf 3522833)) (node (node (lf 12550627467) (lf 783712102706954268) (lf 12550627467) (lf 12550627467)) (node (lf 118760746303684) (lf 981894675970031688) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726059) (lf 8117513229723985657876) (lf 15906726059) (lf 15906726059)) (lf 3195219)) (node (node (lf 352291) (lf 900815587817930796) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 11409285162) (lf 1728595) (lf 1728595)) (node (lf 7852679253) (lf 120953259130936) (lf 7852679253) (lf 7852679253)) (lf 3359103))) (node (node (node (lf 11476787339) (lf 1008916280780783688) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 7379562416274619760686) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 891810587452260360) (lf 121510733439179) (lf 121510733439179)) (lf 2056431)) (node (node (lf 7748434236364146507923) (lf 8855247882485865283600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 8265105215404137693238) (lf 46734412161093) (lf 46734412161093)) (node (lf 942115) (lf 107761535320076) (lf 942115) (lf 942115)) (lf 3195179)) (node (node (lf 121506840682637) (lf 7600896313666168111132) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410416439435) (lf 9150593979034708475980) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302051044) (lf 108858631045158) (lf 131957302051044) (lf 131957302051044)) (lf 3359067)) (node (node (lf 90068884532267569981440010) (lf 864791188308672556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369477) (lf 134155384815672) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147507) (lf 8117513256112264724548) (lf 8121147507) (lf 8121147507)) (lf 878300893853155356)))) (node (node (node (node (lf 1138821) (lf 131948911886371) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 963875879145439276) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400518164) (lf 14764728412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66527500640313) (lf 9002956972751445442630) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 112710479126669) (lf 981902379597906006) (lf 112710479126669) (lf 112710479126669)) (node (lf 855786745484361882) (lf 7527109350565335220276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 972886377069330440) (lf 6241869853) (lf 6241869853)) (lf 17249018097)) (node (node (lf 1761431) (lf 8043708236831480463376) (lf 1761431) (lf 1761431)) (node (lf 118211393167559) (lf 7896107289032050409536) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 1062926485121990668) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 1564833) (lf 9150485866255372320796) (lf 1564833) (lf 1564833)) (node (lf 121509793849541) (lf 14965735432) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 9002893911361545863218) (lf 16040911023) (lf 16040911023)) (lf 3309929))) (node (node (node (lf 1155205) (lf 878304194132918326) (lf 1155205) (lf 1155205)) (node (lf 102816619602099) (lf 113255335444524) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777753) (lf 1062970471157170268) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 14496366680) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892722831) (lf 7526974222785304559632) (lf 13892722831) (lf 13892722831)) (node (lf 4362444829) (lf 7896107282434980642868) (lf 4362444829) (lf 4362444829)) (node (lf 123160135155916) (lf 1099008059235991560) (lf 123160135155916) (lf 123160135155916)) (lf 3178761)) (node (node (lf 3959660571) (lf 927827290380140572) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7748515297854340235284) (lf 66527500738633) (lf 66527500738633)) (lf 3424585)) (node (node (lf 6509830161) (lf 1116978477548601372) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 14965735462) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 1098987168514752568) (lf 16577896691) (lf 16577896691)) (lf 3424633))) (node (node (node (lf 1188989885118226438) (lf 900827140743299136) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 64324987412501) (lf 7379508373079091216430) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384969) (lf 1062926485121237000) (lf 14564384969) (lf 14564384969)) (node (lf 1056863) (lf 8707854113463434182744) (lf 1056863) (lf 1056863))) (node (node (lf 5570207763) (lf 6641611572038928285712) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705568800) (lf 9150666023434607001652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12986944728738600517664) (lf 8117369110137863028748) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293461)) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 14497161412) (lf 9150548940839411433544) (lf 14497161412) (lf 14497161412)) (node (lf 16846250155) (lf 9003001981259928535060) (lf 16846250155) (lf 16846250155)) (lf 3375445)) (node (node (lf 15302295684) (lf 1008901980485435436) (lf 15302295684) (lf 15302295684)) (node (lf 63227757748243) (lf 990896932791222314) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528305913909) (lf 134148204068920) (lf 66528305913909) (lf 66528305913909)) (lf 3473791))) (node (node (node (lf 13624500363) (lf 112163272949836) (lf 13624500363) (lf 13624500363)) (node (lf 104465887019158) (lf 900815588623450158) (lf 104465887019158) (lf 104465887019158)) (node (lf 138003407790235) (lf 1062947375842476040) (lf 138003407790235) (lf 138003407790235)) (lf 2023647)) (node (node (lf 10537312403) (lf 819734302656217104) (lf 10537312403) (lf 10537312403)) (node (lf 97926090784102505085681668) (lf 7527136375461634375738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 8707745985290935238668) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 990879889489084564) (lf 8855274910680699322396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634004080183119200394) (lf 8265123242996786741326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957302001868) (lf 16375513126) (lf 131957302001868) (lf 131957302001868)) (lf 3277149)) (node (node (lf 102266259726474) (lf 1008906378532012076) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672045651) (lf 14966882372) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 972885278631592004) (lf 7986667575) (lf 7986667575)) (lf 963877533110681628)))) (node (node (node (node (lf 1204359) (lf 878301994572759086) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 1116998268757737516) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 1826920) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554777) (lf 120959835799626) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 918813498284261508) (lf 1008926176385433690) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9224227823600260169882) (lf 7379562419573154644020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 14764703752) (lf 6510321741) (lf 6510321741)) (lf 17248952513)) (node (node (lf 14429642887) (lf 1080943082922999824) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 7600977398250670227520) (lf 118210990497927) (lf 118210990497927)) (node (lf 2007269) (lf 9932423188) (lf 2007269) (lf 2007269)) (lf 3547567)) (node (node (lf 1564827) (lf 8265060165114212745244) (lf 1564827) (lf 1564827)) (node (lf 121509793849485) (lf 778248) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856946281) (lf 129754318340146) (lf 62129856946281) (lf 62129856946281)) (lf 3375473))) (node (node (node (lf 1613957) (lf 963877534855512118) (lf 1613957) (lf 1613957)) (node (lf 133603213615283) (lf 123151745450028) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348809) (lf 1099008066416705644) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 129757136912476) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 783705503087034384) (lf 13892706439) (lf 13892706439)) (node (lf 434221) (lf 918833285667848244) (lf 434221) (lf 434221)) (node (lf 123160135041180) (lf 8707529812508821061644) (lf 123160135041180) (lf 123160135041180)) (lf 3326217)) (node (node (lf 6107389979) (lf 1008892084880769052) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745221) (lf 9150593972437638709312) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 9002893894868871446548) (lf 7315742795) (lf 7315742795)) (lf 3260747)) (node (node (lf 12953329821) (lf 8265123215508996046876) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339945998) (lf 1826854) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 14496235576) (lf 16577880275) (lf 16577880275)) (lf 3539321))) (node (node (node (lf 2885787659) (lf 963877535526600768) (lf 2885787659) (lf 2885787659)) (node (lf 7852171285) (lf 8855247898978539700270) (lf 7852171285) (lf 7852171285)) (node (lf 16711950553) (lf 945837291111350280) (lf 16711950553) (lf 16711950553)) (node (lf 909407) (lf 1098999263142936668) (lf 909407) (lf 909407))) (node (node (lf 10403094675) (lf 6862999522521609830416) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 909804095509299212) (lf 141302345474265) (lf 141302345474265)) (lf 3359007)) (node (node (lf 6241361941) (lf 8264952078723155656732) (lf 6241361941) (lf 6241361941)) (node (lf 99739700883462732043010058) (lf 963882476215369804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 120952453529638) (lf 7584194637) (lf 7584194637)) (lf 3359063)) (node (node (lf 10847144907794593103878) (lf 837768490630152236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 1004410480989077554) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320629) (lf 111063828348996) (lf 136905641320629) (lf 136905641320629)) (lf 13086916643))) (node (node (node (lf 15944059559941) (lf 1080976073842098252) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558581) (lf 1008901980485746734) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 115454224302088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445859000902036996286)) (node (node (lf 12147990677) (lf 9150422809263519252496) (lf 12147990677) (lf 12147990677)) (node (lf 112713432342661) (lf 8265006138411358617658) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 111060070252556) (lf 1892547) (lf 1892547)) (lf 3162419)) (node (node (lf 270363) (lf 7600923335263932383260) (lf 270363) (lf 270363)) (node (lf 51132458688581) (lf 1008923970718318676) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 107763548586026) (lf 7584211023) (lf 7584211023)) (lf 3440993)) (node (node (lf 1053944579064422538) (lf 900822184887795756) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158293) (lf 1099000917779185732) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 8707854102468317904964) (lf 16712130743) (lf 16712130743)) (lf 107214866432044))))) (node (node (node (node (node (lf 90117) (lf 13086916652) (lf 90117) (lf 90117)) (node (lf 1351139264859291660) (lf 1008908577555300396) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933972254741) (lf 1004421477716131914) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 111063962566726) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017446539126980612) (lf 1080977173353726030) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1405189058262908980) (lf 7084369478396991160372) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321755) (lf 13153894408) (lf 6510321755) (lf 6510321755)) (lf 1056833)) (node (node (lf 3691175955) (lf 8855301925681393827856) (lf 3691175955) (lf 3691175955)) (node (lf 1026932878448541828) (lf 918836584202731578) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 221199) (lf 9150449837458353291292) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 1117015860944044116) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194347) (lf 129753781469226) (lf 16175194347) (lf 16175194347)) (lf 3162467))) (node (node (node (lf 1089541) (lf 107214061338670) (lf 1089541) (lf 1089541)) (node (lf 1974417) (lf 1008916274136809516) (lf 1974417) (lf 1974417)) (node (lf 135804116164807) (lf 16375513183) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200461528) (lf 9003002010946742485066) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1140973579) (lf 1117024662070427760) (lf 1140973579) (lf 1140973579)) (node (lf 3959857197) (lf 8043645206227906461748) (lf 3959857197) (lf 3959857197)) (node (lf 6241820701) (lf 1062964968028782600) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 118757994446996) (lf 783712100156801052) (lf 118757994446996) (lf 118757994446996)) (node (lf 7896134315035445444742) (lf 9150503900445091135552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 7748434233061047418900) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 1564815) (lf 8043708243428550230044) (lf 1564815) (lf 1564815)) (node (lf 130306960629901) (lf 134155384815624) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194349) (lf 13153894456) (lf 16175194349) (lf 16175194349)) (lf 3506545))) (node (node (node (lf 13355835527) (lf 918841538850160698) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376486105234) (lf 1117010363385823276) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 66526426865737) (lf 882782497342062600) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056877) (lf 8117540285406610391122) (lf 1056877) (lf 1056877))) (node (node (lf 1224988445433233416) (lf 900799095143497744) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516151) (lf 1008905279020630068) (lf 516151) (lf 516151)) (node (lf 778319) (lf 1062926485121449996) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 14698127515) (lf 7084333436405832597532) (lf 14698127515) (lf 14698127515)) (node (lf 12101532535098123517960) (lf 9150503904843137646664) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 15100813457) (lf 819750793317302316) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 1004410480452206634) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 990907372917112888) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 109964249694280) (lf 10403029131) (lf 10403029131)) (node (lf 134152566751380) (lf 8264979110216524578862) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357961290) (lf 11408850952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105567)) (node (node (lf 12013756563) (lf 7896017190651223769104) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 1008906378532257846) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909216) (lf 1062926485121597452) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227943)) (node (node (lf 121506572230797) (lf 8855256896282189807644) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206509478091) (lf 8265105227498765598796) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057873101) (lf 107759119400998) (lf 132507057873101) (lf 132507057873101)) (lf 3178841)) (node (node (lf 58827831894059) (lf 1008905279020367916) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 778296) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 134706416615604) (lf 129755526299716) (lf 134706416615604) (lf 134706416615604)) (lf 85764860043292)))) (node (node (node (node (lf 155655) (lf 123151745122339) (lf 155655) (lf 155655)) (node (lf 11142328850567594819598) (lf 918839882200645676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 14966997074) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 13288407110) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 112710479093899) (lf 123158389325908) (lf 112710479093899) (lf 112710479093899)) (node (lf 94905178124557991190806554) (lf 8855256909476329340980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294557) (lf 1062957271447273480) (lf 51133398294557) (lf 51133398294557)) (lf 8657969249)) (node (node (lf 1237139) (lf 9150485859658302554128) (lf 1237139) (lf 1237139)) (node (lf 98530627489893313900199942) (lf 7527172407557188288576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 9002983962463372509196) (lf 7852630117) (lf 7852630117)) (lf 3326265)) (node (node (lf 1319067) (lf 8043681221830785957916) (lf 1319067) (lf 1319067)) (node (lf 59929625468941) (lf 9150666047623862812768) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 107764085456946) (lf 16040943823) (lf 16040943823)) (lf 3342691))) (node (node (node (lf 4630618117) (lf 918841538447507508) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 981896874993221676) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571222) (lf 1099000918718709842) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 129756465823826) (lf 1007707) (lf 1007707))) (node (node (lf 5301985295) (lf 6862891436130552741904) (lf 5301985295) (lf 5301985295)) (node (lf 483357) (lf 7527172400960118521908) (lf 483357) (lf 483357)) (node (lf 123709890977949) (lf 1098999263142838280) (lf 123709890977949) (lf 123709890977949)) (lf 3293443)) (node (node (lf 14496825492) (lf 864776894657429532) (lf 14496825492) (lf 14496825492)) (node (lf 1646665) (lf 1008911876090396736) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 945837291111645204) (lf 66528037642343) (lf 66528037642343)) (lf 3227975)) (node (node (lf 4362346525) (lf 981870486714220572) (lf 4362346525) (lf 4362346525)) (node (lf 1062970472097464460) (lf 14966489108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679251) (lf 1062957271447273528) (lf 7852679251) (lf 7852679251)) (lf 3342709))) (node (node (node (lf 40133315338245) (lf 1008913531397734458) (lf 40133315338245) (lf 40133315338245)) (node (lf 64325255864371) (lf 1117015860944044076) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709622509769) (lf 972854491231649800) (lf 123709622509769) (lf 123709622509769)) (node (lf 893021) (lf 9003002015344788996178) (lf 893021) (lf 893021))) (node (node (lf 9731956877) (lf 1008885487811002384) (lf 9731956877) (lf 9731956877)) (node (lf 1564855) (lf 8855401024664405458996) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 765688909446594572) (lf 1827023) (lf 1827023)) (lf 3178773)) (node (node (lf 14698111115) (lf 8264925057125391384604) (lf 14698111115) (lf 14698111115)) (node (lf 13490503876) (lf 1008916274136907848) (lf 13490503876) (lf 13490503876)) (node (lf 16040943819) (lf 945837292588253204) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 417827) (lf 918829986595848236) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 14966669354) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131109) (lf 1062970465587003448) (lf 8121131109) (lf 8121131109)) (lf 3383707))) (node (node (node (lf 13624270987) (lf 1080973874818842696) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 7527136368864564609070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 11945787400) (lf 138003542139091) (lf 138003542139091)) (lf 2056415)) (node (node (lf 1220629) (lf 9150395787665754980368) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 9150593966940080570422) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 7969876222341210996748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 121506572181645) (lf 837755298235498524) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206509461643) (lf 9150666036628746534988) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080994218402152652) (lf 14764703782) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3391835)) (node (node (lf 102816082649227) (lf 900819985864507436) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610195) (lf 1004413780731969604) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 945863680867319876) (lf 8121147479) (lf 8121147479)) (lf 878307490923020316)))) (node (node (node (node (lf 1204357) (lf 131948912074796) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 981890277923356716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 14967079004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943320) (lf 972886378143219782) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 112710479093893) (lf 1008923977362178134) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126004372998078634) (lf 837768492375031860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555767885) (lf 13556596744) (lf 53332555767885) (lf 53332555767885)) (lf 17249018081)) (node (node (lf 12282159251) (lf 8265069165716397735952) (lf 12282159251) (lf 12282159251)) (node (lf 127007486189767) (lf 8265042170506912530496) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 1098955282677825548) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 1826977) (lf 918820091528314908) (lf 1826977) (lf 1826977)) (node (lf 130305886871749) (lf 122608700391432) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040714415) (lf 891810589734125618) (lf 16040714415) (lf 16040714415)) (lf 3342697))) (node (node (node (lf 13221601413) (lf 878307492667850806) (lf 13221601413) (lf 13221601413)) (node (lf 100617462112403) (lf 1080977167783411756) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348821) (lf 1062972122370768988) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315707) (lf 129756868477016) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 702640712344371216) (lf 11745222795) (lf 11745222795)) (node (lf 532525) (lf 8265042163909842763828) (lf 532525) (lf 532525)) (node (lf 1008927827197264028) (lf 7231790286609372577804) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3211529)) (node (node (lf 6107144219) (lf 85767544471580) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745223) (lf 9150548936441364922432) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 7969876226739257507860) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 6510092321) (lf 8043744272225569259548) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 122608700391462) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 13556596792) (lf 16846332147) (lf 16846332147)) (lf 3449251))) (node (node (node (lf 1188989885118226436) (lf 918841539252813888) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3825639445) (lf 7527082325669036064814) (lf 3825639445) (lf 3825639445)) (node (lf 16711885015) (lf 1098955282677071880) (lf 16711885015) (lf 16711885015)) (node (lf 1007735) (lf 9003002018643323879512) (lf 1007735) (lf 1007735))) (node (node (lf 5570256915) (lf 6862972500923845558288) (lf 5570256915) (lf 5570256915)) (node (lf 140750441922720) (lf 7379562420672666271798) (lf 140750441922720) (lf 140750441922720)) (node (lf 106390194929471084095537184) (lf 801717706465624076) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326229)) (node (node (lf 1946378253) (lf 7084360458003596869660) (lf 1946378253) (lf 1946378253)) (node (lf 1663051) (lf 8265123239698251857992) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1098959680724336660) (lf 15772246187) (lf 15772246187)) (lf 3391829)) (node (node (lf 30239724199943) (lf 1080959575597105196) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020456222141603906) (lf 1004423674591936554) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852564565) (lf 1099008059235991608) (lf 7852564565) (lf 7852564565)) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 963882483530252364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252682399922) (lf 918829987132964910) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956933029675210) (lf 1098976173398310920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023615)) (node (node (lf 12147925139) (lf 7896026197850478526480) (lf 12147925139) (lf 12147925139)) (node (lf 97926681079912863791333380) (lf 7600923351756606799930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9002893890470824935436) (lf 1876163) (lf 1876163)) (lf 3457327)) (node (node (lf 990879889489084556) (lf 9150422815860589019164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8634058123378647646346) (lf 8855419053356566134862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 1098993765584617510) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 128655344124075) (lf 1080963973643681836) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995624981) (lf 1004418178778546244) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 8707836088069808390212) (lf 16712130803) (lf 16712130803)) (lf 1116999920441557020)))) (node (node (node (node (lf 1204363) (lf 878304193596047406) (lf 1204363) (lf 1204363)) (node (lf 12953444497) (lf 918844280247222316) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748167) (lf 15838576735) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 13556842570) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 918820095555379338) (lf 1080983770423492698) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4362559541) (lf 7527136372163099492404) (lf 4362559541) (lf 4362559541)) (node (lf 53332555702301) (lf 851976) (lf 53332555702301) (lf 53332555702301)) (lf 17248821441)) (node (node (lf 14429905047) (lf 1116971880478834704) (lf 14429905047) (lf 14429905047)) (node (lf 127007083520135) (lf 918839882737614912) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876165) (lf 945837291111497748) (lf 1876165) (lf 1876165)) (lf 3178821)) (node (node (lf 1826971) (lf 8855355975473992138780) (lf 1826971) (lf 1826971)) (node (lf 130305886871693) (lf 1826824) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662171752) (lf 134152364916786) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408241))) (node (node (node (lf 1105927) (lf 981891933365026870) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 131948912214060) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 76968364179464) (lf 66526963769431) (lf 66526963769431)) (node (lf 1130536563082215610) (lf 134155183489116) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 13892968591) (lf 810727101253910544) (lf 13892968591) (lf 13892968591)) (node (lf 434205) (lf 8265060178308352278580) (lf 434205) (lf 434205)) (node (lf 1826911) (lf 882782497342275596) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 85232590957988797898440714) (lf 1080949679992438812) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 48933166948361) (lf 9150666030031676768320) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 111060607123476) (lf 7315742763) (lf 7315742763)) (lf 3293515)) (node (node (lf 15100813469) (lf 8855446047466539712540) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 122609640030246) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 14764703800) (lf 16577880243) (lf 16577880243)) (lf 3187075))) (node (node (node (lf 5033271307) (lf 981891934036115520) (lf 5033271307) (lf 5033271307)) (node (lf 12148170901) (lf 9150395804158429397038) (lf 12148170901) (lf 12148170901)) (node (lf 16711885001) (lf 1098959680723648520) (lf 16711885001) (lf 16711885001)) (node (lf 115457138689183988937637950) (lf 9003074078436385194076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 8855301946572114755638) (lf 614467) (lf 614467)) (node (lf 123709890961569) (lf 9395699724) (lf 123709890961569) (lf 123709890961569)) (lf 3440927)) (node (node (lf 6241361933) (lf 8855247889082935050268) (lf 6241361933) (lf 6241361933)) (node (lf 99740291179273090748661770) (lf 981896874993287244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194605) (lf 134148203675686) (lf 7584194605) (lf 7584194605)) (lf 3408215)) (node (node (lf 10847144912192639614982) (lf 864790088797028396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410953375891) (lf 11946156082) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205941) (lf 115461874925636) (lf 136905641205941) (lf 136905641205941)) (lf 107212047745040))) (node (node (node (lf 24740957921293) (lf 1117004870861127756) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279136309) (lf 1080959575597416494) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 120952453529608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105473)) (node (node (lf 12147925125) (lf 7379562399781945344016) (lf 12147925125) (lf 12147925125)) (node (lf 1026932878649893058) (lf 8855301948771138011194) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990891) (lf 115458116829196) (lf 1990891) (lf 1990891)) (lf 3195187)) (node (node (lf 270359) (lf 864776895999770652) (lf 270359) (lf 270359)) (node (lf 59928551710789) (lf 1117010363385823316) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 9002893906963499352106) (lf 7584210991) (lf 7584210991)) (lf 3473761)) (node (node (lf 3020251149) (lf 918836583665713196) (lf 3020251149) (lf 3020251149)) (node (lf 51133264076869) (lf 13288333382) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 9003002007648207601732) (lf 16577880279) (lf 16577880279)) (lf 107215269134380))))) (node (node (node (node (node (lf 155653) (lf 117660831105068) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 1080966172666970156) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 1099000918181838922) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 115462009143366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017453136196747268) (lf 1117005970372755534) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1405189058732695604) (lf 7379517383576880857140) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 53332555816989) (lf 945863679390810120) (lf 53332555816989) (lf 53332555816989)) (lf 8658034801)) (node (node (lf 5838659603) (lf 9150449830861283524624) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 1080966172667183162) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 188431) (lf 7527172387765978988572) (lf 188431) (lf 188431)) (node (lf 59929625468997) (lf 1117024657037197396) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 9003001993354556440618) (lf 16175194343) (lf 16175194343)) (lf 3195235))) (node (node (node (lf 872488965) (lf 1008913530592428078) (lf 872488965) (lf 872488965)) (node (lf 16174817425) (lf 1080973869248479276) (lf 16174817425) (lf 16174817425)) (node (lf 135804116066455) (lf 16376389748) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 118761349382226) (lf 2056315) (lf 2056315))) (node (node (lf 1140973575) (lf 702640709660016656) (lf 1140973575) (lf 1140973575)) (node (lf 483381) (lf 8265006135112823734324) (lf 483381) (lf 483381)) (node (lf 6241755165) (lf 1098993765584617480) (lf 6241755165) (lf 6241755165)) (lf 3219847)) (node (node (lf 118757994446996) (lf 810733698323677212) (lf 118757994446996) (lf 118757994446996)) (node (lf 8486430125394151096454) (lf 927847081992372288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 9002812830075578630164) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 8191210140627507527822) (lf 8265069172313467502620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062970472097464516) (lf 9396019212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248952557) (lf 945863679390810168) (lf 17248952557) (lf 17248952557)) (lf 3539313))) (node (node (node (lf 13355901063) (lf 927848738104918074) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376620322962) (lf 1008926169741606956) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769417) (lf 891789696731021320) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852630109) (lf 9002984000946279481426) (lf 7852630109) (lf 7852630109))) (node (node (lf 1224996691971784716) (lf 79170474704912) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516143) (lf 1080962874132299828) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 1098955282677284876) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 12550627475) (lf 7379481341585722294300) (lf 12550627475) (lf 12550627475)) (node (lf 119310502125765) (lf 9150512912042392404040) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 134150351650836) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 15101075617) (lf 837765192095219756) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998018190) (lf 1004411579963850794) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 1098993765584617528) (lf 2007157) (lf 2007157)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 963880284506996808) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 8855274920576303972398) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1098971775351734280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105535)) (node (node (lf 14161240211) (lf 8043591143241168617488) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 1080963973643927606) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 1098955282677432332) (lf 942181) (lf 942181)) (lf 3309863)) (node (node (lf 88521223348365) (lf 7084387479601361141788) (lf 88521223348365) (lf 88521223348365)) (node (lf 113813212455051) (lf 9150548943038434689100) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057823949) (lf 1062957271447273510) (lf 132507057823949) (lf 132507057823949)) (lf 3211609)) (node (node (lf 90068884478223274941366282) (lf 1080962874132037676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 1826872) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885383860) (lf 134153572876356) (lf 136355885383860) (lf 136355885383860)) (lf 85766403620892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745310764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 927847081589604396) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 14496292952) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 129755660517446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321394720901) (lf 131954482479188) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816351084699) (lf 7084387492795500675124) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 1098986069003108360) (lf 6241869901) (lf 6241869901)) (lf 8657969217)) (node (node (lf 1237127) (lf 918813494458548240) (lf 1237127) (lf 1237127)) (node (lf 98531217785703672605851654) (lf 7600959383852160712768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 990868890815528972) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 1319063) (lf 8265042150715703230492) (lf 1319063) (lf 1319063)) (node (lf 12249124504285601153036) (lf 122606955347976) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 882803390479368242) (lf 16040943791) (lf 16040943791)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 107214463991860) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 1080976068271767596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 1099000919121363032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 134154512400466) (lf 1007675) (lf 1007675))) (node (node (lf 9731956875) (lf 7084252365015470014480) (lf 9731956875) (lf 9731956875)) (node (lf 4362510381) (lf 7600959377255090946100) (lf 4362510381) (lf 4362510381)) (node (lf 121510733389981) (lf 129749620686856) (lf 121510733389981) (lf 121510733389981)) (lf 3318163)) (node (node (lf 1269787) (lf 900805692213264412) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 1080969471202066496) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 1098959680723943444) (lf 66527500755017) (lf 66527500755017)) (lf 3293511)) (node (node (lf 6509830173) (lf 1008892084881096732) (lf 6509830173) (lf 6509830173)) (node (lf 8707854107422429315212) (lf 1004423673115541524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 1098986069003108408) (lf 7852679219) (lf 7852679219)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 1080971125435793466) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187605) (lf 1117024657037197356) (lf 3557187605) (lf 3557187605)) (node (lf 15101272279) (lf 990868890009567240) (lf 15101272279) (lf 15101272279)) (node (lf 14020102023849557459036) (lf 1098993765584797778) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 87970662170764) (lf 1080943082922672144) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564847) (lf 8855446060660679245876) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 7231925394598193938444) (lf 1843297) (lf 1843297)) (lf 3195157)) (node (node (lf 14698373275) (lf 8855220867485170778140) (lf 14698373275) (lf 14698373275)) (node (lf 118760746303684) (lf 1117002666804412488) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943787) (lf 9002956945263654748180) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 1482885) (lf 95663149137964) (lf 1482885) (lf 1482885)) (node (lf 63227757764691) (lf 945860936517435434) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121131093) (lf 1098999263142838328) (lf 8121131093) (lf 8121131093)) (lf 3408255))) (node (node (node (lf 11476885643) (lf 1117002671837872200) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 864786791604420654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 945853783786012680) (lf 138003542139083) (lf 138003542139083)) (lf 2056383)) (node (node (lf 10182836931262867980292) (lf 7084369458605781860368) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 46734412128261) (lf 9150666024534118629430) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 8117450174931155845132) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 720662262378037388) (lf 7896044218846057807900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478226456770) (lf 981897974504915022) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131957302051020) (lf 852006) (lf 131957302051020) (lf 131957302051020)) (lf 3490139)) (node (node (lf 129205167055019) (lf 927841584031383596) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369429) (lf 13154902084) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 9002956971651933814852) (lf 8121147447) (lf 8121147447)) (lf 900827138327379996)))) (node (node (node (node (lf 1597573) (lf 131954482479148) (lf 1597573) (lf 1597573)) (node (lf 1581231) (lf 1008911876090232876) (lf 1581231) (lf 1581231)) (node (lf 103366625961301253300994070) (lf 1564776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950812216) (lf 9003002008747719229510) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 702640716170477700) (lf 1080981571400237142) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1126004372998078618) (lf 8043618184630142189620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 14093533192) (lf 6510321749) (lf 6510321749)) (lf 17249018049)) (node (node (lf 14429642899) (lf 981863889644453904) (lf 14429642899) (lf 14429642899)) (node (lf 113812943986823) (lf 8855337980866691924032) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941733) (lf 9003074034455920082956) (lf 1941733) (lf 1941733)) (lf 3506497)) (node (node (lf 1269911) (lf 7896125283639350624284) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 122608834625544) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 120958225186866) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397))) (node (node (node (lf 1220741) (lf 918841538581725238) (lf 1220741) (lf 1220741)) (node (lf 133602945179827) (lf 1117005965339246636) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106603593) (lf 1099000919389798492) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846250203) (lf 134154915053656) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 8264843985735028801552) (lf 13892706443) (lf 13892706443)) (node (lf 532509) (lf 8855337974269622157364) (lf 532509) (lf 532509)) (node (lf 123160135155868) (lf 81373255860236) (lf 123160135155868) (lf 123160135155868)) (lf 3227913)) (node (node (lf 3959644179) (lf 963856087935975452) (lf 3959644179) (lf 3959644179)) (node (lf 48933166964745) (lf 8265123235300205346880) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 8117450179329202356244) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195211)) (node (node (lf 1319069) (lf 8265105201110486532124) (lf 1319069) (lf 1319069)) (node (lf 61028197556239) (lf 1564710) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 990902974870536248) (lf 16443662547) (lf 16443662547)) (lf 3473785))) (node (node (node (lf 1138699) (lf 927848738507571264) (lf 1138699) (lf 1138699)) (node (lf 7852204085) (lf 810743596075876398) (lf 7852204085) (lf 7852204085)) (node (lf 136904298930377) (lf 882786895388639240) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007727) (lf 1062968266563846232) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 783705505637187600) (lf 5570453523) (lf 5570453523)) (node (lf 1597507) (lf 7527136373262611120182) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695200) (lf 8707664920497642422284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244315)) (node (node (lf 1946329101) (lf 7379508363183486566428) (lf 1946329101) (lf 1946329101)) (node (lf 50033081294923) (lf 9150593976835685220424) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 11408850982) (lf 1941613) (lf 1941613)) (lf 3424597)) (node (node (lf 56628540203047) (lf 1116988373152940076) (lf 56628540203047) (lf 56628540203047)) (node (lf 102157552558725185994768402) (lf 1062954526829281322) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852433461) (lf 108864805060676) (lf 7852433461) (lf 7852433461)) (lf 3539327))) (node (node (node (lf 1155085) (lf 981896882039767116) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 963865983540953134) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 107756703383560) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958111)) (node (node (lf 99516339626131) (lf 9150404794865009737744) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681115941660810297348) (lf 864793388674187322) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 108861046964236) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 990878240020267148) (lf 7379562406379015110684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634058124478159274122) (lf 8855446074954330406990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 1062968266563715110) (lf 7584211051) (lf 7584211051)) (lf 3375457)) (node (node (lf 128654538793098) (lf 1116992771199516716) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327135158341) (lf 1004421477313478724) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 9002983993249698086980) (lf 16712130791) (lf 16712130791)) (lf 107214463729708)))) (node (node (node (node (lf 1597579) (lf 878307492130979886) (lf 1597579) (lf 1597579)) (node (lf 16174817455) (lf 109956800512044) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748119) (lf 15839518828) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754200477940) (lf 129755928952906) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 918820095354028164) (lf 1117012567442522202) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362559533) (lf 7600923348458071916596) (lf 4362559533) (lf 4362559533)) (node (lf 6510321693) (lf 15838576648) (lf 6510321693) (lf 6510321693)) (lf 1157561459784024256)) (node (node (lf 14563860629) (lf 8265123208911926280208) (lf 14563860629) (lf 14563860629)) (node (lf 127008023109831) (lf 7896125303430559924288) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1098959680723795988) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 1237135) (lf 9150503880653881835548) (lf 1237135) (lf 1237135)) (node (lf 130306960629957) (lf 122610311200776) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657395039200723052) (lf 9002956961756329164850) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3441009))) (node (node (node (lf 2617319431) (lf 1008913531129298998) (lf 2617319431) (lf 2617319431)) (node (lf 837769598330101906) (lf 136347495596076) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 66526426882121) (lf 765688905285599240) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255283293) (lf 15838576744) (lf 8255283293) (lf 8255283293))) (node (node (lf 7600842263877932630150) (lf 819734300642869264) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 368669) (lf 8855355988668131672116) (lf 368669) (lf 368669)) (node (lf 794719) (lf 9395552268) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 10537361555) (lf 1116978477548273692) (lf 10537361555) (lf 10537361555)) (node (lf 57729259970569) (lf 918844280784126024) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 115458653700116) (lf 7449960523) (lf 7449960523)) (lf 3391821)) (node (node (lf 1319057) (lf 9150593952646429409308) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 122610311200806) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 852024) (lf 16846315731) (lf 16846315731)) (lf 3219847))) (node (node (node (lf 2885902347) (lf 1008913531800387648) (lf 2885902347) (lf 2885902347)) (node (lf 16443154611) (lf 819750795330633774) (lf 16443154611) (lf 16443154611)) (node (lf 1117015867454570696) (lf 311304) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105595) (lf 1099008059235991656) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 7379508356586416799760) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 7527172402059630149686) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 972854491232010252) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522847)) (node (node (lf 85837127537679366701088780) (lf 9150395794262824747036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 1008918473160163404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722466349) (lf 891820483057057830) (lf 62129722466349) (lf 62129722466349)) (lf 3424599)) (node (node (lf 1400875) (lf 900818886352863276) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 1099000916571226162) (lf 133605092909203) (lf 133605092909203)) (node (lf 136355885498596) (lf 118760409858116) (lf 136355885498596) (lf 136355885498596)) (lf 878307490117713936))) (node (node (node (lf 42333143965709) (lf 113262784577614) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023607) (lf 1116988373153251374) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 129749620293640) (lf 1810525) (lf 1810525)) (lf 1056889)) (node (node (lf 99516339626117) (lf 7527136352371890192400) (lf 99516339626117) (lf 99516339626117)) (node (lf 918844288368394372) (lf 9150449853951027707962) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925315) (lf 118756651761676) (lf 1925315) (lf 1925315)) (lf 3227955)) (node (node (lf 270351) (lf 7896071240443822080028) (lf 270351) (lf 270351)) (node (lf 42336231399437) (lf 1008926169741606996) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960527) (lf 108863060230186) (lf 7449960527) (lf 7449960527)) (lf 3490145)) (node (node (lf 7315234859) (lf 927843783054671916) (lf 7315234859) (lf 7315234859)) (node (lf 64327672078421) (lf 13556768842) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 1062957271447568452) (lf 16577880247) (lf 16577880247)) (lf 112155286855724))))) (node (node (node (node (node (lf 286725) (lf 119852807774252) (lf 286725) (lf 286725)) (node (lf 11142328850567594852390) (lf 1116994970222805036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 14094426194) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 118760544075846) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720907) (lf 117660831105108) (lf 86321394720907) (lf 86321394720907)) (node (lf 1531963) (lf 819754093865517108) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 972885277557686280) (lf 51133398294605) (lf 51133398294605)) (lf 8658034785)) (node (node (lf 5838659591) (lf 7527172381168909221904) (lf 5838659591) (lf 5838659591)) (node (lf 47834058006599) (lf 1116994970223018042) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 972854492306014220) (lf 7852597349) (lf 7852597349)) (lf 3506487)) (node (node (lf 778255) (lf 7600959364060951412764) (lf 778255) (lf 778255)) (node (lf 51132458639373) (lf 8265123247394833252438) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 11945836594) (lf 16175194319) (lf 16175194319)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 1080971124630487086) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660560) (lf 1117002666804314156) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571270) (lf 1004421478253002834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007731) (lf 120960372670546) (lf 1007731) (lf 1007731))) (node (node (lf 3154255887) (lf 6420169578360718196752) (lf 3154255887) (lf 3154255887)) (node (lf 3959791645) (lf 8855301945472603127860) (lf 3959791645) (lf 3959791645)) (node (lf 105180088500219139439820828) (lf 118754235842568) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3227907)) (node (node (lf 14496743572) (lf 819740897712635932) (lf 14496743572) (lf 14496743572)) (node (lf 8486466154191170060422) (lf 8265069192104676802624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 882786895388934164) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 1318945) (lf 9150512887853136592924) (lf 1318945) (lf 1318945)) (node (lf 990904631520952460) (lf 14966423564) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663541484) (lf 990899676335603768) (lf 140753663541484) (lf 140753663541484)) (lf 3277173))) (node (node (node (lf 108861718642823) (lf 107214866645050) (lf 108861718642823) (lf 108861718642823)) (node (lf 1482805) (lf 1080983764853276716) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584173128) (lf 9395339272) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 958573) (lf 990907373722501202) (lf 958573) (lf 958573))) (node (node (lf 1224996691971784712) (lf 963849490866208784) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581247) (lf 1116991671688134708) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 7231889365801174908940) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 14698111123) (lf 7527055294175667142684) (lf 14698111123) (lf 14698111123)) (node (lf 118760746303684) (lf 963880277192114248) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 7969939277134040809492) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 319523) (lf 864786790262095916) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 1004413778987139114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131123) (lf 990910671452045368) (lf 8121131123) (lf 8121131123)) (lf 3506557))) (node (node (node (lf 13624254603) (lf 981894683016511560) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 9150422825756193669166) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 882803388063301640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056439)) (node (node (lf 14161436819) (lf 8264952072126085890064) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 1116992771199762486) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 7305793435686459179020) (lf 942183) (lf 942183)) (lf 3162411)) (node (node (lf 121506840682645) (lf 7379535384781250838556) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 8265123241897275113548) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152652) (lf 1098986069003108390) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277145)) (node (node (lf 90068884532266470469812234) (lf 1116991671687872556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076883) (lf 122609640030264) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 7969939303522319876164) (lf 2023543) (lf 2023543)) (lf 107212853051420)))) (node (node (node (node (lf 1106053) (lf 123158389325868) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 105558753935404) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 14765514844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305946681) (lf 134153707094086) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 112709673787525) (lf 136352529055828) (lf 112709673787525) (lf 112709673787525)) (node (lf 138001260109995) (lf 7379535397975390371892) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 13288128520) (lf 51133398229021) (lf 51133398229021)) (lf 8657838145)) (node (node (lf 1499287) (lf 9150503874056812068880) (lf 1499287) (lf 1499287)) (node (lf 98531217821732469624815622) (lf 900825484228100160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9003001976861882023948) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 1319055) (lf 8855337961075482624028) (lf 1319055) (lf 1319055)) (node (lf 12249124504285601103884) (lf 12818251784) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 8707746006181656166450) (lf 16040911055) (lf 16040911055)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 1008913530995081268) (lf 10000375941) (lf 10000375941)) (node (lf 92487031319405306755432466) (lf 1117004865827602476) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 120959097700444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 120960775323736) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 7379400270195359711248) (lf 9731956871) (lf 9731956871)) (node (lf 532533) (lf 900818887158333492) (lf 532533) (lf 532533)) (node (lf 123709890863261) (lf 134148204068872) (lf 123709890863261) (lf 123709890863261)) (lf 3350935)) (node (node (lf 1946378259) (lf 918820090991181852) (lf 1946378259) (lf 1946378259)) (node (lf 57729259987013) (lf 1116998268757901376) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 107762072190996) (lf 66528037642341) (lf 66528037642341)) (lf 3375433)) (node (node (lf 4362346513) (lf 1080949679992766492) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472097415308) (lf 1062972117538930708) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7718199347) (lf 13288128568) (lf 7718199347) (lf 7718199347)) (lf 3375481))) (node (node (node (lf 1188989884648439812) (lf 1116999922454822970) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7852171315) (lf 7084360467899201519662) (lf 7852171315) (lf 7852171315)) (node (lf 136903762043081) (lf 76972793364488) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056879) (lf 990910672257384536) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 1116971880478507024) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 9150593965840568942644) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695256) (lf 97865930522636) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3227925)) (node (node (lf 8043618171440365453450) (lf 9150368772665060474908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14497161414) (lf 8265105225299742343240) (lf 14497161414) (lf 14497161414)) (node (lf 16846250187) (lf 9002983966861419020308) (lf 16846250187) (lf 16846250187)) (lf 3293523)) (node (node (lf 1876149) (lf 963865983540641836) (lf 1876149) (lf 1876149)) (node (lf 47834460741651) (lf 1004418177033715754) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121131061) (lf 129749620686904) (lf 8121131061) (lf 8121131061)) (lf 3441023))) (node (node (node (lf 13624369291) (lf 927853686511222860) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418967) (lf 8265006131814288850990) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733373595) (lf 97863514603528) (lf 121510733373595) (lf 121510733373595)) (lf 2023663)) (node (node (lf 10182981059645083369476) (lf 7379517363785671557136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681115943860034904130) (lf 7379562422871689527354) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 882782499758440460) (lf 1925349) (lf 1925349)) (lf 3391789)) (node (node (lf 8117288054694580748428) (lf 8264979100320919928860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8043708269824413548682) (lf 1117005965339295822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307833233612) (lf 15838576678) (lf 130307833233612) (lf 130307833233612)) (lf 3244381)) (node (node (lf 129204361715851) (lf 100061195714604) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995625029) (lf 13154115652) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896951) (lf 8117540277710028996676) (lf 7986896951) (lf 7986896951)) (lf 107212853379100)))) (node (node (node (node (lf 1138823) (lf 136352529055788) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 1080969471201902636) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 852063) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 115462277578826) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7526974222789667537028) (lf 1117010368419266646) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1126004372998013082) (lf 8264979113515059462196) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555767837) (lf 14496235528) (lf 53332555767837) (lf 53332555767837)) (lf 17248952545)) (node (node (lf 12282159239) (lf 1008885487811330064) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 9150485886046581620800) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 882786895388786708) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 1269903) (lf 8043699236229295472668) (lf 1269903) (lf 1269903)) (node (lf 130306960629963) (lf 1564680) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974385) (lf 11946229810) (lf 1974385) (lf 1974385)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 107214598209590) (lf 13221666949) (lf 13221666949)) (node (lf 102816485367955) (lf 117653516222508) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882133) (lf 1099008064269221996) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 14764802140) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 9150287701274697891856) (lf 11745222791) (lf 11745222791)) (node (lf 3557138461) (lf 7600977391653600460852) (lf 3557138461) (lf 3557138461)) (node (lf 121510666272924) (lf 666609717644263436) (lf 121510666272924) (lf 121510666272924)) (lf 3293449)) (node (node (lf 6107127827) (lf 981870486713892892) (lf 6107127827) (lf 6107127827)) (node (lf 57729259986953) (lf 8855446067257749012544) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 882786897804951572) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244363)) (node (node (lf 10805813393) (lf 9150548916650155622428) (lf 10805813393) (lf 10805813393)) (node (lf 12322848423038629232654) (lf 778278) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662515) (lf 1062960569982206008) (lf 16443662515) (lf 16443662515)) (lf 3506553))) (node (node (node (lf 1812045835) (lf 107215269298240) (lf 1812045835) (lf 1812045835)) (node (lf 64325255864341) (lf 8264952088618760306734) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 9932275720) (lf 15101272265) (lf 15101272265)) (node (lf 974959) (lf 9003074076237361938520) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 6715425569931664982032) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 864791189650931766) (lf 565315) (lf 565315)) (node (lf 12987084341976450662432) (lf 882782497342423052) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3391773)) (node (node (lf 51129237020685) (lf 810733700471226396) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385855918146) (lf 9150666034429723279432) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584194667) (lf 458790) (lf 7584194667) (lf 7584194667)) (lf 3490133)) (node (node (lf 10846928735012479320070) (lf 819754091852234796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438002440724053245970) (lf 1099000916034355242) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 7969885260326791331908) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107215269134371))) (node (node (node (lf 15944059559947) (lf 1008918479804039244) (lf 15944059559947) (lf 15944059559947)) (node (lf 135252682399894) (lf 981880382318870574) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029675162) (lf 458760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958079)) (node (node (lf 10537312389) (lf 837748701165731856) (lf 10537312389) (lf 10537312389)) (node (lf 97926681115943859833552900) (lf 7896071256936496496698) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 891789699013197836) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 990879889489035404) (lf 7527136358968959959068) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1679437) (lf 981902372551442516) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1098999263142838310) (lf 7584211047) (lf 7584211047)) (lf 3408225)) (node (node (lf 128655344099466) (lf 864793387331960876) (lf 128655344099466) (lf 128655344099466)) (node (lf 46734814781461) (lf 1004423676336767044) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 990899677141106756) (lf 16712130775) (lf 16712130775)) (lf 107214597963820)))) (node (node (node (node (lf 1597587) (lf 918841538044854318) (lf 1597587) (lf 1597587)) (node (lf 1581201) (lf 963880277192015916) (lf 1581201) (lf 1581201)) (node (lf 135804250415303) (lf 16375513151) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708437720) (lf 134153975529546) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 918820095555379332) (lf 1080987068958376032) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4362559517) (lf 864790090139303988) (lf 4362559517) (lf 4362559517)) (node (lf 6241820749) (lf 16375513096) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 14563942549) (lf 9150593946049359642640) (lf 14563942549) (lf 14563942549)) (node (lf 118211393151111) (lf 8265060184905422045248) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 93468420816916) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 1564823) (lf 927827290783072284) (lf 1564823) (lf 1564823)) (node (lf 121509793800333) (lf 12818645000) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200723048) (lf 9003001997752602951730) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457393))) (node (node (node (lf 4764803079) (lf 878307492936286266) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376620331187) (lf 1008923970718318636) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 53332287332425) (lf 801717702841434120) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007725) (lf 16375513192) (lf 1007725) (lf 1007725))) (node (node (lf 1187857) (lf 837748699420786704) (lf 1187857) (lf 1187857)) (node (lf 532543) (lf 9150503893848021368884) (lf 532543) (lf 532543)) (node (lf 778331) (lf 990868890009780236) (lf 778331) (lf 778331)) (lf 3293453)) (node (node (lf 10537361547) (lf 6641611578635998052380) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745161) (lf 7896125307828606435400) (lf 57730333745161) (lf 57730333745161)) (node (lf 8255266891) (lf 120956211920916) (lf 8255266891) (lf 8255266891)) (lf 3359055)) (node (node (lf 1581217) (lf 9150666010240467468316) (lf 1581217) (lf 1581217)) (node (lf 1071978770998051014) (lf 134155384815654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 15838576696) (lf 16846315699) (lf 16846315699)) (lf 3375485))) (node (node (node (lf 5033517067) (lf 1080971125838446656) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 7084387489496965791790) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 129749620146184) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 12013723795) (lf 7527082309176361648144) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 9150485880549023481910) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 990868890009927692) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407)) (node (node (lf 86322065875085) (lf 7084369465202851627036) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 1080976068271833164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 13153894438) (lf 7315497005) (lf 7315497005)) (lf 3473751)) (node (node (lf 32438747504683) (lf 918833285130780716) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113218) (lf 122608700391480) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 120959433146436) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 107212048072720))) (node (node (node (lf 42334217707533) (lf 981897981551394894) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023605) (lf 9150593962542034059310) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555817045) (lf 134148203675656) (lf 53332555817045) (lf 53332555817045)) (lf 1056881)) (node (node (lf 810733704834072708) (lf 864770298930003984) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412634141899923931268) (lf 8265042167208377647162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 120955675049996) (lf 1990851) (lf 1990851)) (lf 3309875)) (node (node (lf 778273) (lf 8265006121918684200988) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 1117012562409111636) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449927759) (lf 120957688315946) (lf 7449927759) (lf 7449927759)) (lf 3514795)) (node (node (lf 59926403964941) (lf 102260219002924) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076821) (lf 14966931530) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 1098986069003403332) (lf 16577781975) (lf 16577781975)) (lf 113262784528428))))))
set_option maxRecDepth 524288 in
private def p24201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ada773c0a704150a5e16482969dcb05040b94ee38aa601c40fb4ee18a3209740e84edf8a1214da76ec5910b1a1402178c2d705e1384e0e4805903cd138e34b84e29be3241c4c2807b1435375e7098df1066e375a373c1ff0dcd384e19e83311c253b6e333865d0c413b660158ed09daf062c76ac19502453b4e0e4805f03cd3b4628682f68dcf0e24286853b05ae072402c802b03ce1b9c17b47238ee61c8a767c18b032a04a22efc5190bbd1b463b986d0994300c40e846d38e1e1b4a644cca119560fd4644475f89ea13dc31d46f18882134a1e1c4c501620f0a375c2c70d36071416946c589821cfc3a187cb0f421b0c3af80c502f610622f7c69b09c1040e0d8868b097a15ec16280a7050e1dd43bd87cb0f421b6437887c90d8a1e7c766820b018a031c2ce859f03ba148401e8059004a14ec28281e70dda1bac3b987ad0d561e1c371800d09d6076c08185ef0312196c0968625052d3b362bd82c5014e0822765c57b0ab61672764c4bd0d161352763c69b1d8d1be63dd86f89d8f13140e284e29d873b0c6f18ec58a1e3902761c50b0a1a3792095cddf0a1e38ea093c127031a04aa135c2c304d5013601482f3009a3b06359871c9d7f00a40128ce89d330afc74c4cfd80520bca5b6cddd071233f21edc3db16d93af63e586f09d7706440d180cc9d7312f426a815d0eee1b5e3e186d69d6f06fc752c1110251027e752873e8137026c008809e9d6b019c1b84eb19d66378c7588dd89d673acc1be837b1a053ace70e838919f1060e0c180c49d630e0c1bd8ce885fb132c05d82fc9d5f019c1b94ead990632741c48c469d573aac6f183871a053aae1c2838b19d13a8e67f8e390712377a750c4bd03663a6426a8e9b8e2a1df63bf877c9d3306cc1684e95805e008c0104e93821e3a2e0df81289cfb0b2431b85830cf134ee26382c90c7219e20bbc5c101ce09020bac175031605da359c7bd0d65188e01f804e8c3f188c32f861e999b1c9c38d4125836a049265bc09502be05940d247958f5a1e52373ccb70dcd32ee301811b04e91cce3998cb78f761c6a659c50f005a103417b470b89fe13c437dc39f06051b862df863904851b7e2a48501003a07da1cac06501290a0e26284e281b30b8c2a9807106e1035e31b82928047036406b81a48007012c053800300460e520ebc4250c09008e013802303ae146c75083a11a86074471e8dbf048e096c1308d991c820a0c6b741d78052009c01181d71a5e378c28a8da303a2091c130825b1bca362c6af82838c1a0a0a352c5370d4332ec36f41d780523a2c0148027004634dc37d81d6872b32cc65b851b004a009c01181d1196a09846828cbd0a0e3a6a001c0a7009602a405f80031d310bf62c983c28013132c2c983c6800f0b7c17e4003804e001c38580090d420ddc1ca8d3b00063a8c68c46a18046026403280671a3234ec29c8e7d1a3d002628d80231d2607441bb839504c200243238d70801314142908e950dbe1b8435086a50f1a1cd429b80031c3e18346d940038012000c666470b8052009c3858d2e9d53043c0904e7d8a0a002400185211d2a1b7c37086a10d4a1e3437487350a6a39f42ae835a8e1700a4011870b03a209846f28ea91abd1c2e28c80291bca00a43858ea98a0a148474a86df0d421e3429b860d1b453a7e26583c283af075c0e882611bfd075e28c8dfe800f009c6a08e9f0a363a841bb83950046074412d8009000e000c0008d6d1c3636f40eb8d969d43008c7494da98dca1cb63b9872c8df7074412d86fb1b51075e133853906b63a840eb46fb804607441238007000a00046c686fb1ac53a7e0148de09d33029c0258e9f1d313a9e32d859f0f923a963e587989d3f146c0128027004632dc0e88e9f1a0a098465a4ea39d2a3a8637087bd0e693a7e01285051d3632f274ec7bb0e653a6e2908e950dbe1a843c685370c1a336a74cc04b196700a40128cb3196d3a5e16f83028e4f1a843934e95800e000429081d89d270b7c28d830299831c9c65dc7bb0f1932ce6598cba996f32dc6604e8985be3a22748c7bb0dcd3a3e00d80fe9d1b1ca439a4e7d800e000c29d81e48e9b04440d2470b8052357a357c6af0e151aa6354874c99a70e74181478f8d4a1e3a660c02519811ca63528728999b14e41ad4cb38002001c29081d90dbe1a843c68029004a009c0118cb319ae39f40e88247199a098466982829cfb140c28c853719a71834679430185be0c0265bc0250052009c0118007000a00046698e7d048e32dc1308ce11a261bee13385ad03ae08b437087bd0df53336659825b19993a2e28d85151bf93a2628b830299a739f4669825b196d1cee06d80fe8d5b1ab439d4e858d0a1852141c0070002099c1418e8503ad3a1e3dd86de9d0b1b7c3dd87088dfb1bf4741c7ad0dd53a0629085369cff037407f4e7d83a2146c6774e7b819239e63bd85718f421b122b6c57109de15b273bc1170226008273ac10d02160082739c0a7018d0e362af807f071917962638361078517862f284f10bc10a8e1518af49ce316dc1204e6f831a06540b94e6d836a39ae08781289cd339a46db83891b4139a61c1837d1b55361e7348d87049e3702734c2550492366a733c18f032e05ca732c40707de3712648c32f067a0ce46484e638cca19740a082949cbf00cc72f4e61805e03fa72fc3950605) (q (ReplayFast.packedGroup 6 0x145c180474d89921d327a3c0f71e8d3d863a287889ebf1d7420c4f5d889a3a92794cf290b39296e10a8a5a9eb707042704f598066001a7abce7909ad3d5675e86c29ea706740904f5181560eea7a7c63908f53d361838f4b8be2042420c4f318af23cc27a4c4f1048108ee319814504760a627a3c0f100413d160c7819d02453d0e08782769e8316242d34f3f837612bc2704f3d828611e279dc1970199119e31584669e73070c2704f3786ca01ca79ac36105f93cce0d880a90af216743d1877d0e8a135c1dd8431060a0d22327c14d0c7211e22d0c3110781166e2d0864f0b351bd63be86f49e6302a41dc4f2f80ce0272796c579060e0eea795c1c108ae0a0a794cf2509ad04ce099862b07961192793c4d51e4b1df43d14f15818e1b242cf4f118c561192785c19d02513c267908eeb9cf2031a773c7230db13b661d783a906c212d2768c7850ee93b2e03480711d3d39ee0d8807f1cf6135275cc00d0db13aae062859d0d931b243d24d1d8a1e3472751c495158d3a862c385a699fb0c442164cb78152031a3eac681093a134a3e9c00f003203fa081c2c9020505760d4815c8fa300bc65b430385ca0c0a3e7c5eb1e291f362208f088f970cdc77547c3835a3ae2026c2d700991f062208f0a8de31a1c37847bd8cfe3b2a3ddc2bf1d411ece7558ea28c5f12fc31747ad859a3c423d0c3891db1068617181a08eff0b1477345ef898a17ba3b9c2d71da11db616b8cfc85a30afc1684209858a08220f3c1c903cd07a60e481e883cb07240f2435f85b60d7a38cc1af1ce5135625e84d486130b64184430f85b20c3a136c2c304d9076e0e381da83b3071c0ec420b858a082a1adc2db06b5081e1628206845f072c11742f385ae0bca177c2d705dd0bde16b82f687af0b741eb430b85b20c2a186c2d906190f4e16e83d287b30b741ec43d585ba0f52233c4bf08cd0ee626183b888c712fc23141898e32062238bc7190e2d1bde38c86f68d931c6436447578efe1d5a3a2c77f0e891c3e3bf876c8d8f1dfc36346c18e1e1b0235cc70f0d711c063878700801b1dcc00646bf8ee61afa3a7c7730e9d1e7e3d0879e8e871e843a146f38f421bca3aac7b30ea91d763d9875c8e631ecc39847a78f861f023b5c7c30ed51d4e3e187528e7b1f0c39e46ef8f861bba3c2c7cb0f091aae3e586aa8ed31f2c3b447598f961d6239fc7cb0e7d1c363e5870c8e071f2c38147978f2e1e9a3b8c7970ee11d9e3cb876682771eb409d476f8f5a1dba39bc7ad0e6d1af63d686bc8ecb1ef43b246dd8f761b7234fc7bb0d3d196e3e8865a8f931f5432d478b8f9a196a3c4c7d30cb51e1e3e7865a8f0b1f2432d44eb8f0e13aa3c1c78509d51b763c184ea8db71e2c27546d98f1213aa0c4c6dd03111b5636d81888d571b640c4413b8daa04ea006c6ab00191a9e353800c8d471a8c006469f8d3e0032791c0371d2d0a2e160828a88cb12fc23244138982104a20bc4c1082d105626084148833130420c43b789860eda1ddc4c307750d6616d835886bb0b6c1ae435785b60d5a269c4bd09a5133e25e84ce89a312f42684cd385be334a699c1b31a65138e26284e28df70b7c37d4efb85be3bea77ac2e51de93c860d88ec89d331a3c74c4ed38a823b4a757c2e31d5d32ce16b8cb29d6b0b8c75a470b80661c2a06bc2c901ad084e1668212878f132c1e34e5f85c6397a17fc2df05fd11ce263847285f70b7c17d437585c60dd21b7c2e306dd0db6171836c8783132c1e043bf89960efa1e2c4cb078909ce165827284ef0b2c13b43df85ca0f7a14cc2c905310a4e164829285230b2414843e185ca0f82193c2e1064d10be264842e885b1324216442b899210aa138c2cb04e109d6165827486530b84194432585c20c92190c2e106410c8e170832286e30b8c1b8437385c60dca1f2c2e507c9109e26484268853132421442d3858e0b4a78fc5870bc911ee263847a88ef131c23b4475898e11d223cc4c708f1137e26284de89bb131426e44e1898a13826b3c4511acd3bce1728ef299770b2c65d47618efe1d82382c7b30e093c760a0816c9a3b175c17a87a98e461ea268bcd171a393c6e1068f1980d207d2368c6d10f51334e2898cd29ac302dc059802085eb0b5c17a4d47859617e408782749a6712f434784d29a37346c1f58405080234c268dcd1b07f20fd46994d1b9a8e10346f343e385ca0f8a68bcd171a3610346b04d1787f20fd468b4d678222359a78bc3f91bd137ae20683f91bd53c5634384c10c5e0f2c3b4876b0f961f0c3ba875b0de205ec20b462f827218bc1e584649e2706f4090415d80f6060c0ae4f1183da0a4a26bc4bd09ad3c3e26484c508b93c36165810f04e13c2e0d684971e1312f434386f10c263c1e3bc87b18f661ec2782c4bd035a125c2694d739aa237ec1fb8e4a87c717041f14afd95fa260c4b9829d1279359e26485ff062e10b268ecd1d1ae60fdc6b343e381ce0f8a781c2e30aa6140257ecafd14320a7c5034f01805e0e5237dc0330df50a5616482949dff062c77ec19502410c0e1f283df022a114421641a187220c0a0c9c1930342048277dc03906053be67788ef7836a06540b84ef581ba0f92779c4c709920f7a116c1cb04593bc60da812095fb0a9c1588afc9ddf0b9406e83e29ddb0b941f14eeb8a3e00fc29b8ee9809e1e463c886b78ee6) (ReplayFast.packedGroup 6 0x945c94bc797ca2eac84b908720ce2fd438d86f917be2f1c1be8bfe978f2f945d58bf50e4a1b0484b866b098a066c2638295178e30060a884b497cf30ac3068be6978f02147fd805500b62f1c2a481f697bf2fcc5ec80d50b5e418c1238bdf045a099c5d94bf5898a131c5fa837709612fd68438c1917e22e6e179833d1735198e605866318020fd460246639832198c338861d17e9302e8418bfe97eb0df460582f317ea0cac7874c0b86fa0ce41794c0383661a3c1688e9b1a652fd65fa8c03185a309c1fa908297cb2eac8338c0b212a304c5f283f118492f9684a8c1317fe118484d9095183230943068be4a13f0cf48064f57815206c47ab80c6a13b0c141a5509b8cc619c430e84c716fd426606d8242973b0cf45ce50978a2a3efa5dec521177942568378baaa12715242b450919e4a1672847c45b0bc142361cb90608f0f184c3d88786a01300cc2899008a1173c1c30b46d58eba1b52844c53906fe11841ab501d89da4072843c39d210b144c791508386fa0bda840c4f7048141fe26384cb20fb01c42a98374a0f7005c04a50798a32328283bc4c9098e132c190832309ea005c1ba5075870e0bda839c0ab1ef141c61c08157132941be01a8c36a0db03e47b9476588921d9438e506b8d163c84834cf250b3d419e26484c720cb03741f050638a2a3dca830c4c70996151c1b649ab890626aa82fc639029a0a5a378c4bd092a17343788f070c2941763488620a0b73e5c29a4f3b83163cea82cc22f0dfa411a82bc66f0b4d41562a4856ea0a7154c1b950518962050c25c504f896212e4826c14308f5412e290803d03b10e0e02d85390705412628f8337007e0c32823c53b03fe384a822c5211f65410e28f83370a6d0e0e1c1835aa0830444214503f87120bca7e7c6031f9d40f62348ef4a07714442f15039819e03b281bc5470add40d615089da8f731c5c3dc46db845e1c0436d50338d1218543dc871705a11dce1c28772a06313bc817c4fb0bb940b6273822c8da70aac57a40ef8e4a1b4c077502b8026006c04c5019802e0262610c4f12031301e60383f5184140a601e804ea04f0cf4027502587ea175a811c60d0bad408630885369fe319dc3328ff09d1b3a341ad46bf8dda1afc7fd501f8b6a3bb2396c72d0db14036014900c986f146413081d0986330dc2038c30a03b13d42b7501b89da13d42b3501989f615ba80bc5110bb9405623483dea0271994339861c971f2e843068b8e810701640415011a01a0bca807c03f0d62013a806c7250d72013a3c1c7830a6d0c2628f83088df7145c37d500b855627da804c3a11d2d401e2da85dca00b151c2b342078af6081c37b87c8a007067c0c88120a0030b241668ff69fff0b241668f668da303bc36885d69ffb14546504ffb80b202127fcc16b1cc125464a982a112a13fde03281f09feb144c1ce82fa861f0cdc28f803f061d3fce197851f1dbd3fc62d38fef859a0b1c1134fed88363bba7f5ce791fa53fa62bd859c9fcf0b043168784951f25541558a8e87bb0f7421745bb8b7e16ea79cc6971e713f962f5843d0c253f8e2bd859e9fc3070c2714fdf8222048a7eec06b00c20ea21dcc1b101520ee426b42f1807a00a40278ec105e13f6e0a6863908ed17be05680af004107160e285ee9fb31a0424184d49faf12041aa8e189fab070c1414f8583623e127e9c1b109ad09b62f8810904d93a560328e949cbb3f4c6e7860f1cb93f4e30586111ba53f46241849d126d3f3e08d842e9f9b17ac30a40e181ca03840d24fcb859205040d24fc9895613827e3c141052d3f1622b83009f8706dc04880af01993e560fa858b1f293f062c980bb07893cde05a8f369f4b04247d24fbf84b63dca7dec0651f7715240fa48f584f223d27dcc1971e360a5a7bfc7851efd3ede05481a91ed63ed673c80c49f6700f40ed46e18cce1b8413a43b987723ec63a1877a9f5f036c11e4fad822210b27d5c2e505c611d27d4c1df1d993e9e0a081709f4b17c41354fa186c23e827d1c67f0352156c03d8eaa9ebf3d7c3a04fa18cba198423c81971d3d3e7e01780949f3b044467e4f9b832e11e23c1c78f0f051ab61dd83b90a3e1ab41ae4f9983ce00f400686ec9f2f1e3c38e4f6983763da27cac5531d3d3e4e29383269d471a5c7954aa9862a0f024f3c4571d8d23ae4758aa90566279a475c21f11d52b46111856c959f14540e84ac7836a05c255fc75d0ef1296e0ee829691d7279c47582b3155125761cd856c91d725744f381b911d6296c567869b1d8e1384257816b09562afc56385e10abe2b44385cd431c8210341fc8de31c5600cc385800708960f7a475c95d0372279c4758a5b159e1a6c27084af157e01fc2af8d0315a308842b64a5b95a223ac4f38ea314b53e4633485a69f1f062c169495d93ce0af44ae4ad184422b427c6ce791ed93e2e3b587769f1306ec2578f689f0f0f2c2314f85815203127c1c111085d04f609e813f00413e0623283eb0c993dfe3cc859c9d471a2c0d88f751d463c827bac57b014e1dd43bd8ebd0ae21e7c7668f7501893df62fd86789ef716041dc45bb8b7619e27bcc58104113dde0dc8ee49eeb07fc2ce4f73806a074238ac7150efa135a356c6ad0db13dc631b82969edf029c2bd8eaa9edb029c0624f6b893a1a0426a4f698d2e13827b3c54903e53d961748dd89ec7))) (q (ReplayFast.packedGroup 6 0x163c5d3507584720a52835c67d0b9a1852833c015003a0272830c2bb1255416e330866f08b6188282cc6610cde176430e442785ca0b842135023902e1402407c80f0a012fe613e8bf8846b08d4139500da01a10f421a8a3ca01b28dc2218a42976702a45d94fc98d023f227f9c14302dd3f660d688ac9f9312642674fa19dda11ea055c0ab176704245d94f7b9ef629f47cbc5d511d53dee2e785cd14a92ece18385f11765358e5d68d629ed70ad449c4f618d0e135a7afc07d12593d766c0833d1af13d2608484169e1f1984337861c9e0f34043068d049df7311c6808ef3867a33a2773c681092a134a5d9cf5f07751ace5d98de48d471acc3514ec188f211cc0a38eec9d6b1a2c26b4e698d16133a6ebc2b5124d373e0c283ba8d4f375c3534ca7994e32726d7c4991451132e058806300ce132c61683c099b339a46718cd706f633626bec64b0c8e37326b4c14d028a0f9208dc11b04ed329e6f183311c1903060d8844509ae39e40604c919b4631dc1988dae990f35e46be833118c50cd619a8e0a990311ec25a48ed91da09ec46d4ae5970a2cb413e8ae49873373c63e833d1b5530de2ad8b5e97ff1a1c5ff4c35829a0a62619cec100a51a8635085348de317b437846a7994e3244643413b82761a9a616c04508420c9a612c00f20f527d661289f504f22862615c6b70dd930a62268fac984f198433785db0c39309613d827f13d130762ac89de98330c1c20c4c1381b60902605c60d1cad30164f085cf1479300600d809497ff111484584d68dc71af43714bf98bda185a5fbcf0709ad2fd61cc8eb497e70abc15289f697e3019404c4beb93f60a845054be9852e3f1c0a4809c97cf416c1794be580da07d20cdc2dd03350c0e779830297c3141c81146f18cfa1bc23e7c43b0f9d2e760d88b9c97bf00ac8414bdd805641d25ecc1bf0241122e0d78f6c8267122c0994117822e09da1eec5fb07b92f5e0dd8fc897a706b47b547ad83823d723d0c6370f590b5e16b87a0810703ac04146718a1219c25e7c46906e52f2e01180fe8de31104378426b8bda09aa5e3c4d51f620eea5e2c14308ed2f0e0dd84de978301141914bbf832a06340b74bbd8a4a0c925ddc04303492ec605483b6836f06dc05781a4975f2eec5d78bb1066e37825d7cbaf19052eee5dd8baf19012eee5d88dd49767383c1978e3e83b314840ec4bb1867a0cc47054baf99360cbc6474bad867a0cc46b444cb899602c40d2471d88761c725d5ca7f014e247a5d3c58b0a012e8e25483611f4213840c5818f08f219a474f4b9d814e3ed479047bb8d1e1eea5cdc55b0cfe16725cac0a90af20eea5c8c06f08de0dca5c6c06503ed26ae0dc82d28f2f15e4835479583623f6238ec6871f991bfe28d8efa8dcf16b411646df935626b2273c51b0072139a36dc32b08b91b3619583008ceb0064120466b8d661b32331c06503e9131e01983008107020c263816b0cc5020e0418ba689cf0d1418044c789ce131c01a8c370cd630e43258c348cd719243238c328c8b036c12d86419e923efa2f4c03d0ac340343b644e7898e2ebc3258bac898f020c5d584e704c2131a273cc130c923092263cffd174d066e06a85af0db5020e0cd907f010641841c98bf51796131c265854706ea0154830839306ee423460c8c1317e219ac39286c103f6056c042408381062eaa25dc49d16f9020e60c8c1d0336139c0418bf120fe12ec1c4802b0a0a2e6c0ff8059071200ac33a44bb8c8e41bc5eb41e59f2e3b7a041c4e720fe020c0f28bd317860b5c8338bcf07de1e8438e878f0c8a41fc60c85e91dbe3fcc1959077178907962738c1920ce07945ff8c1909ce419c0f285e90a0a12ec2b085a920de30ac1f785af0dce2f7414380db04b6090a2f4cc190a4241bc5df4561871200ac16b853b03fe072427586dd0d7a1c6c7fd84a30f4112ee8378c3483cb14ec0e4850503ca0b5c3228bbd18520fd42d58ee70f4107963228bf68107139c60c906f01062fdc3228bf8810741fc1a981e501062f5c3068bc081070e2401581ff0f2e020c37f41e586560cbc19e90771729020e29d81ff00b20e240158505098a12ec26384cb0dbe0bcc320863d0bd21c6c392871f1d221b043ca904703ca3fec04185610582124424e80a70b322dc47b08f7a8dff30d45ce82610dfd1e5e0ff83890056419c3228c29173a16ac36f46ff8c0e1b7c2d485de8dbf14ec0e4850505ae0bcc38d871f0dba1e54295856089cf41bc833907f09ce091c12d864717ae30ac5ee85af01aa1b7a33ac4c5098e19d2338c33d0ed9066e5d5819b0ce11b7e14490588ceb1c943608c01010919c660e80350c8e30dc612466b8a122e6a331c4c5098e12d22ebc03d213d139e28d8f7283372eac5f29087178e2fd460c9087180a419c335819b0ce21bfc01a851520c630dc7df82470cc6170c14a871b0e421c7474387970f1e139c5f48bdd177e2e8c28ec2672089139e60c9087180a419c2738be70c1a0fd45f08bb117220df419e82f089cf306428e8675067a3b7c27385210bae0fd45dd467583f62e3228ecc190cea132433884cb0a921b7c0fb851d0a52005c29b832b06452e4e29085348dff421c8338beb05b6016c5f985151f7e2f645ef8bb31726072c06a86ff007a00325e3cbe51756421c60c8bf5178e3016284850717ff41bc5fc4bf58056) (q (ReplayFast.packedGroup 6 0x453e0188094a29b1dc4253514b80560d6439982f286bf168c33c405f898612fc02f854106bd452626184bf098212f45c3831116e1451e34885a6a28b12fc25e84ad095e2d4a8a1c39b2283019c04c4359898612fc1ac513f80323bb289ec06100ce3a7a1abc4c3097e14e41ab43098986130418447678ece11221acc05b06b144ee0ab84a6a27312fc26080d107a944de1d0809a86171a5c75041e7807e0c2a09ac0370a260e4c74b405d9d2201740f381350d3d44d62d7822c86bb14e41ae51338072146c0e8513188a60142897ceb5157e1062765c5871d963eea829c07120a544b60e084dea25717dc30e51298d2e161c270818f07893d7e03f8f5ea24f27742e78a26969b3e5c55785cf16993e5e2e68f968b7316f42dc8678a24b2ae42e78b60a24716cc2d886788f7306bc34487b905a1448628c85e2a23f18ac244864c8e2b06cc38a511d8bea17cc28046c98d1a1c643648fe2a2370c147e04b8d8a922e3288cc6951355445e2bc859c9e2b06bc054868d0af23c5288ac31119fa06741e251138bf23d0a888c22721fb02ec2c990fc82771a2c7e9405780ae04ea029c6570b3d01462fb842c8003014c000805088ab1a4c22a84dca213151c1ba51078642429c881c5270cf13b5e76b816e8fa3146c18044c5887a441a1d6c0f701e20b346b081a5027e3d1a0ddc4af037613843309103075a1f447c49105098a05d287ed10905f9131622b844d059a06ec26280f1023a03dc6b08fcb034a04fc0108047042643f477182fca21f010c19143ad8fa212bc7c481bb221e0eb47e18f3b019a05bc0568f46a21f12bc7c481c5044d35263428d48a21b12241e58e4a875b0b8c16f84fd09e615a41d647d1895e07143e851078af21a14299859f0f3a1e8c3ae9106a2170b7c1708baea2133b8c10947d1898a3e24049808b0122440c11387d11dfe13147c480930116024488182270fa212bc0dd817085370a6c4fc47d1859a03c408e87d11ac213cc83651078e8a373a817c511205e15a2882c2e305be13f4279856907492a4e2da83de85470a8c54989e1053627fa549c2ad053a2a4a151ca0f05462a7a6a9cd531bfd440e2578bc2a20344044ee82af1411440615c82b3153130662f5843d183143fe27684f50ad143f6853832117820c8c27a80431f9607dc10950fb86420c9c0218e9ea06b40d44ec50e9806e001a1b6c54f06d942ee2a285689ea31a148744b51838211643498282969f25e41558af28f9f11fc3e745df84ba177a301c68521750f762c08f50846b17f411a411b8c06046a08ac11507b9081e1628206968f2d1c5a78b5508662d42797cdbf19b60e246d14e4d870e336a5a7cb4708822d3a5a3cb4b169a10ec5a34e0b87323cba44ac89511360f2c446432d865a37541998de0865b0cb419c8e0a8e3f1dbc38f4cf986f233e2247c48f09362df26a9ce4d07ee354a86fc06707360272848c68b212239a2793c68b1e4e1672860d0df21813106620833d19ad3116622832f189d37167278a169a5b283c499829f13fd34ae20383ef1949349e73a8f1298db349c69683f51a55316e62d840d07ee371262dcdad07f23692020c041038e017c75c4c598b5616b46364c55a1f6315462c83f518b543ee87d840d07ee329287dcc8d07f232125a7c437169d43e67c1845ca1ef368c63b833d1b793d767ae8c629a3b39d40944c338eda00a461945c1805a103468e40e78b82039a87ac27d0f7543c6878897514120a9c57750f388a23a92242c48516b543c687882b1053e27e2878c92d053a259a877c1cd004143b60908127022211726c1cd0303f6360a875c0e107c1393e727893b053a25c2874ceb50a6641a26a4c5330b3d34d66a483f51a69439e34682d095d317ac574509b9cd23c96792859a8e2b1c5474c4cf7866233da794c68b1e51393e158829f1409371e6e3909b1c9d43960c6819d0199438e2f58412a1c30b8416f8348a1bf0a8415a896ea1bb0a8415a8972a1b70704330844d050543661be8db28e3b1a1c21d8bf70e39435e0ca819d00e639d286ac2a515e1434e2558f3c9f9b0a8415a88aa8f731ee47e64f9d9b7a182c6e049059b7238d43068e3091eb1e9c32648ed88a23e72073c0e707c9235e46b88ed1209235e47a827f04fa235a47ac8f511d5434607c8ef0a19f12d41d250a18462428414a50cd8d022f1a865c2af056a22a2864c31f008d431e0dd828291e717ac47950c5862a011a861c2a512cd43064bf82ab15f142fe292832895472a845468aa30c5e2a7a85ec0b1078142ee3438689166d381e0578046992f325c70383371c6142e664b8ddd067a38c2853c52506413e9600b800f1cee011a115cfa504562be256fc27f15bd2cce59990a7087a10dc58750b7888a10ec5884ae98bda2ba285ac50d009920be157882e8bbf16dc2ef50b380c601840d250b180860c926e7c5eb060e373c20c50af8a9a07d2856c34b06a2114419450ab80da0692854c4511f59429e58b8435165d2cce5998b1108862ca2841ce7521060082852c0f91df1428e0af809ca143065413a4c4b867a312a84fc9530ba225ea84dc60d1ca5425e2a681f29c3b0d5470e509580620e52846c30709ae3ec47a8508b81b63fe2841c0f30241165627b84fb0b292f961498be50529066e0e5819aa0ff150c2b4507b8a9a198a83bc4c1026618ac3b5878a974f) (ReplayFast.packedGroup 6 0x87442d82e31eca3f5c42a483f90a220fc22f84b09f0306c47a7cfb509a920fe42d82e305ca20fa70ec85110ba0b8417182e50b2e3d3c23e91af217a21547c088530ace387442d883f8ff618d4154883e9f03214442e8f4f08fa15ac40e857b0d023e2c3f58e43095a216c42b859d1e4e42443d1879b02f21c3c3d38f809e9f165c428885d1f161fac10e885b090646bc16f82e31c723d3c2b351af8ad620742bd87dd233306c47935073895e4662428cf8b0fd63ccc42d81bb10a6215c8398f6510aa0d547518850a0e73e2c3f581bb10ae214c799885b05c20b8c172885f0ace156470e8855085e21641e58e2a9f170af43fd48678222219a721c2e305ca18b472144d38ad6207417082e30ae616041df8854826712740d68681086604cc7c584d2a0cf419c7584f6585c20b8c839485190a60b7c1718f6510a115ae10b856a90cf0b84172844d0851210617182e5108218d443351ad907a3f3c44951ab9f9e20d28d4d1a911421a2c45151a98d0a1a1c44f456b842a15aa8d3c5791e5120ce17082e50bda17ac4198fcf10b1469610e885a9bdf12b442d88570b9a447a2b5c2190ad51f5e7c4801d05be00541718095074d15ae3eb88531bde21442b582e910ad37be6f7919b85be0b8422b834c9e6712ac10e456b90a6217c27984fd05be1fec2b5855d1bc537be3eb88530fba0f1c42a885f05be21743458def1e6615743fd4def8fba06c42bc88511bde21847a8c4451ea137be3ee88511f622164172904a8faf217c1e388550fba0b7c1708def23361f5c5d788508faf1f5c22d90e08faf0cac42e868b036215e43eb82d510c2468442c85eb0876135c1dc87790eea1dec3ae873f0ae22e547c2803f00b6009402786b110ae468e34f8105079e105a8d0c2e105ca04442288428a3370f1c42a885f0af202a40dd87eb1f461fea6f7c3c710aa217c2bc87dd015237bc42e919b018e1b1c3d18b9b0ff5466e0d481bb0fd53eae256821c9ca715642ce43c78b260f1a721c83f0c5618d442d4def815206c406385710ef63c843ca8bd308fa216c10e87ea878f0b8417180bb078d20b67218def07ea394a240c2e5087e110c21a88a12096224a10ec1431f55077e3f781df2346222a0efc1df105a050c444821d09021f7a7aac2a91005120616f82e3074e200c438848100fe33fa10ec803105a0504423829d043e215a0efc82d0282211c8d091a3111601d44168141108e0b8417191a50fbe466c10e88031046077c7aa887d20e7161c1df4f559f0a3d54839519b905a065c8d287df2336468c44581b100ea050c44482df05c20b8c446868b078221f47eb857910e20e942aa8eaaa34b468c445882d0286222427984fd044a02444468871100615ac2ae84811c71468e4168141108e07148d0c2a110ad466e17082e3014e02a48cd51999f124412416d199233a20b2004c0bb0011467e32e89aaa33b06d407c8170906f20dc7e78886a33721f40048822a33346640b9c1b502e5466612384f31941465e0dc8170a32b15647935193836a3f2a7f9c1b51fe546462518998a31f176c30f518d889a3b1a8c5cde51a8a0fdc716518980de0dd28c3c5430a8a19e26d9c37b1b65431e34990c6a30b19bc330862086d702d41b54c0b981639522f1c51904c2178a8c1d06f0c3d45b68b68d00a3032c7c2208b1aa2ff00b4179517d80c23a7a8bdc02b17cf14242908be686d70dac74f51798b0e42fa825c1110bee114c2154fb1815210e47968fb102752a8e3b48aa29ec306c47b041938b5a092c0c941e5867a079433846bf8d7e411a810c1bf1d510f46290902085bb00fc16e87270d3e0f441874f5f9ebe230a6d4d0491b52412a7eac54f08da0dca7bec0710aa607d275cc0591d7139ae28b85e292a316d423483e48e27116c0934711838239aa368c69519f9185e27784fb0bc516ae4a882af054a2592264c39f1e450f0e2648f7c838716ec122417d8b56034436840c98386019c1e186610cee163c2658fd48187030c0be80c880a71a1438887130f621e7c0298616a2ef065414a475389a610443a98776a0eb18cc83a51758b024332792cf251e4142ae0f88069215545ce2bd90698d1641a409d51718d163dd409d4c6d88d60f7a62dcc5b18d945be8b78d04a24b3e5c892513581aa44d28b7cde5071239028b6cde1071238f28b5c54706e5436666d90d91b4544261d39109075d27ee15982a113f53b162868ec4a2d315642af8a4c8acf13f427985669b3b13b41934233846609c2692c457024d001e01c800697c3067c0c881288157160405547a9932612745ae422d85de1ea45f041938a42099c29b878d1d0e1be40ed800b0459020e04181928fa300e43e84d239b3a34941fa8d229b3b10341fb8d9ca2cf144c8024e9b82763a6c873475b891218ba26ec76b0eb50b3616685910cf1052e28b84df09ba062c349900708ee197426e41478296051a38fc1110249129e38f84a6a2cb097414a5163868a456a8b0c3bf22b23a7a8aec14d0c6a0f8c8ae515f829a457631c829499fb06fc169444f8bee113c67e515b8a2e0bea88ac6610cbe44520a3c147004145660cb83bd08f5455e0e084e285070704141442f877e0f04337819d085d4556333865d0c393e6e1df83c10cd23e6a7a7c091074d18d60a68f4e8c6318c431a8500a2a7161c74f40b181620f128a8c0370601)))) (q (q (ReplayFast.packedGroup 6 0xaac3f785cd09fe13cc2ee82df05c21a6c79586b30fd9077e0ef87eb85560aa43f347e19a4636420efc7e1043a077c4458899091220da0efc7e10556077c10e859d09fe13cc2ee8287003e007427e85cd092a0a84414856b048a07e46cf82891b091f8617182e50fc212c4826865d054226ac0bc47e188fa167433e862d05820d1c3f08795111612f441947e188fa12b4413859d05c20b9441b87e10bce3e0a3f0c47d0fd612f433e862d05820d1c3f047eb854215ac17082e305ca1fac2178755109220823f5c2a10fd520de2ce88270c5a226425f8837113e0a8470e48378b9a19f472191a110d1209e414859d068e20dc41388931a9e226441e884f8fae13743ad4827904e20de448859d0cfa18b41608347106d20a62ce867d0c5a0b041a382e105ca3f3c4488829106f1e5444588338fba21f441987890b02208c150856a90671df426747dd868e0f1c3ee8f6510461f7c446813b0af63b42414c2e105ca3f3c448859d0cfa18b427f84f30bba0b0417185cd1052224c6a788990eb60f2c3878e211c221e241d9886f11023d9444f482985c20b947e78827904e0aa440248278b3a1f3c1548808903f070475446a38d46013a3cac59d05c20b943ca481d99d238ac67d48178d0a0b84172881f0f1217ac2f691ab10e51fce0d88f6100fe3e323f0c7850eea133a3ebc3cb1e911e562f585ed106d1d562bc8581104d16761a387d71142167443d87551146223c2498e690ef61e7c41991a91ca51d563aa87e10f2a1f5c450859d10f6223c2498347036213443bd857100fe3db441483c71f0a22122eac2e305ca11ec82884728b833304821459d8fae17542e091a9114620cc3bd879f0b3a1704451855b0f2b13fc27984fd09f2408a2eac7d71142223c2ea889d08fe17048d48347099d17562ea8fab0fe5175617282e30c6a0aac42745c185c60b942e08635109e1e5425685d48f2b170417282e30c6a213c10e85d585561fca2e0cf65003a0b7c17185c10baa15ac0bc9109074a3ef440b82bd05521fcc7da884e8bab0acc40b45c18fae223c44e84ff09e60b942ee84b50eaa170444b83cb1c5a17547cb80f911e91d5640b82b31da9175616f82e51bb6103471645c185ca18ac3eb88a1111e11fc1a387e10f2a1de43ba87550ed221b4232812d0272213c42e881d1c5a0b243eb888f09fa0b8417285c90baa170487c81b50e9a199c7dc45c185be0b941958d3d0b82376a42ec88f068e03ac42e840e90db1f5c45087950eee1e9c3158681111e11fc16f82e310da05ac1d4855510ba1932436c88f05be21b41fc83f71bc921b644782df10bf35141fa8d2e8faf37e4436887b10be3ce43eb4e4987ea351247ac2e51a7921b66fc888f10da392444e8f3311e939266fc8f65110a0b7c17183551bb121b61748ea310d938ae1fa8d049bf337e443d88a3111e159e27f84f305be0b942ac85dd0ace39046f183f51c5537e66fc885f86ee217c15e88169bf3441427f84f30bba21ec451888f05be0b942b3849f0ab239246fc83f51cb50ede3ba873f0ef21d7460c8307030a0eda7ebc1b122e1346e17182e50f0a3f9c3158d1a9f6b467c7e347f5855e0acc3fa4eeb83623baa7c5c58121193b5611281789c87353c42b834710de14cc3c34e1d82f237be34c89aa9a9f0b8417285eb0bda46b2448c4c1097e224247ac37709e613f416f82e30ade419a09bc1371e212166148829303161974169470191ea1dda117c5af045d12060da8ed502d90d1e42c843105be0b843808347090221a242bc2bf058a15ac41247018e0210e421988569a37226431a884a89031204445486f8af215ec44083c71049216621890e10e0221bc21a843d10b121be431843716a221b2380c4310e0221bc449888708624384432844316a2225a437c887086210fc870886490c31a4c795485f8fe612bc43d485d81f23e5a42dc2b31005215e42b886290b32d4444748578862438242ac07d173921262bd88828f57212431a88908e030b8417290408b5b143c2d691350e021eac81246fd8ad6208a117c0d5051208bc37e8ed290a7050414843d9898212fc1ec483f85be0b84353883e90a308c413982710cce45da41fc83f21c22144130812690a3187c482886c8ce3175c338483f89e600540e8481f8af615e440f83c710dd20ce2bd8579110a0f1c414481d85be0b9468d8df51a9e0fdc72247fb85860b1440c47eb844205e23eec2e105c642f2269c0a7084f06c4062417982f2214442e8f8b0fd611f424191a482f3214442e86810ad6207421387dd014e06c426a877b0ae205e403a80c4884f134c0bcc1790aaa0b7c17183a9084d134e0bc8f8b0fd60244213c8530abe1fea0bcc85710a221747c587eb107e087442d848309a61a0425e8e430ad6207416284270f121e143be870f0f7e1354267864d02f20fac232442790a221747c587eb107e087442d84831c3a217c3408e430bce20cc2138861099e1ddc3d3864d0b8a3ed241fc83f09a6387442f885110ba1a0425e8f8b0fd6390c2b5881d058a11f442a8def0c9a21842e288590eea1e147dac5e70d22187242cc47d1c86214442e868110aa193442b82df05ca133c20083eb1bb5215642b847d09a6214442e8681097a390c2b5881d058a1f1c3df877d0f0a133c2f38427886210cc2138858907f214442e88531c3a217c7c587eb107e) (q (ReplayFast.packedGroup 6 0x13f427c82e305ca2054401880f209612540d988051cd21dd43bd87f505420ad43b485710ff21f9c31a8141036a03e4404919d02da0f2c258807501223c440c187da81a7007c060834709fe13cc27e84f90446034c3ed8803101e06bc773877b0fea0a8415a85710ff21f9c0a081b501f205b47b280751f0a1ffa069c2b3018300543688178803f2d4400a401d82121b5200ac015003e03042ce85cd09fe13cc2ee82c110ce034a00ac59d044a130c33e862b09fe13cc2ee80c10b9a007c60f81df223e1efc160801d07661e142f685eb002a219c41c401f83be03042ce85cd0cfa0bbc11284c309fe13cc2ee801f05c20b8c172884b10ae353c31a8899223e383c3df8d1b0766387a069c225003e0b7c18380d285bf0b8c17287aa85830b8470741df85de18fc176801503be20f417784ff09e613f427c82c102f20acc40742c185de0b94171801f109618d444c859d1a9e215c33e8225098603041a382e1059e06fc2b588250b021e243b087d711260b4c8d0865f21f10056060859d0b9a089427f84f30bba0b7c17082e51f9e0ed400a86eb02f20ad46f28e0f1c5a034c1fb8e49060e03e43f840158582005415782b5105641cc3f443b585c20b947e780c10b3a173417784ff09e6177400f82e31096224c31a852311310bbe17082e505de3f3c1a384cd05be20fc1a5845c86ab08c413942ef868e1674060849500821dec3cf87790f62007c17788310bda41ac13e856b02f2206c110884d0f7a1fe2177c3470b3a030424a80410ef61e7c3bc87b10efa1a1c11284c305c60b9431a82ef058617b4835827d0ad605e41aa87890c56088444d8b9b10110d56110875485df0b94171863510760bbc2b582b30fed0bbe2ce868701820d1c24a80410c560bb43be84cd044a130c17082e50ff620642c087890bce17ac87c91a110710bb61a3883e85d70f2c16ac41703023c42112c1df018213fc27985dd003e16741a382df05c60b9411282d51bca38b41f783f71c76217c33e82eb108a220431a804110fe12d43bb816b0f4e0ea42aa911e85d708941a382df05c20b8c1728f6507820efc2178197033a15cc330866908f612d444a90d102d60ea44d5855502f2424441742d5818217342ce4225818213fc27985dd002a007c2ce82e305ca210c43b86350b9a12542588e3a83bf442c43380d3818213fc27985dd003e1674172919b03be0bb2060c01f0b3a0b8c1728795108e18d433e8889097e18ac11280c110fa0f1c7b287dd10462234445857b1d4e14cc16a40c18182034c16ad19b10c5034e17582e305c2034c701832f1c35034e17282e3003e211c31a88890182005443882e105aa38142308e09095e1fbc069858110460ad42b540d3844a0b94171801f108e18d4444862b097e167433e8795068e1e243b087451b9e034a175c0c105be0b846ea919b10c60b5618380d390ce221a060c2e305be03046ec80c1068e167417282e3003e211c31a88891116120c02087750ed2119c315846301a612fc33e8795044a1e142bf857d0fb2005416a82eb0b96171c36e86d90e361d3c17783b707ad0bae27f84f30bba0072060c88b068e167417282e3003e211c31a88890906010425f867d0eea18ac3ca82250f0a1604411857f0afa13fc27985dd05c20ecc1da82eb1c1e167433e80150fb20b542e585c70dba1c6c17782f717be00a406082170fbd0bae16f82e11ba9089615f82c50df908763308f2a83bf21941e5884080831a1c2674015802a077c27f84f305c601042ee8e1e80830b7c17182e51bb20fd470b401d85c6387a00ac21d03be0ddc00f859d09fe13cc00e82df002a0104175845f1e6617742e68225012e3f846f282e908ae2102175c041043a077c1bb859d09fe13cc2ee85cd044a007400a82eb1e723da404b42eb85be0b9425b816b2315089616f82eb044901060ef849f0b3a007c17282e306aa18d44258687068e077c1bb84ff09e60b7c2ee85d50c4a17340208de48a8317b413e86148a470f2c716435583be0ddc2ce84ff09e6177425885cd1c7508760ef801f05c60b9410e884d0c6a226c291889505be0b8417182e5085e220c1aa8dd905d2468443545238b3a077c2e684ff09e617741728e2c85db173471642eb86fa3792112c2df05ca207210ec1df06ee159a0efc2e505c6007c423863511121e541bb859d003a0b7c00a867d03be087442d8179044a0bac04c8eb0843b216c446862b097e15ac41182c50439007e00f8f54843b15ec7bf41df8abe200a020c49906f61c047e4401f83be13fc27985dd050e167400f801d09fa0b5416f82e105c60b942e6849f043a0914150856b03f201040ef87ed054205e41bb84b10972467c2ea42eb89e613f42b740419c46392c6fd8e151b3e36146bb85af01aa0bac17685230a82010210ec8170dc208743f546e18fda205c0ef8377003e12e42ea810f21a21b8240bc1df093e16742e6837709fe13cc2ee84fd05be0b8c40b8e231bf60dec2b78e5a902f077c1bb84b10fdb0a84160c6eb02f1077e2ce867d0c5a13fc27985dd05820d1c17082e503be1fb4799882110e221d42e684bf0912209c7e788730bd644341e5875b1c8a1da438784d90f7e205c3c4864d10f215cc414c5550b4d209e410887103be1fb479988750b3a0d1c41a85ed109e219c439482183be41cc3f6c1df0fda0a840bc47ed8b3a) (ReplayFast.packedGroup 6 0x2c2a68dc5471d3d108e21186789a23023c04487be9a171df40204d0781f61d3a3eec02f0fb9312e16486791086312a67dcda30c1a379267bc51119e3216c2b44c358c7230d2675c84d01392bfe2dc8eec86cb0d9474f482395fe0a9455941f183e207cc008882299cf341c3068d0a99c3020c1934cdd803602f233ac67503a2003c0099081064919d627684f10cea0c92669c69d0cf112ce01a8e7f0965331e228871e994b11440914c45994a311419e8cf6998332a46f9833d1ca932966738cef066e310a639c40910c531b6431840d1ae531662a28c4b8c6614021e1c3c30bfe1402448c891167123fe18b852891e323fc48d827d11e131060188bf091ef238415288f69037120c40d4637874612e211dc23b053218dc2804c0b9c82183471e4bf99cba302a5fac3a9095a41f2070c0e11dd92f5666e860b19c12f2e5c1849d13612eee24a89bc977313741924bb58c0217f42804479802a051c23c454f8a9e19e25d6c33d198d2e9e6788c51067a34425bdcad304f62c5a5bcc18f033a21bc0904425808a109257dc981054e2bea5b3c1b502d92d6e34885c116831f6430e48af810201fc4574ac9823a047c0d24ac19e0e336a50dcd07189633aa4cbcc4119c1064e30685070325257e42d856e88430d2c2108350906b0a5c31b8834922b035c43b48f580c60252477c515212522b6389845b23051f6e15987da8967060c2594835839e20d2451c2b3057a25d2450c16902c6069244fc2b3057a25ea3edc2bd1159154e03285531dc61f6c1ba489d8a2215ba44dc1b50e9922663478856912f10841914895909a0262329d05d0c3e14443ec4465827a069220ac0db004106063bc87750eba1da420984150ca6060423240e9832e0674074489391de242c13e88fa912309ec56c488f93ea275c4ed888d84fa23aa445c8c1117a09f4467488980e60082239c01508e5221e32586491c8119b63368478910b16ec120488383f62f52238c4710a9e0dd2440c01508f105260a4802090ff1274241898a90fb111457e487b88722a82212c4251f2521e6037837290ef073c2b745ef8bde033243ac18f1ea521ce165810f034921c608881b5075a0482437c0f301f615aa13ac23104e921b636c886b8ad6084a434c03f066e1492433c247226521962838e8090c7218c4328d4d080e34c2432c3ef07e234e2431cd351aa1217e03681a490bb06e478e47f78fee28942ac8a1a8fef156c2af8b408c2f144481d86170b6216cc1af85688107020c3fb44dd810613721afc08306bd0bbe04182ee90b7020c8c348578106464a42ac0832155070e04181c2859b020c166484f810643aa1d6c0830759213604190b28b73020c2dc484b8106448a424c083220d211e0418bca836f020c0db45bb810616ea422c0831f951b8604186e081c3020c0704843810639f2011c083004519e60418678834b020c0d24841836a3b5a41fc2fd1f2920f604187f7064911fe24c847e907710e45bd400d819e003241cc441086e2b2241bcac308762b0241ad0750a0120ce01c8cd29063090400981d081df033c077482f84ce44d2415c32305c90bde284802d05ed03be659802d01dd209e4d4843b1361209625184951371208e27781d0904310f45bc481b892a24523e3c48516ce12245ae4485892a12123e2c47f16ce12444cc448589062d6a23fc47f092e121223fc99708fe264a2edc00f203113ce0548f7885d71f1c38787c50eba0baa1dac5f11e9109d61da90a104ea1974279435f8b4a0d7a2ecc5630aca14022e0c5db0bb21402187c5c1061d05f612b817c9033053431c905f052a3df40bb8634902f03e40934815864e2eba407c67f0ab23fa2404c6bb1ff520164d5822690071a2c2cf47ff814e1f9a24dc49b10a91fee34d8f3e8ff31a3c09147f7808a2eea3fac14d0c723f6c1f182948fe3116c82e416f827a05ba3f7c65d1f211fb60da8eff02d91fae05c80208fd3021c046868e8fcf06c4784472d8e5a0c323efc047004102ae4a1895f12f202ac4be47dd80c6428a3edcfdb17ea18d21dbc0f1076d18c624c91948a4b009c02744dd8a4a440a1fdc3fb003d118e87184dd08c5005600a8630828f00540a3413d802a04f23ecc01522390eb600a83ac8faf005468e47bf802a349a3d5c01521ad1e5600a90ee8eab00547d2474f802a420a38ac015174d17be00a85ee8dfb00547a346e1802a3a5236cc0151db91b5600a8e768d1f005473a4021802a0082280c0150a0118be2998fe48c2b445479545d5976a2ee40d245cb835e0b42160c3fd0581171e1be914a8b3b06cc74d40b7816e011a2bfc5bd18d908ce22b87108227044c119457d8726459a1b5c58b06d515ae00a8d608acf10e47c5448f8942123a291c0b9218913fe3448bf882f31a2c0bc44fd8382113427144f980563fea279c18d05a5119e088913088c306bc873445f89520dd21fdc4dd0c5d0f5e1338cd4878f163410943b7802a06f407b8f470bde021c06643b58cce197c7c78294868f0a54148832d8aa2198a177c6190c3619e2176c98d09222d4a172c5f50a510b8e19686a685c312743dd42df98b231cc2d78ca4858310041f58de8844b0ff41fd83e71bd9077e0d681ab035224020c1c4b908e905e60d88f6e81a7358c5d683371ab903063478714803f17c43eb401581820acc069801f018200541a384ff09e6))) (q (ReplayFast.packedGroup 6 0xcac34b83a91d4234c469a8bb90a9e005c22f4d5d95de282415089f886d70dac6ae48af915e3d7a774c2230b2e3ba46254f6b993e0fd464a4cd587c6316a2d5c5ab1ce9212e425912099a33454661819319a932fe6688cbf1a1a064c6874009871a0d4c0044dcb9afa374c3248dca95f312542448af905660a847b5885314052be650a8b350552417c57c4fb98b06451a7dbd15f0961321e64381fd194d3eae47a834712c9265e61c8201132d3a9e49682ab13f1046608c80b92191396e72d8ea69de73ab4779916c974f2bc45d3437380d60dca5dcc7ef175e3a845dc4c4ba1ee312a6e7c3770ade37261bb8547097231ca6accc631b0235e43b68d5499c7026400b8dce99bf01ac0d24c7b8b76212c1314be79b4e372463d8be71ab1335e66b8cdf070e0e246e54cdf99c60e1466f4dbd84323df2625cdbd1b46355c8bd8cda97eb24ac03e88c086db3f1c82f836c97d714a462549fb89721eca1bfcbf5075d0dee4fd8bea86f30de41bf838506f536de041802086f336ac6e583791b6d2f9e0148be69f4b0af415489729dd33cbc6d98031228136860cb80468a6b3ba429a437f9b4e0dfc6d04097909a025a66bcdab1b4e0e2c66b43df8b720f7a2d6c2670b5920e636990c108822bf241bc8eb107220da3efc0730f561f7a6d9cdb31b453e4e7c9808100fe22ca7c9c99300f62432622cca7040231127c8c16b01353e3e1d1809a8d3306fc34c82d283df07bc1094837906e23aa7c6c11b06422f0429382768edb14242eb876c96ab164c7c64b45968a2d544858fb713213e3605d82129f1712d41d2809a9f0745441d443c783da0f1a33cc67909ba1812139cbb504e53de62ad8b209edf053c0414f69851a053a7b2c3171de93d5603383a4813f445c04f8b949ea71e7c7a34bd597aa33927a4c20f215d3d1e2ad859a9e7f15ec7944d4d9a9a368a79dc715077d396e15782bb12e90fe627d83f899f32c2c15a89848da733e43698e5a9da33b441934f39854a2be2785c3a9075e462426c854e99f30ad472d4c7398e633e47854f338db2084a1e3c56b078d123e24789ac8f77283c3dd8a389c33389c6bf8e19045e365278bc89f141e0ad44994ed18ebe1372727c593217d371682982fc99f30e1c67c4d3d8b4a15946a8436386260d8c280463b8ac618ec1af416d832a05b2636c8a31ca52dee0a3847a8477051411d40df81be3b4257dce4f15f63712431cc6d10c6102c5bd423f8d261782071c0e301be34f411f454f8a96153a788ce1f06fa3412785cce907023762773cde11e16386a444cee71ef904f609e88889e170df46804f099faa19e2077c40d01dd3b9e7e080d888bf117c1d74e4587de391272dc96b054225ea1fcc4f10ad1094638a83c4831b249415589d882db06340b640ef84a203ba0bec3f902f90bae24482ea831f063c78543ad836a0eb260ec55b183935ce15c8e5a83af149c0eb47d5844641fa2a0c6890a8118be342862e8c6718cc6b946bf835a1f5230ac10f21a113a62258614816f043405b422d8a1e08b216ec4e905b901760e4805c83ff07fc35f4edd9646173458d44a59d3612944d64ed79c46286270ace1514212db65b68e329b6736cc6df445f88be0ea276ad18116450dd61ba83a89bdb2c7c24f8b2a98e7386467f837d1bbd2dee1f98c731bd92b7e5bd827915bd2b5613f827b15a936d66df8da3070a36ea1bdc37b1b693b4607181a49ae708e41494af788762d72410c821170502ae5a780ab05561a040d68a5f0ace2bda4d3c94f07ba269a239c5b908e531b66b98c6d1e2e218a74dc4cd09323a6a41dc43f088a20ea753c955056a2a6274dc4950f511c06340870109a93a5664c8ddf067a38da740ca09144e09fc4ee4e7d944e39de504827d13d50f0e1e186789c4338844ed4e7597e640d272dc2af20c1394e49682b5141139367b58a149c9300bc07c809c86df288c0608a08811b01bc1b74087810e02340104e4388d612c2715c761003d38467088e2b1446110c5254e2b887e11045134e23856a24f2710c2b51249385e0608a4a9c2b0ad449a40fd81ea03f40104a439c2a290c5258437147d290e70b84331485385651e8e151471387607d80f30041361642d889c8fd3158c2b28d848b0b04843f490e48b07160c2c285c11e1d385e2208e15887628da708ca1d147a111451c484389ea13ec30288429c0713746704df99412300c5114daf872640da57ac4951b5d11e657a82a712f50c5e18b831908f119b60cc866c904b12244124df385720acc4a94de980263e826e7d13d0651353e6a78ac8910b0a5c0a288850525367e31c8fa09b2314446a84989893a26226c2c6171681358e6b18489094626e26b1cd6316f935de1a584dd2159358e2418491091226b26b0cecb1f76357600b83289aa3212c2ee4d4f8fba3cea2ffc5ff0a5123fe28085ff11fd35367268dba9a7b0b240d24d3983fa3d7243fc02f108d0bb643f82ec9a6b199433b85a6994b01143708ca506510116022811106511a8629086a1208934c632f9056999713b427b85dc86eb0dd423783ae82fb009c0be4cc999620fd46514c3d8aa207ca4b2c2bd05660aa44b24bad840207f466448978106225c0d24af1840207f45788bad18792bc610081fd199516ae15e85aa93f727ec1548af095df0acc1548aee9a4f15142b74d23839a1d3a68ecaab055e) (q (ReplayFast.packedGroup 6 0x8843f78db31f8e0dea35fc56b159116ee5f68535972e0cf460a447596162d0c13f8aaa88bf34c47a143e5829a457c11b8d9e87333bfc8b24269807a148429a415b87ca3ba2069c4310181007613480d3003a0e64111822102b50d8e28a856e82b743dc28a856f0a923d7477d81fb1286344a069c221003a09a42d280d31d463d6c25b85150ade152482f90f081a7088400e8269073214542b7854901a63c347df8eff1ee2054e6e7837a81a70e64134801d01a614542b7854702a608842d285bb08a212e44218c7306f5054e111812706a2063c83788af22a62d12069c269003a0e6428a856f0a8e436443e401d844209a41b18baf060a43dc11185650ac640642d285a3073240944fd821908ea117c4e3892b13d20b1405381a902a6034c3d68e15201a130400e8f4a81a7406422f892b055627dc164815b060a0cac708889f0d7e0f0c069831d18b111d65d78305065607ec03d8f5d1efa3eec76583a7002e0c8c23e87ad08ea227a4fdc36307323bea451c2eb223d227e5d88e4c904b3b4400b80191edd0d8e11082690aca158c80c8377073221f41b185bb914639f21b1c39904d2088c2b28563203208841bb887d0b7608642d285a31d460d441a5843108a20c1481286bf00f625946f982c91a7a20947df915f096a0e9c7be82910c660d8c8c4482592ca0b2463d82630cf20f8c4fd45bb98da15942d285a31d460d441a5843108a20c1435f8965059234f441285bb07c63efc4fd86788d7f117c8298e15125627a435f8abf1e9520964b2889f22be12d44128cbe93f7259444f8639096a218a134cb4f04d21eb42eac697188509a65a782690baa0e6411189fb0442344c779894397ea35cc4a1845f00fa312e7868925054208c449449fb969e09a41cc8221043227ec1cc822306f61f6c6258c4d00f60acc4bb4c4d974e3df425c864f08fe3434676833d1899312e1598b1e969f17545a78ea30382312c1108e811cfa073c7868fbf1d51312e5a78ea30442228a5a7c26904422d3c6258d13925e0ad45054b4f84422d3c4514b459e0e2d125a7cb4f04d2312e1cc89fa985f0af46f94b4f84d2088425c8b4e97cf183c3088d12969f0e641a8845106f61fd43e28cff040238e2134c39904d20eba22fce2304fa375a134c5d507322d3c75186970952117c75087ef1a6234d414183a91e1641f47a1822117ce39f2069c1b1097a35cc4ed89c71256283450c82c5014e1a045e981530556160422287750d5627dc5e38f5710a20c14069826913d1250e81288c11f9a21448654475856606c44a1847512f12ec615982bd12fd2d3e23e85d50732088c69883a91e860d4c625832b175e0c1411082191efa34cc8129053036212d4708836120be13446178775169e1cfc5d84d339eba07ec5d34c4b9a623d0c1cc83a90fde17541108c4b1cfa08647be84b508de2f9a625c39904420ea41a98d311e861fbc23e85d504460d441a58431096a0c141b0846f04323df414b8be720a6222c61789f7055624aa617cd3321ba1dd413e873f176227b25f3c29712c92b8e74d919090fb165c62545d58baa0e64774476d9afa30e22eac39907c911d6054917487cb165c1bb8c4a873321f41cc82230b4616947ad809b0aca0e6c1108219229e42540188ffd00c6018489e847515c641bc7df829107ca358c7d58839218242e45648c0f0cda3f421f2c09b06ee3094600832b06a242b408f811d159213dc2ea8bed0cda3eac8608d2d1fa20f943b68c2e95c72f9c801812708ea21f42d18223229e44f47fe8221013630941cc8d63175e3e34191841b1a7a218c5714d63a1e2228c4288e7c97cf049c801847510fa168c111914f227a088404d8c2518020e642d28451069642b469e8aff0a4e218c7a18ae3913e3f5223ac87d0446453c0308063212a088404d839b0aca0ddc1cc85a51eb6165c87b8be708ea3efc14890f112ca39341a88fd10cda2b2223ac59710fa088c04d8377073243dc5f3914f00c608841cd8c01024e400c63682210b4a3d6c2d184511a7a2bfc23a88631ac6227c7e8487d8446026c1cc887c95132cac571827d170521f67aa914e8733088c04d8399074634d411082231e021fbc01788f51f3e0184564835122ae0a5c87890b910fa43021ccc22301360e8c1cc887522a61fbc34c8eff024e088c6008c251512425414b8f8b0f5a1a5c62190f09f1730948788baf0646106c23d8f8a95133a8c22890ad09ee3e8425a4891912223ac552827d15112fde3438bf70d0e184a47dc90b11ba09fc47d4a8791d62a7c13e8a86a0a72854525827d13e10f961f284b5092a322241ec083034a20f405a8020a09b020c0d2806900412246448827904fe2baa81bcf8908b92b7656e8b0b04fa2d0a81ac4ff124d40963ed888aa0471a3c0235019976a3d0a7f2cfcb21a13f86110888e9fab27bc51e827d141d39de07c87ec98071a3c7784adf892e300a542cadf15092b565918ad51535217e034885e950b2a144754df9944e39dc6fc4fcf96f2084a542ca8504fa2a62730ce611803004c6004fcb8126022c3474fc9823611727afc11d1be321347cf48af915e37c2415c2231ffa453c6128b5b227a20aa0bec60d0a0e05f2671c03119c5313e1938c4f19c133be20f8678989f005c0a74c4386561fbc7508d3510922eba50dca1b19de313c19c8c4299df0cec19f8cee88bf) (ReplayFast.packedGroup 6 0xf042c78326910b38ec3058e36910702d438a8e9e903712543a947eb90361faa43ece2f1c6a0fc471243c5816a0f120a3c14703ad0d9601080b506c921e61978c6890ef34bc6a0833d18ad21b621d8aca9097408c010482d8caa3c9a415c5f1225d1fae3f589169043120c5bf4819835a135a3f5c48912391fa65e584a317751f1622b83508f531f4c4238cdd01fd0b062dc82c0891f1364784448596c22bdc5ac447f88fe121424742599dde419427b8880849f106c1f1424d849a348412c8d9a849b09341278d448dc7411401286e31ff519de85c867706720cfc64146779bc20cec64d463b951e0aec8614625858e0b242d545f5856a263a2f9c2bb132102d605a87ea8bd338fc6f2833d193d17560d891a68b8b17b4819446b888610d45c441238246059e0b381610349108e62a81a7208a345a160cef508d6108c16045bf9bc238a41fa8e3e8b7b301c5f645839036239a2b7c5bf1f8d0b062dc8eee8387070c16044a59cb237dc1fa8e46844b34ac64283f11919070e11284a5080e070a252c2251c8a37d2250c2af1e71123e23f848f0f89121e2418b4887d32c6c1508b0281cf417c0738486858320b41608dfb07d2392a243c293052216f46b444858f8a121c25089b888eb389c71d83f51bbd0dfe24489b886f308dc4364245894a1ea20f8c1f1168d08be6bc8d8b1bb208bc6ed42418cce19bc33983c283f3151c43c40e381c609020f8c83b1041070e1f88de682b71bf4778413f82ca225200ec1f10b4604fc0f8801d02a73ff483187ec803b00743688691027e054c0ad81f1038618742f985f50bb21164111809b0a2a2d046e4837a83e30074348815b08b6114c0a9813f0da207e433486770b0e162484b884903e244020fcd147003907c66438e748387212c8379002834f354c6f58d4b07ea34da0a9c153003a0b2409f86912226069c610903b1e1e4554442854906c5069e0a9801d059204fc34887e882a700740ad8459027e444c11181530432206425881a7036a3b9483c8031188245545f441a7803a056c22c8153222604fc10c881909621b4422d84530d22088c04d8c430f6633e20a9c01d0d22054c10c87ef1d42169c7e3907b06fd054e00e815b08b204fc34891131a623d0430e881920f212d41d7413f803a1b440f8813f02b611641118691034e047c08e80f904c2404c30e8df10be617d42ec851502a5069e00e86d103e204fc0ad84590446160c3489113200631ec0d3861d04c617d428a81c30bb2042c8158ef102a5069e00e858320061a4463d88751dfe1b440f8813f0aaa056c22c845b08a6444c2e2861905de361442d86250bb218ec1728f1f17820c8c44b8ef1002e00640d381f7048a227c4b28d2d15f21c020f8c13f003a07c434881f90c3a17cc2fa85d904b621dc2a4891483f309840f8c13f003a1a4477f81f10c3a45542fa82970a2a15245ad41f1803a056c111858305921a4430c8d3b027e216c2888eff04ba0a440fc81f10fd907e600e8583027e15bc0ad845908b6114c25a882b1b7a0e9a055c0ab05420ad449441f198823f9484a41d7802a11ea0add183024d04fe7dc801d803a0de407c906303ae00741bc80f902b60cac23a8f7309da121409f85d508b904fe1bc801d02b603e40eb84751ee613b4242811d09de086407b80f1036a046c7f081f10bd204fc0a081f91a6507c616481f115e2220c5d345e986561d3441e8f19190d121619581b517c23b3c7368ea519c231147f0447583ae088400e837901f2178407b80f102b60cac0da822302d6057c10c8ca109da13bc278866308ea047424282cb023640dc44a4485823a0cac7f08385190e20f47f68bed186207f45e883ef179911d619581b517c239b47528fe119c2321a1c2c87d150e09fc13c8ae686f3049c0ad832b003a400c0da8eff10ea1d3481b8ef106f20cac80e8c2d175d0de600e815b0656400c0da8ef1021a43b419586971771075e87b815b803a056c42181d682b7056c00e822303ae03e42f08379090a2d342f4895f044211d474088fb00fe3454687838519e5257e07b80f9036a088c0af80991bde01844398a848bd312141bc801d03ae03e47c48221150a3f24736448586f2075c0ad801d036a03c407b895f21e63a8c07c85e104461fbc6988d3506a23d0c08e88950f66449434c889103a213c47768bc5090a38ea1bcc01d03ae03e42f080f701e2056c0da822306f20ddc4af8b4d0bd10de64e38cd722820de24e3c5e1224a17a66e98dad1ba2356c63f85050bd1257e69a834b075e057c0458db6928728741598b0e83af007477c815b803a056c0eb884381f2418a0ebc15b200600740da8eff10ea1d3409381d7206e3084754901d0c0a43b434b894283af00747789003036a0d2c754815b108630840eb85a5128714544af4843803a06d4111815b20063bfc43a874d06963bc4086917910863c74256839722a616946bb875f2159210e1d1901d19c5056e0ad8221003a06d46988d351e86210c07c81611ee62a14276834b06a2020c56486fd016a42b2421c01d10861fb243eca8715ae09ec597415b82b6210e110801d02d6058c0188ef10d1e022c033806510863bc4086810b200606d443a874d1d52049c3f791531f8e21f47518aef1cf921f6218847d10fa2bbc6fc487da15a12c427b8fa0908700740b58ef100621a3c03280670116))))) (q (q (q (ReplayFast.packedGroup 6 0x88c05f80ab201200c47fe851521be087c3ea8e9f029e0cac22d834b08e241bc12d8f0d0c6e2b4487f8377215a035c01d889f15fa11e409589c7080e35c471f8671193d04ae6ef812b009a326223cc1a713d634b2238c1bd04460484688901b0089053e51080cb01563ff401890df037a088c238811d20de03cc12d847908a6404c8aa8d4f1592213414983a3029e0fe47604479944202ac7fe85150eda087c3ea803108e2096c08e9009037a088c56890ff07f21a742b4808901ae1d3c70386010b7643c2238c2231a2215b2055c21f0155038e4af804d1b4502ae51080310156114422d80cb037a038c2388479023a33ac7248067097219b423f8c0e88f302fc0de8a21019602ac195845b08a2038c0c18471039e085c12d80f3069641bc08e837701121e54291831b01ae11e45648bed1d8a30cc5cf8b8f15f911e61bb81bd044602fc0cc869d0b2a2bf43698ec30b7e33ec6198c9f0c1a257a238c031082b18944234183823a44cc1a286ff01e60224703879481c7032c0de80bf1a22038c12380310f7e019c68886ff20063bfc0658217039e1054238872d16fe060a238c4b90dfe06f4427847f0da625944318ee11c31105625c82230d3a3bfc0de86330522220c2ee89fd1e2d069e23c8d2c81c71bfc8018eff1d520cac83c8ca109e2038407181a705220a8a112d05f0969045e6888f58815728840de822501560b2c0878ea91a8e17e408b884d005e1052055c22508e2114c10b821f1442032c21881bd169e0474079826104b63c3c8aa90130526353c564884d029e1794636896501552d3e0de81211a2204347ac8b4f00ce348a5a7c8fb06462be2238c21f1759089610b821f1442032c0de822318da1f443b68bad08ba2ebc20d841f044a16ec3a642258fa243b412d906f01d601d403187dd1a46046434e889f0d02227c09685e921ee089423e84b50f8605344b08afd0c1a16fa112c199074a0894238854f17ca259257fc4ed21592be65d78c6c944306f406680af015a4394789821f1a0e2eb24fec1212006218c08585948fc3363c7008dfd1aca064c6d54149823a008c564814910a9142e76285050a1637fa2d6c33d1962317c6518c710c1a16b214fca0d12620a7c4fe476d8236444c22e459581c2165457f44a589f60dc2211c27d1419069e68b8c5b18aa069c00086b10d723a1c3c98423157e099c3f040ab8156227a112ced70eda3f541128af9094a183419e8dfa88f311e41588960943f29242998a4a93d7030423c43fb93f228744f58a1f07f6288206bc0d7169d2eb66b98bac811f0224047868e968b0ab415b897495db3e545a24a8b84f209fc576486d90da23aa446c88d15152eb66178e2092cf3a9c15e82a912cd0236237808c974f084c5aa90a696fb199c32e8cf681bf0b2c43980df16f92e5e1598e2296fb01b47b4487b90f62a62029c53300a52d3e3198500968b13d419048f38bda23ca23dc47b1b422dea55dc2af21a92ae634084d695572eb46c14aa986223cea518cded09322c6c24a8dec93ff17343dc491b89624144827841b1f4112362468b7c827f026c017813e90b7278415289fe8c031514677885a859b180416640739d9e063c03946df8dbe23aa3f5c67d0c991eae5558aa48e5b332c80381d68dbf239c21d88e28a9b14a400a436d86da2b0c24f8aba86db126424a8ab881d3084c074886a827b110421b89b481eb05d473380f50279036606c836c83df0ae45f940b981722aa2059c0b303dd08462a6821088e301bc23843e5994a0c921bcc2d90e5908be117856d07420e8c7fe90a5184a0de4181d0ff215908be2b6822f068a0e4c1ce851305f2114422b84310aaa074412390a50dbe08540df909305a60fe485d87ab0cbe3b045ec83031f7e246c3f487eb06fe2b04251807b07c9246e67f8d7f03f6386236fc1d120fe089c4778fce86ff1b7c24a837e845f15b411783a70a8e210e28a8568903b3f442e9c4a312710f964e68a39147615ec7e89090845f2d140df83f921fe0b4c330865d0cf608542288457086215b41bb832b0aaa0e5c42184b517622e9c1f28f670a2a0d2c0e683050f562f647778fbf22c2051c01d891b103a16fc1178c771b4637042e98ebf202108be5dc8b4f172e08ba48dca3112362b045dcc1fb1ab12e9e22883f9174d2ec61238ba78a2a3dcc0e88eff1bd1210e42187ec968b089c5a28b7920c621d25cbc60d005614248088c9e971307ec7fd4a319476231404f8a308bf717ec77a4b858b260c5618a836496ff0f8c1314315862a0f125b7c49d14710de628a839b229e41fc8be423984720de248dcb8312362e142ea8b6e960f0aa45834b45968a089a5adc925093a278a5a7c93d146a292c4678a4d0352469a418c51510612d1628a88ef20fe084a11ec0db047915be7328dac847b304c2b7823c968324ac49c893b0b3a2292587c07d11892bde6e28b5495e301ec4ef4ae780fe22a2108c2111e3107e60fc8cdf22d52b2e84c8c13021e215a55fc60d10c92a4654d82a11521090632f8240955706c446d490584aa38ea308c9051f3a183c3088e3e951f06c47ec4a878a260d424fdcc59052d271e67d8de092c325844d8827d12f508961128c8892bf31fc63a83f518f124763d58128922f00d442348838c6608dc44143138626163c1df447389ee19b42394915888210dc5b148fb9d3e) (q (ReplayFast.packedGroup 6 0x24c21aac5f90da224ac5d682a106aa24a2196c3cb126d0c3610c893a83ef15ec0fb42df9ce6248a0ffc1ff127a0b7c496830d088a10f449c831d8f5a24d2186c30d1276161c4988223114a0b7c49685730cde0c7449c87ad126a2ecc196431d861a24ec2c489230b0e24c411188a503fe24f416f892d0cde1a1c7e98f570ef21dd43d8873f07ba088419b892b1e8640d2186c1ff127a0b7c49685730cde35243d1877d0e8a0134452830d098a2e5449a83051f5a30a4218813b127107fe0ff82ff96a224e20ffc4cd03fe027449941ff809a22940d882df125a19842b9866f05fe24ec7648f270eea1dec75e879f230a187422989351f6224c42c9858f0b16248c2e080a7173a082440789250fce0a9402581fe85ff01344528587126202a42c4892303620b7c49685730d0243342b3830508ce24d216fc66105be3cac49c42df876e0b7c498804d114a02a40d882ff063a031216fc3b1076e0c3416f43b7a0b624f2186c9310b26248c0538587127615cc33783b7127206c47a8830d125a109c4768571126a1dec21d8f60876f161c49d86610ae619bc79590db125a24d421e8d490a661e743d88f43124e13fc375892a861b24c42c98923014e161c49d85730cde06c47a8892d11da24d421d8f6122e61de43ba877b0a561d7475e85710efe031c01e8025009e3d0c35889270e4e0c347a5431d863a06c417f8cb701521a1c2b98f6107721dd439f83bb060a00fc7b087790eba016c012866f0fca1f8c8548935126617ac1db808523461aea1dbc66f053e24ac060827d065b3d0c493431d888224ca17fc0a90ae619bc36185710e7e1dec1dd8f61060a10ec854893485e30b1c49a42df809a2292163c35306c224dc3158f86853f0a7c153c22112750a7e02688a509321a040d884d50ef61e7c40781f7842a248a0fac57b124507c60f88b47107611aa0ecc68f03ed01a608e80f701e206d4034414989de140c08f811d05ce076407880f703ea0a9c034c1f7002e01a41d6814883eb0b9c0ec80f920c60b9c0ec85030ac232c40fa86c1053d07d62b082e70e4a0bcc01581f4853f140c2b08cb105ce07640a881fd09f207d6163816b0c9632aa0ecc5030ac20b7c277811f023a01346f882c700560bcc38d87251d223a1c36082f10a2a32c40ec82a71ff60aac82341d9995e0a7c03681f5040a076463042f18a2a080465842df97da15845d041f783ee07d42b58856858f314c2b08cf2854f35ec2b08c64853f3c6c564429d921601ec4c8428d8a662bf2116c31d0859086e2af8f78842f13bc7b941db8ab2395c3248e50837b31ac6cb833d1b1506de32b8bfe834f367417f4193910a38ba0c1cb97057a260a0a7c55f186d046670b8a1881c745a42ad8b6a81c328342628a10819b0a7c0668969053a25e2066c2a705622bca057c9dd054a27e2056c41d01c1024683e8290810f14840ed404d81c641bc08c804d01c603e4163913317da021c29a9100810f038c02680ad20da13c407c91330446024408c866501e23fe42b6819f010e381c1658673058e0c64777861d015e36d42de8384815f0b24163837a815b01340de80cd21ca02b4057815a825713dc48d4119809a06f407180f701e20edc2f78fc3021a1f740db40e3809a06f42c2408f87ce0ff4716404d809a06f409490e501c604640478f5882330134071821f0cee31b2071c1bd009a04a48728351011e1bfa065d0750bb9032626e8326817f0424415409d892a174a026ca210196027480081191a9e2b240268451089a085c7fb8fbd1efa0f92026ca210196027480081191592353c10b8ff71f7a198c7be814d09de013422c845b098e433a026c09d1442085c33184f52002032c08c81bd023a01947ca86e1009a115c1908e06809b0464510809d2002032c56482171fee0534832866309f60a340de811d00ca3e547be832d1f7a087c43f8247025a353c1bb86e1007603ac0648f4900ea10c405f845d20de060c7038851074a0c1433c847d0cf6013428580e30256378485a8c9a825704ac85a8c9f05be053c116412b9abe37940c98d8a81c7355c63b8da301c60bc2026c7e11d8a01346568c7d199232c416f822c8233288404e806500621efa064ca21013a400406581bd019204743708e07037a2884065809d200203245648d4f0dc20cac09587ad083604642a981a704363fdc7de83e58fa2053486741a79442027480080650256114c20f87ad1e92088c10b832d19a5053e2df860d034e053c52541a7899e1f0c3ba873f134d053e4de82b1167104ae510809d01960cac10b806515da198a064c32b144202740328f49019606f406481211a222ebc088810d021640040328bc1185a1094095883f15ee13dc7718eed1fb6123c25c412ba00201943318f9509ea0f92064ca21013a131c27782170cc502ae5708b6104fa2c6a04ec09d023a288401780ab08ae113406581bd0446032486f8ad121fe02241d184e10cc2199474f80230642381c01040c9843e02ac22b8c6d0156116404e821f023a032487b906f0bd22eb46b9825b04e204ac07386471c7a16b46f1412b834e173457e411791f60c8a064c0ab08ae1f4204ec1bd043e02ac22b844d144202740908117021604343ca80c917822ebc22b8c6c813b06f410f80ab08ae28840909003022e34440188ca1013a13b4265804515f102ae51080cb0862) (ReplayFast.packedGroup 6 0x2c0a0edc1db05722b12164ce6102ca00bc04587d68533187c719861105310676017819d180203fa0cec19d01160594218802f0fad0676837816b08623dcc278913305fe04fc815819d1596044430f82c900ae216c15186eb057220da164c2c905210bfe17f830d809a3fba17fcd3505d7402400e42e98d4a4112164c2c90316065c0a0891685332d5c2ad8a2683df07bc73a82a905662a3206cc0d90532049a0b7c39102dd0a6606c9182825b050411e829081b30504164845908a60ba409680f101ee2b2405a82991f6e03641f182fe85330ba4026845b025a03c40a082c9159203dc2b590e9023a04fc7bb801d044d04b61748459053206d4175830d096218e4026845b08a604b431a88891f8d0c3614c82e908b212c41758453036a116c026845905d204b431c863522b20da4422868f00623c7214cc1b51f4d04b60a082c907c60a6409683e11dda18e461a8f3d09ee3384444429987c60b2472184b108d20a6417e821119c2020c27a8f1911f508461df821107810bae18682eb08a60f8c16481b522be213a186c2e908b205040da817101b20bfe31a84b085d7067477842e985d206d417588451f9605045b342f18fa20072175c87505d3116c0a082c901e203dc564856b016a0ba4256816b05d603e4429911304790bae08e81b520fa01a442f8fbb09de3e0a174c0f702820b2456480f10ad603e40da8ee5068e444c11e8c1309f601a216fc04d11890b2e28086d901650afe44e8c210a860afc80b42c7809a3e4215fc5111a4e0bba153c19d027e3d1214fc01b002207ac4354097809a047c08e80968517145c263427982aa0122114c11f045108ce02680f1180108a60268f5e83ff013411341f78dfe0072042c0591d061af482382ab010907d637a8ecc838702d42d0416f877e3a7c1a28f44825b004c00c902b02dd040e799822681cf2c3c51440df9f4626f202bceed038501264998057127207d449980571272037c49d8ea3125a1a5c0ff8443009224bc8ab8f5b089a11f425485cd126a24dc2f5862b05d6039a024c93300ae24e406f893b1d4624b417483770092001c64140e790521faa06fc93300ae24e40e08049009a22940ff80df125e07dc4958103127a039c49682e9088614cc02583431e2a1b2413f827d0e5e1cc44988923124a249c386879d017621cc1098d49025a3c340ee8655045208c4145892883ef07dc4998057127207d4119853301ce24b2119c6851266015c49c869b01be24bc024859f0f3a1cc41198f2b125908ce17484430685037e49980571272037c49589e7125a09e4081893d0d0a14cc119427981be24ac4998057127219542bc857b1262248c5d18fc105fa2d4476381c5231a24dc1828353127a10c423e89350796118a119c93300ae24e406f892b13ce24b4024804d114a167c3ce87a30e621c3c3a28103127a110c1a0830504f224c40548f2d126a173411942799266015c49c81ff038a46341df847d05e108ce39887b10682184c18285e71851037e073892d009a229449980571272070402481ff16a224f4221853300963c54364827d1262248c4938ba30176084c06f8f0c809324cc02b8939063a012449d893301ce24b4081893d0a66173431787b50f3e08cc49785590b3508ce31787b70eae1d842218057127208cc13c89271e86197c7ad427980ae24e400f8f4d126e2e8c498423380ae24e40e084a9046624dc075801f1d52249a119c057127211f4254832d081d040e499805705fd039e499805712721eb449a8233124e039c430893c81cf015c49c85cd086e279c02688a5020624aa025c05308c10126499805712723a8c02688a5125a0124025893300ae24e43d6893300ae24e407381f596a224f2073c93300ae24e4751892d126a10d4260822112561a0c02688a5057e1f943f185cd0bd60abc49280e7126202a4183821912460f742c087410e8e1d0c362875d0f621bdc32d84130c2613cc3148627079e14b42988eb881cf24cc02b89391d4624b449a84350d2e070402688a503fe138c7ad80e7124e040e13e87b881cf0b2c75480f301f602d41e28ac922a611bc78682311049015e02688a50362133402b8431088210cc21f893d126a24b42fb84670222113c182893101520274866857920ba24ea02bc04d114a06c425e87e50fc6039c49d868115721de43ba877b0f021d742b887170206249c0fa8923014e088449587190b96122c150827d127a1a444998057126a08b62fb84530c41015e01282c302120ed47a5801f0d560f3c01f805683eb039c1864103820624ac1578c4a82070a9c073c0e7124a0abc4958215009a22940d88eb501ce2494157892b053e040c3bd85710eea3af449182df0af63b3405391730efe1b8c06240e78206249c073811b1269039e073893d0bd6040c493804d114a06c475a87750d1612f40fa892b0542214449441f584ea085449481f51fcd040e073893d009a22940d88eb50bda1dd43bc87b10d1612f408189291fce15ec11641038ef21ec402688a50fca1f8c081822d924624cc2e68541042a24aa073c04d114a06c475a87750ed21cfc3bc875d0b2e13343f287e306aa249c368892b168209e449282a11252040c49182c7126a04442fb845308ce412c18280e7172a07b4498822d0b82187a163c933013a013445283b5003e0f2449b86351fb60d4c25c8f31058e))) (q (ReplayFast.packedGroup 6 0x9fe0038bae84d706ec0fb40ad81a6115c0dd81b5089a09fc23584ed05f602b426c84ab04d62bdc026801d100909fe0da815f1df909ae13f8321084a05043af419b809a176a056c1b509c219740af80d308ae11340dd812110ea3bfc0868c2d177e2f0427a84f711f602b423b8eae82bf034c22b81bb036a03e408e90e904d605840af814102861bac0cd832c84d7034c22b80f701e211340da8467016a09fc06981bb08ae43a407c86eb175e44020fcd1250bd234720cdc7b303f231ca069c0d3037605ae37f8350824715ac11340d3978612ac0698111024609aa069c16b16a20a8c0cd80d3102e0b8421b82af15610b8615788ea85470a8c069419b8336049a151c2b31439066e0b580f901a60b3c7368b5105a105ae0dd80070ced034e093819b0dd606ec0da80f902d6058487480d31cda0a8c86382e305a32a146dc42a388d6007480d867716da2c2a0cdc6eb033509fe041832284d710b482085fb0e3d048e08881b5024a048c07880f702c2010c05a84cb054613dc77a419b81a62d4459940d3836a3a92025c04b139a0af44a480d905522982025c19b0a82066c0698a791d46012a069c26b01a60b844a440d381a6295415689cc81a709ac07c80d3024d09ae0cd854104fe29f20cdc1ff0096279c53d8a79009a23540d881bf009629f48798a75087604ec3bc877b0eba1c143cf8531048e27347a38b9b057a156c295852f0caa15d44a480f90c2a434477f817114ba040423e83b50e020aa40cd860d04d5012e5388a7d009a23540258431088a29e40e0915714f61a14299853514da06bc26f847d0a5a29cc2ac82b50b3625243cd87a509561e9c38b8a7705a218ac307864c8a5b12bc296453594fa29c40258431088a3b1c53c404b809614d453d8a7d14e229e44e68533009a23543438fd31ea61dea2a0c22114d9012e0258a7b0a6b088453682b31399012e02586eb14d914c652a82b91399012e02688d514e229f4025827f84fe09f452a8a5d021e4344296c2b51291149e2a882ee8a17089c0d5c5910425064602481ab0352230204bc191012d140e0c8885e854f064415342bf83220afa064c191019102b60c880ac8a03064448b41238322048a27fc1911b2107e60c881f88583064416041678322059a27cc1910f510f7e0c883de89e7064462744e38322228226ec1911129133e0c8904c8997064441e44c5832231ea25dc1910cf112c60c88cf0892306445be448f8322153a1e1c1910785122e0c88d5088ff064470144798322225a238c1911aed11ae0c88ce088cf064456444658322226a231c1910c2d020e0c88082889f064426e435f83220d7a177c19105dd10d60c88854885706444274429832216e2212c191109110760c8874c8047064401141a58322069219ac33f0669104e12f873a86ff0dfc24884a30975103e026909487e300fc2b043e78a662aba1f2c0111d1d0f864b28049056a402a0dbcf510a6606da1e8c21514a50c3602688fc85d306440da8464847f0cac40a42119f823df410841a3809a22ba0cfc23f09c1039e7c980e70091066629082e8832306443e8830c83230f440c890090619064675d8ff1061a144c01c81d11ffe0c340cf81a3032206645f0812101e60d1409a87de87a301347f8430d803a0c321e7c41b203d0f063069042877700f41e0860b07750f0619f852487771e4443243b9868a2fea1dbc15519d10dc6023879486ab0aec4ef420b8af6082a1a9c06b016a0dc217fc04d013508a617f8228868f03e45654343809a2fc2059c58d01650d060d9804d151d0cb655d8a90864b0b0c33e85ed0cb50c7601b8e7e8593255415e89dc854710ac214852706490a668c78300813b012404e8b6e84b3144c6d7423395c609120edc31d145106767f5842682cb00f4286833d0ac1056e13390450dca052635b9028827f0cfc1e88791205104b66238c8306fa324a034cb55221e2e9a01dc2ff00d208a401d4117867a325201dc03b00d241bc08b87d11f3e00bc47a81cf0992019c12d9095052204b430f912d04b23adc6b3888112ca3c5c41c881d1c5d04b601d80691f3e00bc47a906f022e187c0e784c9225a019c12d90950522091c30887e91f4a386208bc0691f3e045c0df81c1007601840e79095184a41bc00e822704262d542c8866f20fe04b48568bbc825b187c1a68fad0259045e01d80691f3e018401788f5039e096c84a829120de3a9408b801d0292040c1fc813e82930d3430f86eb03e21a9c4b3413f807601a47cf8061005e23d400e8117069a41bc30f8ea5039e019c04d909504b6089c08182130cde19a42e1825920ca12a4096c2e303e20a6208bcea500d23e7c0308067184a0d4408b406981f200ea02bc0570ade373202bc0571b860fd46d340579cca0fc46d2403b807642547b984ef02ca019417f802f00d21f5a01dcf73226641bc17f819d1cc2057c0b28057025a088410a811d0da23ed4375813f109a056c1bb803b0106076c42d88f7160e271c0a48f7b0b9e2b147eb8ac282931acc0a441db9cc2059417f815f025a015c08e884d02b6020c01d813f06ee3dcc2788fb521321b440b58ffd226641bc7cb86b3029237ec32587e0825b015c730815f22660bfc017801d044e08cc35f4057859240ac8378ffd1cc205ac0b2819d1ee613c48998e6d1d4a04b402b82a310b608840ed831d8552) (q (ReplayFast.packedGroup 6 0x8844cd804d11623f5c1844325933a279c1894317887604ea189c9850dd6266402688b10d0e11147e9877b0f3e08844cd85331fc60c2610a894685f725dc17bc2b300910bae2ad804885c310fc4c942d7890a24545b2843316d105de1f1811b02ed0b3632e829484bf16dc12f8e6a85831a1c0ce42a385460cec19c8cac854737f419f8c8a84ff06d4876426b859a0b2a120ce790275081e00780170fad02c605882a2800b001419241e7800a3dfa0ecc0050f0d070e0028fe6837700141034189800a06220c3c0050f9105fe002878a82df00143c4415b800a1e120abc1b50a06076206bc04d119502e605c898d09462d2a05cc4951311017e2d9835e805b0d147b1400580be00b40028bee80bf017c05c8031173200a47708c1717c62edc5ed833d02b5001602f80b9006200141dc8f62805b303460b80d702ae100c01684c1097a0ce43b2827e82af2fbc06b80b900be130425e86fb0a2e00cc60883ff02fe0cac22487631d2e402472f8e9d06ee306c1ab8bfc800b017c28c816f17de10040ab87270f1a0014604816f17de305c28f8edf0c0e401c02f415782de055c5f7416f82de05fe02f8517098e02e20b7c0b90066017c28b832b182e0c248048e891cbe1cac60d837703ce2ff2002c0b9000a00cc02f8f6302de2e6419587350e52061a002c00517dd05be02f80b90df6304428b84c32012397c60d908917f9001600283ef07ee05fc0b782c082ff2ea405c805f17b6304412f908a800b001438d872702ad001625f84c102de0f541e9800509ca100417a416f8e921ca40abc17f182d052e19e80c681cb02b43e940b98172035e1708ba881732e9405c802b097e12f40ab8c1b0712035c608840906c61dca06bc0b902ae306c286805f029630242da8ba5098612fc60b80d717f603946068403067209ac5fe8951202a11a41ed8311169103960ab8c1b182e035c5fd805f029630245d280b9071214342da82e7098212f41e7841b01ca40542bf8bfd0752171c5b1832b09b2136c23f40d7974a02e4015832f01ad055e60b814b181202e41738ba5097e12f4284816f037630442048157094e2f720b7c0b90a12017c5d2816f17fa171c19e8b9882df0e5c2a38bcf003625420a5cba50172017c1fb91390e961aa439b876f0e420b5c60d814b02de0df45fe8547113905be17b8c16829712fc25e837706b22ff41cb913b182102e605c832b0fa22fba08ad07f05de40ba05cc2e1174a017c5f78ba9022a02e4608815702de456c5d28c1102ae05bc02f84c3097e13040e1824113462684225814a84832e94608815700be12fc26084e920e226544d98bfd0716052c60d9163225215f20e1c15700be145c26184c1097a26644d289b507020e2c5fe8c1b0a8e0904476416f80be145c26184bf098212f40b782f9038626944dc89b506c20c5c7cd41c39822017c28b84c3098211548038c0907e6267c27489a882df130c25f84bd130e26345d1898a81731bfc3e88ba9098612f40e180b902aa269205cc39100be145c05c8311077e10bc2da871481730e4405c831305f2017c28b84bf098212f45c381470b6a1c540b741c380be12fc26084a9038613a45bb8a9318120fb422b8c0c8387130c25f8155134504560ba86ff00be145c26184bf098212f48a28391095a12bc17c8b71170e45240e1811515510b86837805e858316bc06a83d884ff0ce428482f483cf1cdc1ab4187898613040f3415f809a00ea02fcc2300be191c60d40d7830e035a02fcc2302be0b0402f8bef174a0cac28785c704fe2ff202fc2c10656057c02f8345174a305c5fd83090e561cdc37f837707260d645fe405f85820cac0af8c23098212f45d28c0d00be0ddc1c9839d17fa30441ac83fd0ece1ce202fcc0d0a260b04611825917fa0b8402f860b182d017e19584c1097a111c3b18e9d00be41545e442e1880a42145d442c185d62fbc1708c230a1e0e6c135840718220bec5d482e10736308c287826b07ea171c1c38c0905820fec1fc8fec88030cbc60b42c18b4a168c16083fb982e0cbc5fd439b82be2e921c3c2e105d6057c6118ba517de3034287840104d50b861708bfc85f70bac170815f05f6308a1b1c72102ae453217dcba517fa2fbc287840d04d50bae170815f1846144c5d28bfd05d63fd460842eb897e12f41c083590e721dc48a88ba9081644ea170cc2304ff151c3248c11072e0d8a135c37d06b21ccc5ef41bb974a30441c38bee830f3334184415f809a0bac0af8c23030e06ec2b6837717922ff402f8e9d0e3632cc01d8ba8837715b41d08bee830f0bac4ae417f865e0c220afcfbd0432155403a804d02be05fc03285491e3620fc018914282ff1964261817f030e194425e89131d562dd20afcfbd009a01d42aa8659098612fc0bf81870ca206ec2b6839b05fa057c4888eab16e506ee10c8fbc82bf2e3431c804d0c9e434c7c740d78a1a40fa069cc1d13ca157c55e40ad84d602b40af80d3089a06ec02680d70956050c5eb8ff3038a1974869847700ce40ac1138eed1f82129206bc0d3089a06d4135815f04fe035c43a842a84ff06ec2b640d78376034c2268457015a09fc0af84590862013417082fb0bc2332c40f86eb188214642ef90a501ae11f457783fa85f706ec069845702be02b4135800705c209fc3fb86eb12861c2c43142e182be1fb2151cfc1044d) (ReplayFast.packedGroup 6 0x2cc40fb8a1512022cdc30182270aba0bf46a18de3164e0fdc88b80710f45049637f834a824702b407c8b130246013401d80d9036a049c3e8812108a62ebc8888bc08247088c05b40f980761c4a078c03b01e103de01d817481e3044477840c58076049a05bc0ad007605b405b90d1154902de01d81b51e3a02b425040b580762102047c03b1dee0492038c7610d8e105c0c2817b0189011627a836a8087023c43e403b8086085401d804301f244cc1a880ae8077010c07c80710bc2088407b80eb015a06d4026843105a619ec05a8acf007619148998e63016e069c2048045049223ac4f2839313b2275c4e086090c5a0a2413381ba816f013401d80f901ee2b3c021811d036a0b4c05a86451cc610d455540b5836a010c169865f1e8501c63688043808602d40389182816b013407c82fb044d01c607880f701f2047422d8453016e01a410b81568087010c17480f701f206d40268acf007601c416880f905f603c407b804d044e44cc2b580b7069a065423340718bc243cc08d8b4d0fa22a146d88dd319ca3b0c6d68c7f007e0e242b0404385d203e42f080f7036a0134021811121e63a9420f8b4d04ee2b3c54287d1007601166e98c7f1ba2356c6d68ce507120592021c04305a203e407880f7015a0134567803b05f602d408e868f1b7201140918071044e44cc5c2826882471a3c0ca8f3702d5011607b80f9008a13b40e840b581e203dc07c81b5009a04a41a281231e5e059c42283af0659010e1688301023a058419280b51e1a3d0c19485fd00860d1a0b0c0ad01f2224402688d703620b441808345023a10c418280f7159e02d400e803b04f62ae43ba873f172a05841d787b315aa0abc55b416181e203dc07c81b502c2059c04184cf0dfa08f4429806b1fba3ac4196430181f244cc1a882d185d203e4056845d03e239b416842e9815a0cac3e882e908ba19da174c32b0fa243dc07c80f7159e013401d811b0222074407c80f101ee13bc447815715550b5e19587d1175d09a666c82d6816b03c407b80b50a460ba205bc0b70759032e72e8bf91b71021e110801d05f610ac2238449039e07341808247039e0734111859706563ee40438c51187614145c9878d0df2032c7709007187e20bc62440cb8c8e314a043c32b039e07342398087019611fc2828269004e0f5c6a2447f998a0f5e30687ed0305032e0e787ed07c23bfc06540879972330c013803d009e09a435885071d0e34540438ee107ad11ce1308fbf19a214142398cc51b36099c35044738c1a03e40c1444984463402223c2fb0442112471e81cd08d63b848378223088d11ae3238e3e88930bec0e682210446112422a8ee120de111e3f7844688ab327c3238c9c88930bec2248455044611ac68c82611ae111ae07587ed04f235ba22ac4490c8e35ba224c2fb039e073400e85970892141c01286cd04d1112600e82fb039a073c215802508920c0401e832b009e1ac4743904504ce112e7208ee11b31112600e82fb004a165c2828449065609a2224c1cf039a0c0213cc20104f1111e1318eff0fda45941f04357819e099c1ab442b85f610ac1308dc10c8e36fa215c42b1b7e34a41118155040210be3f680488857336c111c1f70856022c01882230076300a215c2210062088c47a8395003a44dc3f78429852e0f82048d1890121002e125800a8783043409042a78a0e0f0200dc04d054d0046008801a810b07f4042409789e211ca017c02f012d1096118827080bf16c402f440b95e2237a1ecc40b07a502061ec88cf010222da205c3d9010222ea204cd9b1f5e3512203c0e3145d10162bd8179233201d423e8f76880706fc876401b80360194435422b84562a92200c6d111d50ffe04581b50fad07ce2a48be503e509ee1ff8adb154e09ec59d43ff95162232122c49f04890e9e3d9900518e501be25a83a6804302d4010806f1d3d0ff630c861b09610fee7ee806f80de06921f9c6890d0a285a0d3cf971809002e37c8e8704ce1b9c0058086815f02bc085c04d0076049a057c0af02161bac3688eb703e206fc094810d015e3adc093818f00460b4c33081a687df1f4433b4365806a049a085c127006e19da057c10b015e12020d3c677192e069c1b28bc087770af44c8410b87de1b4408583ba87df06fc169865d12ce3a2c0ca829504b6049a085c1bf0c7604a40df82d30cba0654087810b052a39c430843bb8be623aa057c215037e0b4c74980f90da217845a680f10d321bac0268eb703e236e43208e631b36208c057824911ba2ad47eb8a50867f0cfc1dd43ed804a1a8a1f5c5b50bc5079e29f81e687b720845c143d980fa01fc02443d596aa42c21e9c2f715ce01221e7c04d045d0ee61a081df12fd0e6e12a82531a890e4e4e089e3117645cc4f2438b815a01221c3cd3f1b76389c64c8e3702fa38ea1c0c345000d060e0c18ed686fb0d448ab856d073a44b21b1c6671d810d7e1ef842911fd023e0478e2707d638ea044c08900ca0184285435998020e54435433b86761b2a1abc6b106773a1c37c902d1f650ce61d48eb105ed061e37b8186865f3a34824432589da13d480c431383723e9a184ce390c8e38ea17dd13300390bde17d82e10c0e0c4a170c325133a0bdc4bb8049061222b41708984864b26745a8899886270c4c19289988627267418981bf21e6265421d80490613)))) (q (q (ReplayFast.packedGroup 6 0x35b209bc6471c6900fe837800b01fa05dc32383450862421c23e832b006e03ac22a8c1f1c7e383c28281b71e4613240d083771a0a387c6e0803f0c120c3c2f881991ae100fe29c805b065e0ecc01282010c8618fc323815b02fe1d443b58411026e200429c851f05b2141401f86dc826f0094807403f807e0b6474e869f05ba04dc1ae41b78a36002a0bec247211d05de8438e3d02ee141c7208261211d05de37f8345210e383464e839f1a0600940bb407984b601e20bbce3d08b61f2c6df8c0b023309842f040fd8fa2002a068c03b045101564438308801b399c02380fc8017002c674800d02be34ba006cc83001633a40188da30232009c0688de3001a357c0bb81b6801b002c6748151006205646ef8e0b1bb20b6c0688de3004e357c0e3803d009a0e548a78d7900aa07f432382ab1bca3b4c77086ed001a362a068c00b19d203440a881591bbe01347c740d1801633a46af8ffd1b46009c018811901a205de7708d8b019e099c19d903881a3368c6f0802701d637944e382630a0e05f419f87cb1bb637741278dd4801701d41298de319063afc28a8da3023200746f080d11bca271c0bb8d2f1f7e362c6af800b04ce1aec3848281056a09520bbc2531bc601d407583b702ee35e40fd842e82ef145400e909281a301d41298de319063afc28a8da3023200748378d2f076e09e481c80ed1b16034412e81771bb509e603a8ebf0d9e1af412ad0930ada35e41bb8b8884a701d41298d2f015609e2129d06f036f191c6f2411984aa094c6f2906f1a5d014e08c836f036e28548738053023105863fb853302c10456248851102290a266d980671e5d09b60d781b3119509a608f80228493005c5de4233821e089a0bac175135e0af403b417580760924596823300ee05d442e82a9160908f601d848082eb02b45c0868102ea11f40268919014301d47e584e301423e020bac249165a08cc01d823d02e905c601d81b5028605c2124c2b3147508ce1198a3a848b126473d423d8116024c6014233809a246404d807f042a012c05380ad170206c4115c68109323d3a113c03b1de1088e61386d8843f00ec18e40f1883603c20a7c45706f9030610a8a50815700ec3f6409b809a0304055809b01ce336a060c0ad029e2c6c0558b5d0182076e21880c4829f08cc0a78b5e815702ac58d81db04422d7a0edc0ab1636053e10a804b0af6013448680a70b2e28a40a781db1f460bdc20280ad16b902ae1678a2905620bdc10f8b3d01f200ec0da80aa843f087c11140ab9d5202aa10fc227043e2432113c22704662d7c10a804b014e15ec05682f71f4628a2113c23316be2d74026890d04562d84299844522e6089c025422b84662d7c5ae804d121a08ac58d82150d2a28a4025823d1fad08ae167822a847b10c421c86210bee2d62119c221044508ae58d860707d20ad406c82e0844f0854111cb1b056628a210bc1bf123907460e8887918dd0746198833d1b25052e1c28fd502962b941118e77057a25820a5c2b302962a240e8804b0af6085a0e8c1d1042e052c54442179faa156c02688f1070a06c415e8f2912f610c440b41d19faa2b5c59785ed009a23c41c28579164a052c54481b1057a25ec868810102222ca421d81bba23644ba0a5c0ad1e2d04f64f684231469041e09e89bd086626da082c695225503c6190832309ee44fa06dc365159d031e22883e280f3036c01d80fe80ef01dc02480ad149228ec03c8a17036a00ec24a82a1140a036452690f5037501e60788a41147601dc02480ad149210cc02688cd0da229342f58f610ef21dd43ae876900f228b406384ad148e0f2c219849505a9031e3688a4d015a292401d8a3b01e229041898123140a050c3e78a4680f3013446680ad149200ec1bb81d11df101de51d804d119a03c452080770296292410b81d102660aac52387f5140901de02688cd035203c452088131022052c5248bd30ef21dec3ae8571056a285c1158a4d044e06140848105020e109c06389f300f201dc74986db0d4508ae15a86d1142d089e0788a41147629240998a47086617ac20c841705560c141e48a051fb618d41c88361146630641a58a24842f0ad450b414b856a1bac50b40f181e21eb452440f181e2125451d40f1947603c4024814b08a20ad475b8a16829703c40248681009a23340d88111144a10fc26b877b0ae20ad450b81bf0576279410b86d113e629342f685cd0f82048410a80eb13a61d4c053814a842f32ec11882ab1409074626684b920a200ec0d8847d0d0213543bd857116ce01d421380a7042a274a0ddcea913e505ee1e983d9081505b61a585130afa41fc1df4167848a08ca0b2c515096105868b48406829f053c2ac8a28824700ec56340b78efe3e641044071807621d40568123036a00ec03890ec8133013404c4071815a06d401d8ea915b2048c05b8cc7166201c444881610116024c7e587f91132069459584310456050c3838e2b1669058606280ad163e02b450a8071154a048c59c8b2b0ba210c40da803b1d52224456c8cc7166204242f680b700ea01344808223166e180c113855d1d0a08143db87af0f6a1d8436387030f3e1064061826d0b36445c6d44071807606d41e08d23016e00ec0568127009a43447e586ff0862331c0918b39036a3aa456c85ed00ea019c038815783ee15b2038cb1f1656) (q (ReplayFast.packedGroup 6 0x54c077805b017614541d6405b80b600540ff81c503ce02e471d41e7a24e173c1dd405b802a05fc33f815706ee03bc1d8839d07460e5c005800d053a2d3401585551b82307c71f8e1f0a5e182402d82f30e363a741ad853d03cd059628883fd0bc103be0779063048600540b283db04de089c8108bac84872b3c0098515002a197c1fc83db04860f5c13b43df9d52223a181cf8d0ce903be18187d120c603bc37581c1015a0c0c06d88751dfe11e45d78e5a81df118c0ab8377060644cc831800b01de093406d8431002a15540bf831b156617545564303a2660054567800f06050f6e00a83f910610f6600a83f887af005484990ff032a27ea1e9c53321350f264e482bd12890f0e0ab839719010efe775813a87730af44ab43b787c63bbc13140579a9a015a140cbd517ce339a040c08105ee28bc03d828087672ebc0d14115802a04521d6c0150ad241fc68d429d853a289a023c04706623daa0c4c2c5014e06221a9cb9106a6119a1b9c469207a13ec5c8837308cd0e562bc8d48872706bc12841f793c62e744e0404d809a07da1c4c04d0b0509b6026826c810301340404387809a0ee20bdc04d02f50e16026839286b301341ac4191809a0642073c04d01cd040e0268102853b013414e437d809a1b7a1b5c04d11e50d8e02687aa86bf013427c435d809a13721a6c04d11150d1e0268c24867f01343ed433b809a23d20efc04d03bd0cd6026902a865f01345d54095809a025205ec04d01790cb602688d2864f01344704321809a236218ec04d11b50c6e02688dc861f0134471430b809a239a184c04d11750c0602688c085f7013446742f9809a22f2178c04d11f10ba602688be85c3013445342dd809a22e216cc04d11a10b46026891e858f013446142af809a2422150c04d11650a56026890285030134487427f809a23a213cc04d119109ce026890a84d70134463425f809a237a12cc04d1151095602688aa84a7013445b4251809a22d2127c04d124108ce02688e4845f398c4d5422d893e1264246422b89ea13ec193825080f300d403c422984ba004c73842218ab607ee014817e83a307446c68d89066e319a0fbcb43120e2cfc59e843713fd072e03f822a838f071c5a98489169505fe0e586d102fd07ce34a822c82ff072c0bf8b148397017c4c782bd144906f6089879481df06f443b80ef0bd1071e24a848683770e2404d4097942a28643788a0e810f025c64b4029802a021a006ccdb1a0200341738c471df632f40148521007a409c35886b91d0e1e4c7d98abf1dbe099c68286070bbe333a0dbc7b3075e026a006c039001a049a01cc00d19d232d40db84e719ea00e46238d0119b621a43588e871dc232f428e8cce836f33a40db8c470fa20d1467a8d051a02141c56087ca836f009c623417f8bea03641508b008237046c0bf81fe83431094279418b8316066608d8e5b046605ba08dc16f0226046c08783251e8610943378b791f9e3b8c0cc90fb06e106660b78f430cce197c11a81cf04d5062e0b7810f044e29a44a282b1139105fe0b7801508bd05de00a830a82df05bc1598e7c82df05dc534817f18da05dc5348b1715a617b4026889300e200ec0da816f03620f040c280a910e22c3458890b7037505fe10c8b1482ef05dc4ba82bd1cf905de0268893014e01c40b7c0ab036a00ec1e0804d112606c4542807504562b74049808b0e9d04fe19587d0812f0cd464783331935017e056803b04fd015e02b809a802b0bc40fb801d0ac6159400a87d90fe1005675180150442017a00ac39d04b2168c2d280970bb200541a285ff06c614a202fc13700be0f8209bc3a1073a03da02fc37f0b4a168c00a845107be017c10c85a50b4600541a2839d0ac615945f5866717ca3efc1c34015802a0d3c2b182f907420e742b28acf0432168c2d282210786113c6b080b51d9e20d41f04015873a09642b28219027e193c00a8c3d026d04fe2b283a10ac619a432e82210ca6122c1be839d016a0dfc44f8f17030611046e34137869e0c6c12c82f907422b3c09380731c3904d608c811f006e06d40df818b026a104c09b85ab1db60a5209bc261026b046408f861e82331f4438987d108b6187c07c80370232098420a41198fa2116c0c740f58bda05ba06ec33d001503562f4840d10ed011e70283f51c1d010e28685091c7900fe4168700802f1a341f98a18801b010c006845b01f9003601f800d02320152006c00b008603f401f851b1f7e418c37f906f026a40240268345006e08bc2b185a50b46088410c800d0cce2fac1f08c3d1cce39bc02380f4801b2f940f983e101ea39bc00b800c80bf144c2ee805f205d010e01f800b01fa03542898fbf20de187c837813704b2144c01b8611069e03740218a3d057a00ec4d840dd81ba3d94776413784b20df428984fb07f2088430885a50b4609cc04b813706be010a09bc3db029636ea06ad06f00a900fe07e800b210e00fc06a81371c66146c2648d0320de39042838c9d004a36fc09f8d6e826f002c07e803f20de03540bb817f0a0a04dc3238d05004a370409f8d7082ff0e7c1634177a10e115401b85170342097c06a850518d6324c29c8c9305b6072c19585e304c216a42f086070f06148462e40d5a10e38f42358c9b065600dc28b86fb04be06846808d971c36072c16d805b07d638a406a83ed007a) (ReplayFast.packedGroup 6 0x1c2026d12d038203ec3eb8b51015a1c4487487ad1d8e19dc25b816f009a055c144407b8dd607fa026c07b009a0d3c874404d86922d4417180711a3a046c026407b8506198403d912d0116063c74f408b838211bc1de8369034a0d94347407b838205ac5e0812880e3024c58e8185164617ac045830d00e208640bb8a6b1632029c09782f700f62c2c21e830707ba02dc362407b80e23a8c04540718116133403d807105ed01ee590818500f62c2c76e81851646024c58e85330c5e1ed43cf8f47141501ee0c28b2301262c7404d843702ae0544045830d08ae282c17f821b00f63422049c08b099a01c40498b2109fa022a049c2f703e229ac2bd830d014e024a0f8c08b04322c840f886931646085c5858533089a2c2c04586931646026c2218e30842f022c10c8b21061a13a458c80a90af204bc04982f683e3022c2268282825f02b404540939f46282a045c029011604bc22d8b1f061a2c840d88edd146200fc10d8a0a81172c7c04581270076024a045cb1f061a2c8434581b103e2135c3bd85710eee1b5c186812701d600ec04582f683e33b542188135025d079e03d800c825f04bc0c2c18501b20dea0c2c2f7057a282a097c30d163e2c2c59184451ec21dec3cf81b100522c840978f51072a29ac2b98b19141602c418281e7001a061417f819b10e22c720f3c07b00be0bda05bc07b1415017602e8809014e02da098c03d0109024e04982f6825f08140ff40b7826204bc05b4085804a013c04286b4826b1c4c09a83508127125c04d408b82ba282a003c1e7015a031405580070013022c049809e800f2a940038a9908b623ac343843106c6135c3bd85710eee1cf43bc875d153e2a6c249807508a22a842f5803b036a0c74090810108320c144ed8f6d1f0a293c0048a9c800f2a9411581f1036a00ec7548a830242044455085f10d020d8c26b87790eba040420c8331042e0cac003800a84570cac01d81b508623f7c43d41f183e2085e5528681065600ec0da8363024e048421881111f96135c0e380f70eea036423e84ad154507c618e8a9b154a05d44ed4185887617ac897818502a5079e4a982bd13b5077e08f835e83af00a40ff41c7836a02b4876417f82363a0200bc597002d05d634082448123457c048416d81260ffa0b2c22d0f8d053e2288eb6828f053c009402f807600ba09bc03b16cd045e00a85a6822b005447740f5802a43fa077c0131db103061bb83a681731114160409f8076300a039d16d00160cf4756405b8a4e1702028cb510025011616180f4802701440228451002501463e8804500a20454218805b0026055c00a855500e62ebc182841b010e05d433f80b9135a0a847eb809f0096267c79a84b506fe3a5205cc2bd00a1021e00585e90b7e0fd408b407380b602e400a817f00a2011421881570aaa01cc1cb83a3001a021c848857b0af20f2417e82bd130d021e4c6807b055d01ce005805b0172055c1bb8e37193219c46b540518026011422880450026114c02d804900a206b40d480d680a3016c04e801500ee15540288a1d1446289c2e6803e80a3011408a805b013a10c400a855500a228e450f8a4b0b9a38fa028c0771e7e426c29989d5042a060a022c013022201140098157002a01440438319024e387406080ef074215f403940ef86a20142060c015150e424a043c34f00a3004c0608051085a197c33784ff00b6021a060c01507f243fc4778515018201be03781fe81833adc009406f87aa040a02dc04502ae02ac1d190a4808b004c077801500b60c440b64013802603bc831851510ea0eb2009c157002604dc0a380132232005428a907f21fe15a42a380c1008a43ec08a83ce8027004c00a88ef0a2a15a42a381cd028e055c03783a1042d01be0098045802a145483f90ff0ad2151c060835121f5004e00a851520fe43fc2b4854701820734009815721f601141a2809500dd030606080150a2a15a40a386d1206103060b280ab028e059488c81570182004c80483a3069e2ebc0f881c71c5d05960eb8147059e091c009834b10660dfc0b241d7802612d40a382cf048e004c0b282d705d9059664c8e3b1b76382471b82a70c1a1e4c3578284810f1844043861f0776289a0a9c241084d051e00a81ff002a23bc28a907f1f9d041600a90ff11de14540e682390ad208ec1e340c1802a054a00cc1df0031004e009801507f203042a285471d81030600a884280330d041c983868027055c256839d002a0fe487f80c10026006408283e311de2b3c61a823f076e055c1ce811506a2259a060c0c102ae00541fc8eed21fe0e5c77f851503ad03060a38157095a00541fc80c11dda43fc1ce839702ca19dc4b341659d9e2a1c0eb4147802a0fe47768115028e054e1e7845c828f04740ab811520c603ec00a90ff072e116c78790fb22aa11ea082c157072e005487f8013003214540a340c18c72053477683c308ed016e06d800f802a059400a805b01de14548318acf11de15a40078b5503fe041443a822a80b7017c02d80c102a644cc2f44153a0c644cc87b825710ed030602d88eb175a1bac00a80db08621554060807716b60f4c4f140c1802a030415e895a818319f406d84310aaa14cc2cd87a30efa03047e9881904b1030615e895880b7016c164805b0636277400a817f02ae036c21891010ff62acc7eb80c080b7))) (q (q (ReplayFast.packedGroup 6 0x2e42bd80a701be1a2c0d88f750fd2135205cc2bd129d02d637580b90146032401d80c1016a0aa453340b5814e034c3458179016a038a069c2a916110326154803b05e20306004885c81470394094812d0362029c05186810396030405a80b980ea02aa05ac19d1f0210c423e816d0169028e15e80c8811f41bc35886b91d0e1e4c8228abf04ca099c3228d9a804f08840078c9d1c7a35bc6df803d011e411413282671b3219146a18027009e1ae43c98abf1c8208a4225408f801e32746b7803d0dca3a1c35b878d157e390483785251a8501fe3e880ee80cf003c64e800b1c7a19c46b7406381320bfc031919680bb098c003401b80ce00c404c4009801205044d5865d052e0194018809e8013103c018833b052e197467e40078012006c375800680370b3c00480ad1759002600d800913c1006e004807f138203d402e80b9003600241848f210f021c5c0518049059e11840478607007606d41ef40b9892a017203fc05d092a077c102805d00361a2c00480b911d61104734877b0f3e0c240d88fe900fe0ddc06940b98146002405bc69513560122051c0a302a200240c640a380120c24143805d092e028c05b801b0af606b4764877b0f3e15c43ba8ebd0d16126c76684d30ffe1dfc7f48803208e148428286e903ca1e3c29b843f035a0554323881a816f02dc10a82b5000d02de00489c08147028c02e8441035a125c0a8837700fe08545d6407f80120c2402e801b1d921dd475e807f138207dc195857b1d9a3cfc3ff81310efd028e004815100ba125c30384b90bc205ec17f81a71a1d01fe00d800913ba14cc0dd401b80ee002600480070036059402e82b1030a01fc047c8eb01b207ba03fc1b50076181c04787810e2e3a6475481c48013006c0b2805d042a05bc05386d111d6002405b807f0fe602e40d0814f03f5002600d80a3001202aa051c2bd0309023e34381b109aa3d8423e8431011d01061e5818080370174345855b0082006c0d8810506da3c848cc8f25007e1ddc7ba82a90aee15d428386ef0e7a0f4403f817503960e341c780a300060b6c19e8203039207a43768e830e4613ac2e482f48037041402e804104be036c21882bd04b2023c368837d0036058c11e401b826e006c23240db8932156c848857b028501062ad805d057a004c09782b30552001c07682590642050408a8e3301f223ac01d8159024611448108041095a0dac18783270eea08cc1e580da822b01743688114825f017415e812f04b20c6c0ac8147087e0c9a0a3c55b028e426c0d985330802001a0acc47d02e20e220a3c55b1e7e050e16c82b301e903e615e814301f209620a1c10501db03b488c801300ba156c34581b10bc2221c7208f211eea08547bd412f81da156c15980070552017401d86d1025e11f424181230626050c54a412f91d601740d8803f1e4a3e5c1f340ed80ba0af40768495077103b634581b11e423dd40768bac822b23ac220832681db085449f405d822a03b44f1812f061615ec05387bd05523e8c3cc8a9712b23af44d581411d9a197452d40598efe00f402c802500b904564f181058566001a07ac215000d03b610a8a5681b71d643b482d4819f0b3c0eb4055840e3872019c28d033d00a6033806a801f051c00986eb001e036c3e886770066075a007c7d100261bac01481d7001e2ebc019c0130dd604146ae402981ea004c3758515022a0f64014402d80661bfc02a828b005a0cac1cf80332012057c8998ee1048e03b46a18e39193a38340678d9881db44cc12380331dc2057c1cf80ed0c9634fc71b8e091b7636546b5835710d1033e0ac80ce81db192c64c40cf819e03b202ac6ff073e402402a40ed804e03b4335862283bf08140eb406f8262082a014c02900dd0586014816080ef00a403b41c5805209ea071c02901c502260148088837700a41c240b1805202c2069c02901a5040e0148102834300a4436419f80522bea0c7c0290d390616014895a82ef00a44b8416f805229620b5c0291375059e014829482cb00a413f415780522602097c029159904b60148a80825300a412741178052299207ec029129903c6014896281cb00a45c540c9805226fa060c02916d502de0148abc81531b5413840958076077a049c21120f9023630687528117047c01b835e80fb0af41aa407b88fa059c0b8816480d7027c04a404d80d602f2023c1b101522f1c19b83331ead00be0c1889f08823c5a015c0c50031005628a801503fe02ec1d6401d803a02b40158ec721d219dc72d402b96a200740e090e9005e00ac0e2819f02ae1ecc0fc402b809a136400e80e5005e43a45a887ad01fa0034015837300f611b42f08157019201f402381bb194d01f60ab85e11d862d348b78c9f07e2383a03dc0ad096d00ae01780fd076200748748b51001a00ac2f081571d863acc8928e411c3e0e0c74e871b0bd20bca026c01d01ca1eb4191802f001a43a405683b2803b1eb40e080ad01f603cc0268459023a007426c807d06a6152c27a84fb091e045c302808b011a119c437807a811713d42a583c506ce068203ec029009a00bc22c90e9015a022c75890d91dce0afc07e800d025a3c4419e860d132201f4139408b809a00bc87480ad0dd641bc04d800d03fe068c17e8baf01e2021a038c261010e052a00ec1cf0dd6013401790e9015a007406082f7056a) (ReplayFast.packedGroup 6 0xaf401a849d03621a0403b8f210efa0aac4e28275138617b402585cd0f9a00fc2cc863f008900d615e89d480470b740d881a907162742006c0070076047c0688023001a00d48998f7320c641bc03c850109da13bc0cb8f1b006e036c02680950146085450482910535013605d81d70dd603ba01bd0b1077a0ea2006c03b01a2003407380230076034400681a321d200d48378e7f010d008e06884570026008c37f8f7309da00dc3d9803b023e14040cb80350fa6115c259804d069500de0078023007601f40244023a26600dc01d87d3023e00d47b9802315fd00de0eb803b0fa60f9422b801301a2047c169865d00ae12d401b80ef011202f42334037806e087c1c88b7a80af44cc1d7404d868a03fc85683bd04d100761308006802b01340e080ad027e0cac01087ad00ae007401a815f1746005433b8baf21ee41941d48079023a0fec1de80a900e2140202bc04d038202b401083c107c2075c5d68593053e348a026c32b004200cc05680770092060c3d682b501c100ce01981d680430cac0df82d3042a1bac057866100ae01fc01d815f023a03cc07d845d05ae1f4400981bf004201ec25c808907521074041804c80f7018403d8e948113004c25a84b908de0ea2010c31f004101fe19586eb0805015e0df832b0dd643b4003832b015e085401d85e100ae022c6c38303175d015e19580af007606fc169865f0dd6015c87c80351cfd015e19580af0bc2057c01d80070dd6117420d807f097201ec1c0890500ad01fe195815f00761bac03f4081949606c417d406b8cce1532030c013075d00a60fa813a804702ec2c980230629003e044809900622eb403080790062075c04c84570402026c3d0806b053e0474837802908b6003c5bc8e1d01e60dc42338523068a0dd46df8c0b0101018601881d7013201ac22b845b00c21464049409b8032075c21890fd019a43048d3819e8127063c24540898062075c014800c80c300c404c845708a2116c0448007056e001c156839b01260182044c031039a075c04c806b08ae116c0c7887504260f8414f8088813300c40eb80290155024e84f898280c300644bf89830e3a25f2018c099037e002403084cd08a2006c00782d3016a00c43fa837f0126047483280c710b20b342818035032e05144258345075e1ecc23a809a818f024c0df82d30cbe3d0c3224093813211443fa81bf05a6197402e8eff018e0a5c04c8009001e03241a286ff01260eaa064c863036d00c604c8061099a114400d8030816b41bc0df82d30cba026422d83990bc100c610a80308133018422d801b01220af404c82a912d502662ad8495013206c401f85cd1f490266154825481230af4154817680c709547eb8940806312d4018822480c3114415e8457115a006c4d6816b0ab619fc10a894b04a226d421889bd0b9a17ac033896f00c2228c4dc4061842a252c128816b00c2018c40782f680cf15ec162867f0c5a061c7d4406382d608544a5855b0cfe09440309117134a0d848ae40618f323af476681dd20bd010e82f80319efa4572016d0590445006e055821500360cac02f860702be26ac34d84028037057c01681b900860cd40cd8031003626ac04c835d00c61974330869b00c2009c0928e9f084204ac194404386ee00247fb815f005a003c0058067008607f468f8c631aaa36042eb917e80ab2ed4294402f975a07340e7805500d600a4019800f113e0cfc4b2829f115a3f3c5bc868f031e060c0f6802f09163d843bb877b0dae15c404480eb1f7e03cc70e915f1096148c25a837f0122064c0ae834506710226428805d024e1314147823708a212ec4254055811201ac0198d2508ae07047b98055053e0f82044c0330a361f12035c20f0cd219bc214819504ee3bfc322829307c100a6018806b06b219a433083470066042c01482fd005a11c2035c02905fa0854085802d006200cc06480b902d2058c0418451215a01ac04480b4819300a40858031005a00cc00783a5066a0d0c0cd856b035642b2014c031005102e6016834a816b0cd41a1819b1c9e21aa019c0c9006619dc064803301720a2c3e880b4817300cc02f800f01960804085828081471f4405180c8806700cc05c80c900661f4469c80c900661f4402f80d30a662d5410a80c900be181c0078c39194e00c47c681c51f9e092403540d38fa200cc0648d39001e38f2064c2150442017c3038199001e36fa019c20500be181c0698033042a062a019c0d300ca02ac10a805f0c0e35cc00380c90a6600cc42880dd0562079c0b340c980be034c10a8065015635cc00380c9033e214415e80dd82ae09f407840c981a6017c218821500ca02ac6b98007039a073c106860707c207ac428868f019207042268fc5034a04840a5814d20de41942df40c98032227c75a877b0f3e03242cd40d3842a0374003913300ca02ac0698b4480cb00c403240dd839a009c06e806580ca01aa06ec7d101a5036e64886b304960742051c00f1a65017e02f86d10145034e00789968173003c55540a3804e028c3e8800f0172032471e40b981ba02e4064c201001902e60078c9c816b003c50d820105463302051c05f004e00c4051861f20f20a6433b40a38062028c0eb405d849a0172051c02d00be009c035845300ca01a45d7405f8146017c0c140a3842a02d405182bd04a5028e05a86eb0146)) (q (ReplayFast.packedGroup 6 0x1600280c51ae6000a002c003000a219c228800f00060034009817d00a90016002800f0006003421881c7003200dc3b689f4800b001422d84530006077c433800900ca002a004c003015635ca002c45b00b5000e00280ad00120054636821d000a02b40ef80030382081c033807f07c1001600180c503be00bc0088003024e007406280490c220012008c003026a000c01980770056002401a83ef010d00260018127003a187a002c2b51431000e007800308ae00fc00880490322012c00d806f00ee116c00b84510862027400f802500ca01141738345005a02c400480050072414c0a5813d02aa1e5c04681828023114400d82270156027c08680b900e20042012c00308ae114422d800f00ee10c40c88049013a00ec004800520a63c843bc875d00864274012403b9e1a014c1f0401f8206015c0078077002e10c40c8804900120014829814b1e0a1de43ae804313d2284400f82ab1426417c4fb4003800600ec056801518d900ee3e880030076003c03b8431008211740888227032200dc829814b008627a450c85ed0a6617345fb4043801e0ad4024404183be000c025806f0082011402b8325005a3c0c74f8f8c808300ec0078077002e077c2188079020601ec005857300ae044487b822720a60d3409e809d008e41a201dc00f086205fc1b7400b80d22eba001c1df00a2000c02d87d100f20194039800300f2019403787d1007e012c22c8453222600ec005804f0156010402c403b80ca00fc021803b009a119c036884b00830c1402e8305001e02740c880770862385444f83e11d6a457c02084b500c228aa005c7d108b2016c229911300162ebc06a830500bb003c03b843105be27bc5078a39146e06bc05f405b801e394c06c8d5c80ab0e6c6e5805508fa1eea02cc2ef05ca01ac02d8a9300f9015666a805c805b00fc02c80630096015c0418755011201d402a8080804b27a47a58a10800f08140124003800600b4003402f805e000a000c2050001006e102801a801b091c006405b80b6001a044c1bd000d021e08d80068023004400140838db2000a040c2cb000501a6034800280ff0a7c001407d81d2000a03dcb55000501e60018fcf000d01d6059800280e3393c001406f80062de400340679a46001a031c56b00050166089800680af08d400340538462001a027c25d000d013612d80068097073c0034045841e000a021c0f3000d00fe0e68006806b00cc01a40378066014c03b400f801e00ca002c077006e00144f4403780ee001404b40359c22014a012c1d7003602ba011c2150005006e00081d680130c0406b834d15be0b7a002c26d0b3a292c4f88a390b9a1712000c8ad000201dc00780c50122000403b800f024e3b3c74981bf003500064f38005000200dc001857b0012003c093906f00460b4419780de8047156c00780130195002601b80491496053c51f85eb0cfe000c2bd814f147e000c1628a39008641dc5224001800a0a1c0a789e70656000c000800908620314024849d00460bec21d826a804715ec05391990ffe2e747908557004a1dd475e820b041200f47098c2b009d002614380030656002405381b10276054c01483bf1e7e1dd429d8e13004a3af4376814904150026004814f05be09ac0558043009204cc13c4001829e004c195800f0ab6049c0118fd71b7235d46548001011e3952011c00f018a0af4083882680370b4c32282cc800b000c4f380050d1615ec0a7832b058a008c01a8a0105d2281c21d8317014e06c40a985eb0eea18c479f815b0c7a006a01ac023029e003c06282bd12e625b421d80628047000c1548023029e0aac024803b044e3bfc01a847d15ea3f2c0b94035948618b4345857b006a06c404082f91a16011201ac22702021a2c2bd863109a21dd43c08ebd038600d4053815300521ffc0c480750392078c02c813901ee1ff42568806806b0dac17d4023821e3a4c113803105560122002c005021e3a4c113803100920aac5014005829e004c0028a031612003c2ad812720de032a002c023000a27c45758ae900cd0016053862d0cfe15ec19582c5006a292c405880d147e2ba402280050ec21c3c3a286f30f3e082c766880f1472290c0ea81d303c617340ec8f4b076a07843ad852f079a1ab41bc4035801e019c06282ab0bda26f2011c2a901ad006e0538f210ffe1dd475e806f1d99000e00186eb03ad000e0eb801b000600d445689c903e6273c21c9113138601dc01181090be244bc18281bf02322eba001c0030037033c537801b13a20af44a580378076030200dc037003600fc15580b6807f006c00186eb13a100d630380348037006c375803f00be22b40018a7e807f1bac01b860700060aac4a54037806e000c531803f015a250201fc03f056a297a01fc03700061bac53140378c0e271401ac8ad00bd000e00182dd03ae00d401b82a9065a030413a8645045d00de15e82e0806b000c16e82b9000d000e01a800303ae275400dc01b0189000e0eb80350076030400180770552045a001c1db007606c401b803f0276469c3bc877b0eba15c43cf859b0a6602ac03a842701860294001804f044e049c358811100361c9c4e189cf20923d2a01fc03b01821a042ac855b139627141528007214a02ac23e80a0806f00ec8104035806a253c07e81b10096173424a82eb007d00d60eb82bb000e) (ReplayFast.packedGroup 2 0xc37580030046001c00180010062017c3038021004d00060018023000a000400184310012008416340098006008c03b857b014e00240d8813b22e600a41df8f3f02a61dd40b08ebd06ee1dfc01e80850042000a004c0030042288a002c6d10007000c00280ad1ae5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24201 : (runProg 6 (evenMask 217) (s24201,get4 s24201 0) p24201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4285 u86 86) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 Z1096 30),(R Z5357 u86 86),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2150,Z6608,Z2150,Z2150⟩,⟨(R u127 Z3062 127),Z7768,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z267,Z4636,Z267,Z267⟩,⟨(R Z1416 u20 20),Z5506,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2350,(R Z6839 u68 68),Z2350,Z2350⟩,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨(R Z1762 u106 106),Z5669,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3561⟩,⟨⟨(R u15 Z731 15),Z5145,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,(R Z5847 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2826 63),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4340,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5377 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2224,(R (R Z6650 u40 40) u104 104),Z2224,Z2224⟩,⟨(R (R Z3122 u92 92) u116 116),Z7807,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z300,Z4716,Z300,Z300⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5536,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2366,(R Z6870 u68 68),Z2366,Z2366⟩,Z3318⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4901,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1812,Z5722,Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨(R u79 Z753 79),Z5166,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1969,(R Z6026 u68 68),Z1969,Z1969⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7644 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4476,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1285 u81 81),(R Z5405 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2254,(R (R Z6719 u68 68) u92 92),Z2254,Z2254⟩,⟨(R u62 Z3191 62),(R (R Z7832 u40 40) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4788 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5566 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6929 u83 83) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3380⟩,⟨⟨(R u79 Z647 79),Z5090,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1843 u40 40),Z5758,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2719 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5313 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2025 u104 104),(R Z6304 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4548,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1334 82),(R Z5447 u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2300,(R (R Z6778 u68 68) u83 83),Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z447 65),(R Z4819 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5618 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2504 u104 104),(R (R Z6979 u92 92) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3500⟩,⟨⟨Z704,(R Z5120 u106 106),Z704,Z704⟩,⟨Z1899,(R Z5800 u106 106),Z1899,Z1899⟩,⟨Z2776,(R Z7356 u83 83),Z2776,Z2776⟩,Z3722⟩,⟨⟨Z1037,(R (R Z5333 u86 86) u106 106),Z1037,Z1037⟩,⟨(R Z2131 u106 106),(R Z6464 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R (R Z7751 u40 40) u104 104) u116 116),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4296 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1153 u24 24),(R Z5363 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R (R Z6631 u40 40) u104 104),Z2154,Z2154⟩,⟨Z3080,(R (R Z7778 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z277,(R Z4656 u106 106),Z277,Z277⟩,⟨(R u30 Z1452 30),Z5517,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u62 Z2354 62),(R Z6844 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z531 15),Z4864,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1786,Z5703,Z1786,Z1786⟩,⟨(R u49 Z2544 49),Z7029,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3581⟩,⟨⟨(R u15 Z741 15),(R Z5150 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,Z5858,Z1943,Z1943⟩,⟨(R u127 Z2841 127),Z7588,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R (R Z5383 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,⟨(R u63 (R u62 Z3126 62) 63),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4754,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5540,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2376,(R Z6876 u68 68),Z2376,Z2376⟩,Z3324⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z5076 u86 86),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1817,(R Z5732 u106 106),Z1817,Z1817⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z7111 u40 40) u92 92) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3644⟩,⟨⟨(R u15 Z760 15),(R Z5172 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1973 u104 104),(R (R Z6143 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2912,(R (R Z7649 u92 92) u116 116),Z2912,Z2912⟩,Z3848⟩⟩,⟨⟨⟨Z148,Z4492,Z148,Z148⟩,⟨(R u30 Z1289 30),(R Z5412 u86 86),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2264 u12 12),(R Z6725 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u30 Z3196 30) 62),Z7838,(R u62 (R u30 Z3196 30) 62),(R u62 (R u30 Z3196 30) 62)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4794 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5573,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6939 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3399⟩,⟨⟨(R u79 Z658 79),(R Z5095 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5769 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2733 113),Z7159,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R (R Z6323 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u62 Z2971 62),(R (R Z7682 u92 92) u116 116),(R u62 Z2971 62),(R u62 Z2971 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4576,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z5454,Z1349,Z1349⟩,⟨Z2326,(R Z6809 u68 68),Z2326,Z2326⟩,(R u127 Z3254 127)⟩,⟨⟨Z455,Z4823,Z455,Z455⟩,⟨Z1723,Z5639,Z1723,Z1723⟩,⟨(R u49 Z2522 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3519⟩,⟨⟨Z712,Z5130,Z712,Z712⟩,⟨Z1912,Z5812,Z1912,Z1912⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z7367 u83 83) u116 116),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3733⟩,⟨⟨Z1049,(R Z5341 u86 86),Z1049,Z1049⟩,⟨Z2138,(R Z6492 u92 92),Z2138,Z2138⟩,⟨(R u63 Z3019 63),Z7755,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4301 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,(R Z5367 u86 86),Z1171,Z1171⟩,⟨Z2162,(R (R Z6639 u40 40) u104 104),Z2162,Z2162⟩,⟨Z3091,Z7786,Z3091,Z3091⟩⟩,⟨⟨Z288,Z4676,Z288,Z288⟩,⟨(R Z1494 u94 94),Z5523,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u62 Z2358 62),(R Z6851 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4878,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1796,Z5711,Z1796,Z1796⟩,⟨(R u113 Z2572 113),(R Z7034 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3616⟩,⟨⟨(R u79 Z745 79),Z5155,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1955,(R (R Z5984 u68 68) u92 92),Z1955,Z1955⟩,⟨(R u127 Z2850 127),Z7596,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4424,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1262,(R (R Z5390 u86 86) u106 106),Z1262,Z1262⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨(R u127 Z3162 127),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4759,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u30 Z1514 30),Z5545,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6883 u68 68),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3351⟩,⟨⟨(R u15 Z621 15),(R Z5080 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨Z2661,Z7131,Z2661,Z2661⟩,Z3654⟩,⟨⟨(R u15 Z767 15),(R Z5176 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R (R Z6248 u83 83) u92 92),Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z7659 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4516,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1298,Z5421,Z1298,Z1298⟩,⟨(R u76 Z2277 76),(R Z6729 u68 68),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3235 63),Z7844,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4799,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1631 u24 24),Z5584,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2476 u40 40),Z6967,(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3418⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5777,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z7169,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3707⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5323 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2099,Z6334,Z2099,Z2099⟩,⟨Z2981,(R (R Z7686 u92 92) u116 116),Z2981,Z2981⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4596 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5466 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2341,(R Z6816 u68 68),Z2341,Z2341⟩,(R u127 Z3258 127)⟩,⟨⟨(R u76 Z486 76),(R Z4831 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1734,Z5654,Z1734,Z1734⟩,⟨(R u113 Z2527 113),Z6999,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨(R Z720 u94 94),Z5135,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1920,Z5828,Z1920,Z1920⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R (R Z7382 u40 40) u83 83) u104 104),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,Z3746⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z5348 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2142,(R (R Z6544 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z7760 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5371 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2214,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2214,Z2214⟩,⟨Z3100,(R (R Z7799 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z296 u86 86),Z4696,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1499,Z5532,Z1499,Z1499⟩,⟨(R u62 Z2362 62),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z556 79),(R Z4886 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1800,Z5717,Z1800,Z1800⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3620⟩,⟨⟨(R u79 Z749 79),Z5161,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1959,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1959,Z1959⟩,⟨Z2860,(R (R Z7616 u40 40) u104 104),Z2860,Z2860⟩,Z3826⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4448,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1268,(R (R Z5399 u86 86) u106 106),Z1268,Z1268⟩,⟨Z2247,Z6712,Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4784 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5552 u106 106),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2400 u106 106) u126 126),Z6899,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,Z3359⟩,⟨⟨(R u15 Z634 15),(R Z5084 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1832,Z5748,Z1832,Z1832⟩,⟨(R u49 Z2706 49),Z7136,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3666⟩,⟨⟨(R u79 Z787 79),Z5183,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z6268 u40 40) u83 83) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4532,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1307 30),Z5428,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u76 Z2287 76),(R Z6742 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3244 63),(R Z7850 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4814,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5604,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2492,(R Z6974 u92 92),Z2492,Z2492⟩,Z3460⟩,⟨⟨(R u30 Z690 30),Z5111,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1893,(R Z5796 u106 106),Z1893,Z1893⟩,⟨(R u62 Z2767 62),(R (R Z7339 u83 83) u92 92),(R u62 Z2767 62),(R u62 Z2767 62)⟩,Z3716⟩,⟨⟨(R Z940 u20 20),(R Z5328 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,Z6412,Z2109,Z2109⟩,⟨Z2995,(R (R Z7741 u40 40) u104 104),Z2995,Z2995⟩,(R Z3946 u106 106)⟩⟩,⟨⟨⟨Z258,Z4612,Z258,Z258⟩,⟨Z1395,(R Z5490 u106 106),Z1395,Z1395⟩,⟨Z2345,(R (R Z6823 u68 68) u92 92),Z2345,Z2345⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 Z497 76),Z4847,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1751,Z5659,Z1751,Z1751⟩,⟨(R u113 Z2532 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3553⟩,⟨⟨(R u15 Z726 15),Z5140,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1929,(R Z5839 u106 106),Z1929,Z1929⟩,⟨(R u63 Z2814 63),(R (R Z7446 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩,⟨⟨(R Z1075 u81 81),(R Z5353 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2146,Z6568,Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z7764,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4268 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4288 u86 86) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5359 u86 86),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2151,Z6612,Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z270,Z4640,Z270,Z270⟩,⟨(R (R Z1418 u12 12) u20 20),Z5510,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u62 Z2351 62),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨(R u15 Z524 15),Z4856,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1763 u106 106),(R Z5673 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2541,(R (R Z7020 u40 40) u104 104),Z2541,Z2541⟩,Z3572⟩,⟨⟨(R u15 Z732 15),Z5146,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R Z5848 u106 106),Z1934,Z1934⟩,⟨(R u127 Z2834 127),(R (R Z7472 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R Z4344 u106 106),Z35,Z35⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5378 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2229,(R (R Z6651 u40 40) u104 104),Z2229,Z2229⟩,⟨(R (R Z3123 u92 92) u116 116),Z7814,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z302 15),Z4724,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u30 Z1505 30),Z5537,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u62 Z2367 62),(R Z6872 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3319⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z5073 u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1813,Z5723,Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z7101,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨(R u79 Z754 79),Z5167,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1970,(R Z6028 u68 68),Z1970,Z1970⟩,⟨(R u88 Z2889 88),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4480,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1286 u81 81),(R Z5406 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2256,(R Z6721 u68 68),Z2256,Z2256⟩,⟨(R u62 (R u30 Z3192 30) 62),Z7833,(R u62 (R u30 Z3192 30) 62),(R u62 (R u30 Z3192 30) 62)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4789 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5568 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6930 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3392⟩,⟨⟨(R u79 Z648 79),Z5091,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1844 u40 40),Z5759,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2727 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨(R u79 Z793 79),(R Z5314 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),Z6312,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z7674 u92 92),Z2961,Z2961⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4564 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5450,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2316,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2316,Z2316⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z449 65),Z4820,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5634 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2505 u104 104),(R Z6980 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3501⟩,⟨⟨Z706,Z5124,Z706,Z706⟩,⟨Z1900,Z5803,Z1900,Z1900⟩,⟨Z2782,(R (R Z7359 u83 83) u116 116),Z2782,Z2782⟩,Z3725⟩,⟨⟨Z1038,(R Z5336 u86 86),Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z7752 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,(R Z4125 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4297 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1154 u24 24),(R Z5364 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R (R Z6632 u40 40) u104 104),Z2155,Z2155⟩,⟨Z3085,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z282,(R Z4660 u106 106),Z282,Z282⟩,⟨Z1473,Z5518,Z1473,Z1473⟩,⟨Z2355,(R Z6846 u68 68),Z2355,Z2355⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4866,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1787,Z5708,Z1787,Z1787⟩,⟨(R u49 Z2546 49),Z7030,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3587⟩,⟨⟨(R u79 Z742 79),Z5152,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1944,Z5869,Z1944,Z1944⟩,⟨(R u127 Z2846 127),(R (R Z7590 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z5385 u86 86),Z1236,Z1236⟩,⟨Z2238,Z6672,Z2238,Z2238⟩,⟨(R u63 (R u62 Z3127 62) 63),(R (R Z7821 u40 40) u104 104),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4756,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5542,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2378,(R Z6880 u68 68),Z2378,Z2378⟩,Z3325⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z5077 u86 86),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1818,(R Z5734 u106 106),Z1818,Z1818⟩,⟨Z2652,(R Z7112 u92 92),Z2652,Z2652⟩,Z3645⟩,⟨⟨(R u15 Z761 15),(R Z5173 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1974 u104 104),(R (R Z6144 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7650 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩⟩,⟨⟨⟨Z154,Z4500,Z154,Z154⟩,⟨Z1292,(R Z5413 u86 86),Z1292,Z1292⟩,⟨Z2273,(R Z6726 u68 68),Z2273,Z2273⟩,⟨(R u62 (R u30 Z3197 30) 62),Z7839,(R u62 (R u30 Z3197 30) 62),(R u62 (R u30 Z3197 30) 62)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4795 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5574,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6943 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3412⟩,⟨⟨(R u79 Z659 79),Z5098,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5770 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R Z7160 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5318 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,(R (R Z6324 u40 40) u104 104),Z2084,Z2084⟩,⟨(R u62 Z2976 62),(R Z7683 u92 92),(R u62 Z2976 62),(R u62 Z2976 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4580,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,Z5455,Z1364,Z1364⟩,⟨Z2327,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2327,Z2327⟩,(R u127 Z3255 127)⟩,⟨⟨Z459,Z4824,Z459,Z459⟩,⟨Z1729,Z5648,Z1729,Z1729⟩,⟨(R u49 Z2524 49),Z6996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩,⟨⟨Z715,(R Z5131 u106 106),Z715,Z715⟩,⟨Z1913,Z5814,Z1913,Z1913⟩,⟨(R Z2802 u86 86),(R (R (R Z7379 u40 40) u83 83) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3735⟩,⟨⟨Z1063,(R Z5342 u86 86),Z1063,Z1063⟩,⟨Z2139,Z6540,Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R Z7756 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4303 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1181 u83 83),(R Z5368 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2210,(R (R Z6640 u40 40) u104 104),Z2210,Z2210⟩,⟨Z3092,(R Z7788 u116 116),Z3092,Z3092⟩⟩,⟨⟨Z291,Z4680,Z291,Z291⟩,⟨(R Z1495 u94 94),(R Z5525 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2359,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2359,Z2359⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z550 79),Z4879,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1797,Z5713,Z1797,Z1797⟩,⟨(R u113 Z2573 113),(R Z7035 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3617⟩,⟨⟨(R u79 Z746 79),(R Z5158 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1956,(R Z5992 u68 68),Z1956,Z1956⟩,⟨(R u127 Z2852 127),(R Z7602 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4428,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1264,(R Z5394 u86 86),Z1264,Z1264⟩,⟨Z2243,Z6696,Z2243,Z2243⟩,⟨(R u127 Z3163 127),(R (R Z7825 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4761 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5547,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2396 u106 106),Z6891,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3352⟩,⟨⟨(R u15 Z622 15),(R (R Z5081 u86 86) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1826,Z5741,Z1826,Z1826⟩,⟨Z2664,Z7132,Z2664,Z2664⟩,Z3661⟩,⟨⟨(R u15 Z768 15),Z5178,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,(R Z6256 u83 83),Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4520,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u30 Z1300 30),Z5422,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u76 Z2278 76),(R Z6730 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3237 63),Z7845,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4801,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5598,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2477,(R Z6968 u116 116),Z2477,Z2477⟩,Z3420⟩,⟨⟨(R u30 Z679 30),Z5104,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1871,Z5779,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z7171 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3708⟩,⟨⟨Z934,(R Z5324 u86 86),Z934,Z934⟩,⟨Z2104,Z6336,Z2104,Z2104⟩,⟨(R u62 Z2982 62),(R Z7687 u92 92),(R u62 Z2982 62),(R u62 Z2982 62)⟩,Z3885⟩⟩,⟨⟨⟨Z244,Z4600,Z244,Z244⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5474 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2342,(R Z6817 u68 68),Z2342,Z2342⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 Z488 76),Z4832,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1735,Z5655,Z1735,Z1735⟩,⟨(R u113 Z2528 113),Z7000,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3540⟩,⟨⟨(R Z721 u94 94),Z5136,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1922,Z5829,Z1922,Z1922⟩,⟨Z2806,(R Z7387 u83 83),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z5349 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2143,Z6548,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z7761,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1216 88),(R Z5373 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2217,(R (R Z6647 u40 40) u104 104),Z2217,Z2217⟩,⟨Z3109,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z297 u86 86),Z4700,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u30 Z1501 30),Z5533,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2363,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z2363,Z2363⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z557 79),(R Z4887 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1801,(R Z5718 u106 106),Z1801,Z1801⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7062 u83 83),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3632⟩,⟨⟨(R u79 Z750 79),Z5162,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1960,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1960,Z1960⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7617 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨Z88,Z4452,Z88,Z88⟩,⟨Z1280,(R (R Z5400 u86 86) u106 106),Z1280,Z1280⟩,⟨Z2248,(R (R Z6715 u68 68) u83 83),Z2248,Z2248⟩,⟨(R Z3175 u126 126),(R (R Z7829 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4785 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5555,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2401,(R Z6922 u83 83),Z2401,Z2401⟩,Z3372⟩,⟨⟨Z643,(R Z5085 u86 86),Z643,Z643⟩,⟨Z1833,Z5750,Z1833,Z1833⟩,⟨(R u49 Z2707 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3668⟩,⟨⟨(R u79 Z788 79),Z5187,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),(R Z6272 u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4536,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1322 82),Z5429,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u76 Z2288 76),(R Z6747 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3247 63),Z7851,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4815,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5605,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2493,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2493,Z2493⟩,Z3463⟩,⟨⟨(R u30 Z691 30),Z5112,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1894,(R Z5797 u106 106),Z1894,Z1894⟩,⟨(R u62 Z2768 62),(R (R Z7342 u83 83) u92 92),(R u62 Z2768 62),(R u62 Z2768 62)⟩,Z3718⟩,⟨⟨(R Z941 u20 20),(R Z5329 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2122,(R (R Z6423 u40 40) u104 104),Z2122,Z2122⟩,⟨Z3006,(R (R Z7748 u40 40) u104 104),Z3006,Z3006⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨Z261,Z4616,Z261,Z261⟩,⟨Z1398,(R Z5491 u106 106),Z1398,Z1398⟩,⟨Z2347,(R (R Z6825 u68 68) u92 92),Z2347,Z2347⟩,Z3264⟩,⟨⟨(R u76 Z499 76),Z4849,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1759 u106 106),Z5660,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2534 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3555⟩,⟨⟨(R u15 Z727 15),(R Z5141 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1930,(R Z5841 u106 106),Z1930,Z1930⟩,⟨(R u63 Z2815 63),Z7452,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩,⟨⟨(R u30 Z1084 30),(R Z5354 u86 86),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2147,(R (R Z6575 u40 40) u104 104),Z2147,Z2147⟩,⟨(R u127 Z3056 127),Z7765,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4272 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4292 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,(R Z5360 u86 86),Z1129,Z1129⟩,⟨Z2152,Z6628,Z2152,Z2152⟩,⟨Z3068,(R (R Z7776 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z272,Z4644,Z272,Z272⟩,⟨(R (R Z1420 u12 12) u20 20),Z5511,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2352,(R Z6842 u68 68),Z2352,Z2352⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z525 15),Z4857,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1765,(R Z5690 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2542 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨(R u15 Z735 15),Z5148,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1941,(R Z5850 u106 106),Z1941,Z1941⟩,⟨(R u127 Z2837 127),Z7485,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4356,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1228 88),(R Z5379 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2235,(R (R Z6652 u40 40) u104 104),Z2235,Z2235⟩,⟨Z3124,(R (R Z7818 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z305 15),(R Z4752 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5538,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u62 Z2368 62),(R Z6873 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3320⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5074 u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1814,(R Z5725 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z7106,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨(R u79 Z757 79),Z5168,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1971 u104 104),(R (R Z6075 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u88 Z2900 88),(R Z7646 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4484,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1287 u81 81),(R Z5408 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2259,(R Z6722 u68 68),Z2259,Z2259⟩,⟨(R u62 Z3194 62),Z7836,(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4792 u86 86) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5569 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6931 u83 83),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3395⟩,⟨⟨(R u79 Z656 79),Z5092,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1846,Z5766,Z1846,Z1846⟩,⟨(R u113 Z2731 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨(R u79 Z794 79),(R Z5315 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2028 u104 104),Z6316,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R Z7677 u92 92),Z2965,Z2965⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4568,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨Z2318,(R Z6792 u68 68),Z2318,Z2318⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z450 65),Z4821,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5635 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6981 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3505⟩,⟨⟨Z708,Z5127,Z708,Z708⟩,⟨Z1901,Z5805,Z1901,Z1901⟩,⟨Z2791,(R Z7360 u83 83),Z2791,Z2791⟩,Z3726⟩,⟨⟨Z1046,(R Z5337 u86 86),Z1046,Z1046⟩,⟨(R Z2134 u106 106),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z7753 u40 40) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,(R Z4127 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4299 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1158 88),(R Z5365 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,(R (R Z6635 u40 40) u104 104),Z2156,Z2156⟩,⟨Z3086,(R (R Z7780 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z284,(R Z4664 u106 106),Z284,Z284⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R u62 Z2356 62),(R Z6847 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4869 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1788,Z5709,Z1788,Z1788⟩,⟨(R u49 Z2547 49),(R Z7031 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨(R u79 Z743 79),Z5153,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1948 u40 40),(R Z5972 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),(R Z7594 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4396 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R Z5387 u86 86),Z1259,Z1259⟩,⟨Z2240,Z6688,Z2240,Z2240⟩,⟨(R u63 (R u62 Z3128 62) 63),(R (R Z7822 u40 40) u104 104),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4757,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u30 Z1511 30),Z5543,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2383,(R (R Z6881 u68 68) u116 116),Z2383,Z2383⟩,Z3326⟩,⟨⟨Z618,(R Z5078 u86 86),Z618,Z618⟩,⟨Z1820,(R Z5735 u106 106),Z1820,Z1820⟩,⟨Z2655,(R Z7117 u92 92),Z2655,Z2655⟩,Z3649⟩,⟨⟨(R u15 Z762 15),(R Z5174 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1975,Z6156,Z1975,Z1975⟩,⟨(R u49 Z2921 49),(R Z7651 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4504,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u30 Z1294 30),(R Z5415 u86 86),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u76 Z2275 76),(R Z6727 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3198 62),(R Z7841 u116 116),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4796 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5581,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z6961,Z2454,Z2454⟩,Z3413⟩,⟨⟨(R u79 Z660 79),Z5099,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5772 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2739 113),Z7162,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R (R Z5320 u86 86) u106 106),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z2086,Z6326,Z2086,Z2086⟩,⟨(R u62 Z2977 62),(R Z7684 u92 92),(R u62 Z2977 62),(R u62 Z2977 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4584,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R Z5457 u106 106),Z1366,Z1366⟩,⟨Z2329,(R Z6812 u68 68),Z2329,Z2329⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z480 u12 12),Z4827,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1730,Z5650,Z1730,Z1730⟩,⟨(R u113 Z2525 113),Z6997,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3524⟩,⟨⟨(R Z718 u94 94),Z5132,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1918,(R Z5818 u106 106),Z1918,Z1918⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,Z3739⟩,⟨⟨Z1064,(R Z5344 u86 86),Z1064,Z1064⟩,⟨Z2140,(R (R Z6542 u40 40) u104 104),Z2140,Z2140⟩,⟨(R u63 Z3025 63),Z7758,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4304 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5369 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2211,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2211,Z2211⟩,⟨Z3094,Z7793,Z3094,Z3094⟩⟩,⟨⟨(R Z294 u86 86),Z4684,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1496 u94 94),Z5527,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2360 62),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z551 79),(R Z4884 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1798,Z5714,Z1798,Z1798⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7036,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3618⟩,⟨⟨(R u79 Z747 79),Z5159,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,(R Z5996 u68 68),Z1957,Z1957⟩,⟨Z2855,(R (R Z7614 u40 40) u104 104),Z2855,Z2855⟩,Z3813⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4436,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1265,(R Z5395 u86 86),Z1265,Z1265⟩,⟨Z2244,Z6700,Z2244,Z2244⟩,⟨(R u127 Z3164 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4764,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5548,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z6894 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3353⟩,⟨⟨(R u15 Z630 15),(R Z5082 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1827,Z5743,Z1827,Z1827⟩,⟨(R Z2670 u20 20),Z7133,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3663⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5179,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1993,(R (R (R Z6266 u40 40) u83 83) u104 104),Z1993,Z1993⟩,⟨(R u113 Z2946 113),(R Z7663 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3862⟩⟩,⟨⟨⟨Z194,Z4524,Z194,Z194⟩,⟨(R u30 Z1301 30),(R Z5424 u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2285,(R Z6738 u68 68),Z2285,Z2285⟩,⟨(R u63 Z3238 63),(R Z7846 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4806 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1659,Z5599,Z1659,Z1659⟩,⟨(R Z2478 u40 40),Z6969,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3445⟩,⟨⟨(R u30 Z688 30),Z5105,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1873,Z5784,Z1873,Z1873⟩,⟨Z2753,(R (R (R Z7300 u40 40) u83 83) u104 104),Z2753,Z2753⟩,Z3710⟩,⟨⟨Z935,(R Z5325 u86 86),Z935,Z935⟩,⟨Z2105,Z6342,Z2105,Z2105⟩,⟨(R u62 Z2984 62),(R (R Z7734 u40 40) u104 104),(R u62 Z2984 62),(R u62 Z2984 62)⟩,Z3886⟩⟩,⟨⟨⟨Z247,Z4604,Z247,Z247⟩,⟨(R Z1390 u92 92),(R Z5488 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2343,(R (R Z6819 u68 68) u92 92),Z2343,Z2343⟩,(R u127 Z3260 127)⟩,⟨⟨Z491,Z4836,Z491,Z491⟩,⟨Z1736,(R Z5656 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2530 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3542⟩,⟨⟨(R Z722 u94 94),Z5138,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1923,Z5832,Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R Z7390 u83 83),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z5350 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2144,Z6552,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z7762,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4260 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4328,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1217 88),(R (R Z5375 u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2219,(R (R Z6648 u40 40) u104 104),Z2219,Z2219⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7801 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z298 u86 86),Z4704,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u30 Z1502 30),Z5534,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u62 Z2364 62),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R Z3316 u126 126)⟩,⟨⟨(R u76 Z595 76),Z4894,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1808,Z5719,Z1808,Z1808⟩,⟨Z2594,(R Z7067 u83 83),Z2594,Z2594⟩,Z3633⟩,⟨⟨(R u79 Z751 79),Z5163,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1967,(R Z6016 u68 68),Z1967,Z1967⟩,⟨(R (R Z2883 u24 24) u40 40),Z7622,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4456,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1282 u81 81),(R (R Z5401 u86 86) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2250,(R Z6716 u68 68),Z2250,Z2250⟩,⟨(R u62 Z3185 62),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u62 Z3185 62),(R u62 Z3185 62)⟩⟩,⟨⟨Z349,(R Z4786 u86 86),Z349,Z349⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5556,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨(R u79 Z645 79),(R Z5086 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1834,(R Z5754 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2712 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3672⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5188,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2016,(R Z6280 u83 83),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4540,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1323 82),(R Z5436 u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2289 u106 106),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3248 127),(R Z7852 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2501 u104 104),(R Z6977 u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3467⟩,⟨⟨Z693,Z5113,Z693,Z693⟩,⟨Z1896,(R Z5798 u106 106),Z1896,Z1896⟩,⟨Z2769,(R Z7353 u83 83),Z2769,Z2769⟩,Z3719⟩,⟨⟨Z1023,(R Z5330 u86 86),Z1023,Z1023⟩,⟨Z2125,Z6448,Z2125,Z2125⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z7749 u40 40) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z4008⟩⟩,⟨⟨⟨Z262,(R Z4624 u106 106),Z262,Z262⟩,⟨Z1401,(R Z5492 u106 106),Z1401,Z1401⟩,⟨Z2348,(R (R Z6827 u68 68) u92 92),Z2348,Z2348⟩,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨Z502,Z4850,Z502,Z502⟩,⟨(R Z1760 u106 106),Z5661,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2535 113),(R (R Z7017 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3557⟩,⟨⟨(R u15 Z728 15),Z5142,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1931,(R Z5843 u106 106),Z1931,Z1931⟩,⟨(R u63 Z2820 63),(R (R Z7454 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3762⟩,⟨⟨(R u30 Z1085 30),(R Z5355 u86 86),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2148,(R (R Z6603 u40 40) u104 104),Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z7766 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4279 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4295 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1151 u24 24),(R Z5361 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,(R (R Z6630 u40 40) u104 104),Z2153,Z2153⟩,⟨Z3071,(R (R Z7777 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z275,(R Z4652 u106 106),Z275,Z275⟩,⟨Z1447,(R Z5514 u106 106),Z1447,Z1447⟩,⟨Z2353,(R Z6843 u68 68),Z2353,Z2353⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z530 15),Z4859,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1770,(R Z5691 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2543 49),(R Z7028 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3578⟩,⟨⟨(R u15 Z739 15),Z5149,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1942,Z5853,Z1942,Z1942⟩,⟨(R u127 Z2840 127),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4360,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5380 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2236,Z6656,Z2236,Z2236⟩,⟨(R u63 (R u62 Z3125 62) 63),(R (R Z7819 u40 40) u104 104),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4753,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u30 Z1508 30),Z5539,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2370,(R (R Z6875 u68 68) u116 116),Z2370,Z2370⟩,Z3321⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z5075 u86 86),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1815,Z5728,Z1815,Z1815⟩,⟨(R u113 Z2634 113),(R Z7108 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3642⟩,⟨⟨Z758,Z5170,Z758,Z758⟩,⟨(R Z1972 u104 104),(R (R Z6076 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7648 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4488 u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1288,(R Z5409 u86 86),Z1288,Z1288⟩,⟨Z2263,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2263,Z2263⟩,⟨(R u62 (R u30 Z3195 30) 62),(R Z7837 u116 116),(R u62 (R u30 Z3195 30) 62),(R u62 (R u30 Z3195 30) 62)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4793 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5570 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6936,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨(R u79 Z657 79),Z5093,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5768 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2732 113),Z7158,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5316 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z6320,Z2029,Z2029⟩,⟨(R u62 Z2966 62),(R Z7678 u92 92),(R u62 Z2966 62),(R u62 Z2966 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4572,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z5452,Z1343,Z1343⟩,⟨Z2319,(R Z6808 u68 68),Z2319,Z2319⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z452 65),Z4822,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,(R Z5636 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6992,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3517⟩,⟨⟨Z710,Z5128,Z710,Z710⟩,⟨Z1911,Z5807,Z1911,Z1911⟩,⟨(R Z2800 u126 126),(R Z7361 u83 83),(R Z2800 u126 126),(R Z2800 u126 126)⟩,Z3729⟩,⟨⟨Z1048,(R Z5338 u86 86),Z1048,Z1048⟩,⟨Z2137,(R Z6472 u92 92),Z2137,Z2137⟩,⟨Z3018,Z7754,Z3018,Z3018⟩,(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4300 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1159 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2159,(R (R Z6638 u40 40) u104 104),Z2159,Z2159⟩,⟨Z3087,(R (R Z7781 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z286,(R Z4668 u106 106),Z286,Z286⟩,⟨Z1491,Z5522,Z1491,Z1491⟩,⟨Z2357,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2357,Z2357⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4874,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1789,(R Z5710 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2549 49),Z7033,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613⟩,⟨⟨(R u79 Z744 79),Z5154,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1950 u40 40),(R (R Z5982 u68 68) u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2849 127),Z7595,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4408,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1260,(R Z5388 u86 86),Z1260,Z1260⟩,⟨Z2241,(R Z6690 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4758,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5544 u106 106),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2389,(R (R Z6882 u68 68) u116 116),Z2389,Z2389⟩,Z3328⟩,⟨⟨(R u15 Z619 15),(R Z5079 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1821,(R Z5736 u106 106),Z1821,Z1821⟩,⟨Z2658,(R (R Z7130 u40 40) u104 104),Z2658,Z2658⟩,Z3652⟩,⟨⟨(R u15 Z766 15),(R Z5175 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1976 u104 104),Z6164,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2932 49),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4508,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u30 Z1295 30),Z5420,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2276,(R (R Z6728 u68 68) u116 116),Z2276,Z2276⟩,⟨(R u63 Z3234 63),(R Z7843 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4797 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1606,Z5582,Z1606,Z1606⟩,⟨(R Z2475 u40 40),(R (R Z6964 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3415⟩,⟨⟨Z669,Z5100,Z669,Z669⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5775,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),Z7166,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3704⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z5321 u86 86),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z2087,Z6328,Z2087,Z2087⟩,⟨(R u62 Z2978 62),(R (R Z7685 u92 92) u116 116),(R u62 Z2978 62),(R u62 Z2978 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4592,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1383,Z5460,Z1383,Z1383⟩,⟨Z2330,(R (R Z6815 u68 68) u116 116),Z2330,Z2330⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z483 u12 12),Z4828,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1733,Z5653,Z1733,Z1733⟩,⟨(R u113 Z2526 113),(R Z6998 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3528⟩,⟨⟨Z719,Z5134,Z719,Z719⟩,⟨Z1919,(R Z5821 u106 106),Z1919,Z1919⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R (R Z7381 u40 40) u83 83) u104 104),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,Z3745⟩,⟨⟨Z1065,(R (R Z5345 u86 86) u106 106),Z1065,Z1065⟩,⟨Z2141,(R (R Z6543 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u63 Z3031 63),Z7759,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4308 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5370 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2212,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2212,Z2212⟩,⟨Z3096,(R (R Z7797 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z295,Z4688,Z295,Z295⟩,⟨(R Z1497 u94 94),Z5528,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2361,(R (R (R Z6864 u40 40) u68 68) u104 104),Z2361,Z2361⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z555 79),(R Z4885 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨(R u113 Z2575 113),(R Z7058 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3619⟩,⟨⟨(R u79 Z748 79),Z5160,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1958,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1958,Z1958⟩,⟨Z2859,(R (R (R Z7615 u40 40) u104 104) u116 116),Z2859,Z2859⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4444 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1267,(R (R Z5397 u86 86) u106 106),Z1267,Z1267⟩,⟨Z2245,Z6710,Z2245,Z2245⟩,⟨(R u127 Z3165 127),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4766,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1517 30),Z5551,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6898 u116 116),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,Z3357⟩,⟨⟨(R u15 Z631 15),(R Z5083 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1828,Z5747,Z1828,Z1828⟩,⟨(R Z2671 u20 20),(R Z7134 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3665⟩,⟨⟨(R u79 Z786 79),Z5181,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1999 u40 40),(R (R (R Z6267 u40 40) u83 83) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2947 113),(R Z7665 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4528 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1304,Z5427,Z1304,Z1304⟩,⟨(R u76 Z2286 76),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3241 63),Z7848,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2479 u40 40),(R Z6972 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3452⟩,⟨⟨Z689,(R Z5108 u106 106),Z689,Z689⟩,⟨Z1892,Z5786,Z1892,Z1892⟩,⟨(R u62 Z2755 62),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u62 Z2755 62),(R u62 Z2755 62)⟩,Z3713⟩,⟨⟨(R Z938 u20 20),(R Z5327 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2107,Z6348,Z2107,Z2107⟩,⟨Z2989,Z7736,Z2989,Z2989⟩,Z3930⟩⟩,⟨⟨⟨Z249,Z4608,Z249,Z249⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5489 u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2344,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z2344,Z2344⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z496 76),(R Z4842 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1737,Z5657,Z1737,Z1737⟩,⟨(R u113 Z2531 113),(R Z7006 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3543⟩,⟨⟨(R Z723 u94 94),Z5139,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1924,(R Z5838 u106 106),Z1924,Z1924⟩,⟨(R u63 Z2811 63),(R Z7394 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3759⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5352 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R Z7763 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4264 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4336,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5376 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2223,(R (R Z6649 u40 40) u104 104),Z2223,Z2223⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7802 u40 40) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z299 u86 86),Z4712,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u30 Z1503 30),(R Z5535 u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u62 Z2365 62),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3317⟩,⟨⟨(R u76 Z604 76),Z4899,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1809,Z5721,Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3635⟩,⟨⟨(R u79 Z752 79),(R Z5165 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1968,(R (R Z6018 u68 68) u116 116),Z1968,Z1968⟩,⟨(R (R Z2884 u24 24) u40 40),Z7629,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4472,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1283 u81 81),(R Z5404 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2253,(R Z6718 u68 68),Z2253,Z2253⟩,⟨(R u62 (R u30 Z3186 30) 62),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u62 (R u30 Z3186 30) 62),(R u62 (R u30 Z3186 30) 62)⟩⟩,⟨⟨Z353,(R Z4787 u86 86),Z353,Z353⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5557,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6928 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3378⟩,⟨⟨(R u79 Z646 79),Z5088,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1838,Z5755,Z1838,Z1838⟩,⟨(R u49 Z2717 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3680⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5190,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2024 u104 104),(R Z6292 u83 83),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4544,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,Z5443,Z1324,Z1324⟩,⟨Z2295,(R (R Z6777 u68 68) u83 83),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z446 65),Z4817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2502 u104 104),(R Z6978 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3498⟩,⟨⟨Z702,Z5116,Z702,Z702⟩,⟨Z1897,(R Z5799 u106 106),Z1897,Z1897⟩,⟨(R u62 Z2773 62),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u62 Z2773 62),(R u62 Z2773 62)⟩,Z3721⟩,⟨⟨Z1025,(R Z5331 u86 86),Z1025,Z1025⟩,⟨(R Z2130 u106 106),(R Z6456 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u126 126),(R (R Z7750 u40 40) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨Z263,Z4632,Z263,Z263⟩,⟨Z1407,Z5504,Z1407,Z1407⟩,⟨Z2349,(R (R Z6828 u68 68) u92 92),Z2349,Z2349⟩,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R Z510 u106 106),(R Z4852 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1761,Z5668,Z1761,Z1761⟩,⟨(R u113 Z2537 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3560⟩,⟨⟨(R u15 Z730 15),Z5144,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,(R Z5845 u106 106),Z1932,Z1932⟩,⟨(R u63 Z2823 63),(R (R Z7470 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3763⟩,⟨⟨Z1086,(R (R Z5356 u86 86) u106 106),Z1086,Z1086⟩,⟨Z2149,(R (R Z6604 u40 40) u104 104),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R Z7767 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4284 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24201 ok24201)
