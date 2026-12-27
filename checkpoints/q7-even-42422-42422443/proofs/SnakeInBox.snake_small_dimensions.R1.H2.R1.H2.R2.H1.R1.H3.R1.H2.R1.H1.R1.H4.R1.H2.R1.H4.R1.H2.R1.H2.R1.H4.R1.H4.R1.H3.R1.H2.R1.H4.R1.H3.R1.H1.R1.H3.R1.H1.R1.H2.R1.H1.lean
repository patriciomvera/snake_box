import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35215 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 134148203995224) (lf 90117)) (node (lf 29139809902597) (lf 13691805792) (lf 1098979475289178150) (lf 29139809902597)) (node (lf 999912930287337614) (lf 927851484870721564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306159669) (lf 1080983771027472474) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 900799099506311300) (lf 3441021) (lf 1044936277747367944) (lf 900799099506311300)) (node (lf 32439150206995) (lf 6641611572038928285712) (lf 97863783350322) (lf 32439150206995)) (node (lf 104576584825608357357961290) (lf 113256140750888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 74774039224328) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 85766403588124) (lf 7248314380) (lf 14161191059)) (node (lf 1116998273120780468) (lf 9150566924451595370512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925315) (lf 981896881033134132) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 105015306240036) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 1116991674574110772) (lf 4563746852) (lf 1286173)) (node (lf 56630687948871) (lf 1080969471201902616) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266859) (lf 1117002671636545600) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 1044957721042681906) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3408225) (lf 74772696367112) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 119857706958938) (lf 101167015542826) (lf 88859811120682653817520134)) (node (lf 12470404365078690807826) (lf 9298086840443081441308) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549861) (lf 1135020364117311566) (lf 16980549861) (lf 16980549861))) (node (node (lf 111061010333835) (lf 10939531331) (lf 990866692060708872) (lf 111061010333835)) (node (lf 8929043885775664726162) (lf 7896017190651223769104) (lf 945866984770912330) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 1135039055815114792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 14966784012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931262867980292) (lf 1116999920441557020) (lf 1098959680723779604) (lf 10182836931262867980292)) (node (lf 1581243) (lf 85768349646872) (lf 1581243) (lf 1581243)) (node (lf 6778560549) (lf 9150566944242804670516) (lf 6778560549) (lf 6778560549)) (node (lf 3408135) (lf 7248273444) (lf 3408135) (lf 3408135))) (node (node (lf 14832378013) (lf 1135007172595253302) (lf 108863999754276) (lf 14832378013)) (node (lf 7896134315035445444742) (lf 138552156323864) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 9150548936441364922432) (lf 7584210991) (lf 7584210991)) (node (lf 3408183) (lf 12819300460) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9933226117) (lf 3178861) (lf 74771354386440) (lf 9933226117)) (node (lf 1333122667058069512) (lf 109960826650640) (lf 120952453627946) (lf 1333122667058069512)) (node (lf 134155184259220) (lf 1080962874132037672) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577781975) (lf 9298276037806919712880) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 89620666875928) (lf 108856349065228) (lf 5301723143)) (node (lf 16443154611) (lf 918839886764048400) (lf 1098999263142838340) (lf 16443154611)) (node (lf 16980353181) (lf 981896880630480942) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 134155384815628) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 10939531304) (lf 7305712375291212873748) (lf 14429642899)) (node (lf 1564735) (lf 112161863352344) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 927853685638807606) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 122606687289382) (lf 3178773) (lf 3178773))) (node (node (lf 1826977) (lf 963875884313002048) (lf 990900775847247908) (lf 1826977)) (node (lf 12175328519691862294538) (lf 131948912312344) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 963883583377424462) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 127558314950724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 74772696612872) (lf 11208417415)) (node (lf 11745419407) (lf 7895909104260166680592) (lf 990893085037396018) (lf 11745419407)) (node (lf 1108007568553951430) (lf 13691846696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 1004393985495842824) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035172900632860393480) (lf 113260637044760) (lf 101167015542796) (lf 10035172900632860393480)) (node (lf 101717107859607) (lf 927853683088670736) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 900825490670485556) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 1004413777510744084) (lf 2023615) (lf 2023615))) (node (node (lf 1946378251) (lf 95668451147822) (lf 81371108933652) (lf 1946378251)) (node (lf 2105537) (lf 1116991671687872536) (lf 2105537) (lf 2105537)) (node (lf 132506789404873) (lf 109963645812794) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 14965997610) (lf 3473695) (lf 3473695))) (node (node (lf 2214797329) (lf 13423108192) (lf 91264028852262) (lf 2214797329)) (node (lf 14765629642) (lf 900818891990007836) (lf 14765629642) (lf 14765629642)) (node (lf 8255332435) (lf 138551887888480) (lf 8255332435) (lf 8255332435)) (node (lf 3260747) (lf 1099000917913403462) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 1099000919389798492) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 963883580894396494) (lf 91266713419814) (lf 10773348921001831055364)) (node (lf 7584096335) (lf 1080973872201596956) (lf 7584096335) (lf 7584096335)) (node (lf 13724936103172250681444) (lf 136353133035616) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1138699) (lf 3383707) (lf 74772696825864) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 7895990169053459496976) (lf 108863999754308) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 981902372551442472) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 1099000913752653832) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 109961632047132) (lf 127550328864780) (lf 14161240211)) (node (lf 1531963) (lf 1134986279256850448) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 1135019268364009524) (lf 1597603) (lf 1597603)) (node (lf 17248952513) (lf 12348809252) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 127550328487972) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 117661166649368) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 137454927306954) (lf 981896881838440512) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359023) (lf 12819300420) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3539297) (lf 666607514057605128) (lf 1089541)) (node (lf 819750800901554310) (lf 136350381572192) (lf 1098976173398310954) (lf 819750800901554310)) (node (lf 16309215443) (lf 981870487116922908) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 981902372954128470) (lf 2023543) (lf 2023543))) (node (node (lf 1206973497100812292) (lf 783715955024183312) (lf 81366276538380) (lf 1206973497100812292)) (node (lf 29140480991253) (lf 9150395787665754980368) (lf 134152767570008) (lf 29140480991253)) (node (lf 68725718605853) (lf 900819992709611566) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 122608834625548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12147990677) (lf 98966985670696) (lf 747678906567671828) (lf 12147990677)) (node (lf 1532061) (lf 98959536488472) (lf 1532061) (lf 1532061)) (node (lf 7449944167) (lf 9150666023434607001652) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 134153237332004) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 963872585778118714) (lf 120958627840036) (lf 270359)) (node (lf 128106595147913) (lf 1080977167783411736) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 1080969471202164800) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 108858027065412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 74774038741000) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 981863889643962384) (lf 990902974870536234) (lf 10994736881380318601250)) (node (lf 1761367) (lf 112162668757032) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 122607492390962) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 98966985670680) (lf 7248052236) (lf 11745239183)) (node (lf 134702591025301) (lf 864770299735310352) (lf 9002920943954426413126) (lf 134702591025301)) (node (lf 778331) (lf 1135019267961356334) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1004393986301149204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 138549404860456) (lf 801722104780570644) (lf 963870385950048390)) (node (lf 516143) (lf 1080959575597105176) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 1117004869988712502) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 1099000915765919782) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 1080969474624847936) (lf 115454627168292) (lf 1826971)) (node (lf 129207314784459) (lf 1135039055815114776) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194665) (lf 1117005970708299854) (lf 7584194665) (lf 7584194665)) (node (lf 3260741) (lf 134153237332036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271623) (lf 3277175) (lf 828760197098258440) (lf 13745036271623)) (node (lf 1581231) (lf 9297861653864642740240) (lf 891810587452407858) (lf 1581231)) (node (lf 9076798001593970114710) (lf 13422559272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 74773166587912) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1204243) (lf 119859854393368) (lf 97863783038988) (lf 1204243)) (node (lf 135801968320663) (lf 1080976070419546128) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 8855301945472603127860) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 1004423673115541524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644171) (lf 819754099167117364) (lf 91262283989028) (lf 3959644171)) (node (lf 581699) (lf 963870381587218456) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 963882482926272570) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 14966161450) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 131954818441328) (lf 828760199111524390) (lf 6509830161)) (node (lf 1802445) (lf 900819991501651996) (lf 1802445) (lf 1802445)) (node (lf 16577896691) (lf 963883583645859918) (lf 16577896691) (lf 16577896691)) (node (lf 3490127) (lf 1044957722653294666) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 134153237332076) (lf 1335429)) (node (lf 30239724216359) (lf 981902379597906006) (lf 990883183661350950) (lf 30239724216359)) (node (lf 184725470445646) (lf 981896879422521372) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712114419) (lf 1135043459230433400) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033271307) (lf 3539327) (lf 891787498916200456) (lf 5033271307)) (node (lf 100617462112403) (lf 9150368766067990708240) (lf 127555697705028) (lf 100617462112403)) (node (lf 121510733373595) (lf 1135024762163740712) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 12818087948) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496403) (lf 963859940924637212) (lf 747678904554389524) (lf 15944596496403)) (node (lf 11585104751532957909034) (lf 85764591550488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852597349) (lf 8855364995867386429492) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 14965833764) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875817996) (lf 927841589735833654) (lf 97861098684452) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 136352864600088) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639371844329750628) (lf 1135019269169315904) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162419) (lf 122608835559494) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 666607516205088776) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1135039058432458864) (lf 115461069619242) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 9298239962830412316700) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 9150666042126304673878) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 878307490117713936) (lf 101165002031116) (lf 1171471)) (node (lf 1387137825643986964) (lf 900819990696345616) (lf 134152767570028) (lf 1387137825643986964)) (node (lf 1567320846287716380) (lf 864786792409727022) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050869) (lf 120952655151116) (lf 17249050869) (lf 17249050869))) (node (node (lf 1677910035) (lf 105557613084712) (lf 9002758786880050085908) (lf 1677910035)) (node (lf 16980123829) (lf 117653515862040) (lf 16980123829) (lf 16980123829)) (node (lf 7986798663) (lf 918836590779252790) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 105015709843494) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 1116994973108994106) (lf 108856349327396) (lf 188431)) (node (lf 127556839325832) (lf 117654187327512) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194319) (lf 9298239982621621616704) (lf 16175194319) (lf 16175194319)) (node (lf 3522875) (lf 115461539381316) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 747672309497905160) (lf 4765048839)) (node (lf 1433647) (lf 1134986279256260624) (lf 1098993765584617514) (lf 1433647)) (node (lf 48934106488855) (lf 112163071459368) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 122609640030271) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222791) (lf 102265520603160) (lf 91264028819468) (lf 11745222791)) (node (lf 65424633258023) (lf 112163608985616) (lf 134148204101720) (lf 65424633258023)) (node (lf 1827031) (lf 1135002771931267118) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 801722103908155412) (lf 2105567) (lf 2105567))) (node (node (lf 48929945329673) (lf 837765199141748782) (lf 909828289731313684) (lf 48929945329673)) (node (lf 1564847) (lf 864790088797028376) (lf 1564847) (lf 1564847)) (node (lf 62129454227497) (lf 1116992771199860790) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490073) (lf 12819300394) (lf 3490073) (lf 3490073))) (node (node (lf 1564815) (lf 13691846819) (lf 134148203937828) (lf 1564815)) (node (lf 129206509461643) (lf 112160655343644) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 1080981571735781462) (lf 17248952553) (lf 17248952553)) (node (lf 3211591) (lf 945864779774967878) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 801715506368626696) (lf 22541666230281)) (node (lf 16174669969) (lf 109960826781712) (lf 1044932977064706098) (lf 16174669969)) (node (lf 66526963769369) (lf 113263388508200) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284664) (lf 945830694914506760) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570224147) (lf 131948912074776) (lf 115461069619212) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 9150512881256066826256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 963880283500363828) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 122605479493652) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 927840490224205876) (lf 891803990382395428) (lf 12550643867)) (node (lf 1663171) (lf 112162668757016) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 8855419042361449857082) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326245) (lf 122607895986226) (lf 3326245) (lf 3326245))) (node (node (lf 105563922071696) (lf 113263389204558) (lf 8560090982201348735014) (lf 105563922071696)) (node (lf 7449731143) (lf 900825489059872796) (lf 7449731143) (lf 7449731143)) (node (lf 16577880275) (lf 1117005970976735310) (lf 16577880275) (lf 16577880275)) (node (lf 3293521) (lf 1004423677276291154) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 74769206706184) (lf 1335431)) (node (lf 30239724199943) (lf 1117010366271782998) (lf 8560280133385698639910) (lf 30239724199943)) (node (lf 1728595) (lf 1135019266753396764) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 8855419053356566134862) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033517067) (lf 100066497421366) (lf 1044909887320686600) (lf 5033517067)) (node (lf 102816619585683) (lf 7084360451406527102992) (lf 108863999901766) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 131948912312360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 12818137100) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 85768349966364) (lf 891794094777729044) (lf 29139004497941)) (node (lf 16845856947) (lf 109961631989784) (lf 16845856947) (lf 16845856947)) (node (lf 7315693637) (lf 8855401024664405458996) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 14965997604) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 100066497658934) (lf 1044932977064558628) (lf 121506572230805)) (node (lf 118210990497927) (lf 119860458373144) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 9150512907644345892928) (lf 1957999) (lf 1957999)) (node (lf 3375413) (lf 14966784088) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 747672307484622856) (lf 2483200005)) (node (lf 57727112224777) (lf 810727101253746704) (lf 134152767569962) (lf 57727112224777)) (node (lf 16443400341) (lf 1080959575597105192) (lf 16443400341) (lf 16443400341)) (node (lf 16712130775) (lf 9298239996915272777818) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 89619862126608) (lf 91262015537164) (lf 5301739535)) (node (lf 12416622771) (lf 8043600150440423374864) (lf 1098993765584617540) (lf 12416622771)) (node (lf 139103053766861) (lf 1080973873409556526) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056887) (lf 12818677772) (lf 1056887) (lf 1056887))) (node (node (lf 3691175955) (lf 13690757160) (lf 81371108556820) (lf 3691175955)) (node (lf 2072757) (lf 136347495235608) (lf 2072757) (lf 2072757)) (node (lf 16040927463) (lf 963880283634581558) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 122606687125542) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 112163072270400) (lf 7248314404) (lf 1319067)) (node (lf 58829979639883) (lf 119853210615832) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 13691846752) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 120952655151172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3539315) (lf 9002758780282980319240) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 7084252365015470014480) (lf 101167015690290) (lf 11142112669538808283150)) (node (lf 135804116164807) (lf 105559559241768) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164312) (lf 1004384089891045384) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 13423108120) (lf 1098969576328445964) (lf 1187857)) (node (lf 11437512784544503480342) (lf 109960827240464) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321697) (lf 900822192135553076) (lf 6510321697) (lf 6510321697)) (node (lf 2056415) (lf 105013293121556) (lf 2056415) (lf 2056415))) (node (node (lf 10330573015638421454856) (lf 112161864310830) (lf 1098979474081218580) (lf 10330573015638421454856)) (node (lf 1441222253865320480) (lf 963869282075574296) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196222757368004648) (lf 8855301948771138011194) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522845) (lf 14965833770) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 117661166649379) (lf 1099005860212703268) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 1080949679992406044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 1080983770759037018) (lf 7852679251) (lf 7852679251)) (node (lf 3342663) (lf 1044957722384859206) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 909828288926007304) (lf 110510650499207)) (node (lf 131954281660560) (lf 79171279978512) (lf 9002902918560800620594) (lf 131954281660560)) (node (lf 1549304248956297240) (lf 131955086458920) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2056315) (lf 1004423672310235144) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 138549404860440) (lf 134152767569932) (lf 82814444134824463330082835)) (node (lf 136902151184567) (lf 9150548910053085855760) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 1117002670831239220) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 122606686879780) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 981891933230809140) (lf 91266713174052) (lf 12550627467)) (node (lf 1459221259480481796) (lf 927847081589604376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 963880284305670208) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 1004413779524010034) (lf 3424553) (lf 3424553))) (node (node (lf 352291) (lf 119860458971226) (lf 891813892429758502) (lf 352291)) (node (lf 131405532717255) (lf 864776896805077020) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 1080981572004216918) (lf 16309182643) (lf 16309182643)) (node (lf 3277139) (lf 122610311200856) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 134155384815704) (lf 90119)) (node (lf 55528894308389) (lf 131955086876784) (lf 945847186716393510) (lf 55528894308389)) (node (lf 1071978770998050958) (lf 963880281889751068) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329415221) (lf 1117012568046501978) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 109960357789828) (lf 3506557) (lf 101164197445640) (lf 109960357789828)) (node (lf 63225878454323) (lf 900815592649768976) (lf 1098976173398622258) (lf 63225878454323)) (node (lf 104575551798932480008470554) (lf 1080977167783411752) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255332443) (lf 122604674187272) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 134148203773964) (lf 12013723795)) (node (lf 136351858475188) (lf 9298140877041540218896) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 112162266415156) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 122607492284452) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 1116999922052169780) (lf 108856349114404) (lf 15944730714125)) (node (lf 47834057990151) (lf 1116998268757737496) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 1135017070146060352) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 122607492759602) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1044909887320064008) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 119859854442586) (lf 97861098684458) (lf 88859811120685952352403462)) (node (lf 12470512451469747699730) (lf 963856088607408156) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 9150666037728258162766) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944059559947) (lf 89619861536784) (lf 1044909887589253128) (lf 15944059559947)) (node (lf 8929061900174174208146) (lf 8043591143241168617488) (lf 111063023157322) (lf 8929061900174174208146)) (node (lf 1810525) (lf 1135043453861691432) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619436) (lf 12818350092) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537312403) (lf 1134996726765027356) (lf 747678904822841364) (lf 10537312403)) (node (lf 12953542813) (lf 1080949679992307736) (lf 12953542813) (lf 12953542813)) (node (lf 16443580645) (lf 1080962874132398132) (lf 16443580645) (lf 16443580645)) (node (lf 3457287) (lf 12818677796) (lf 3457287) (lf 3457287))) (node (node (lf 14832345237) (lf 864793393975787578) (lf 111063023042596) (lf 14832345237)) (node (lf 8486430125394151096454) (lf 963883575726948376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960527) (lf 981890278326222912) (lf 7449960527) (lf 7449960527)) (node (lf 3424567) (lf 14966784108) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3195245) (lf 74772696563720) (lf 1105927)) (node (lf 32438747488267) (lf 112159849906192) (lf 127550328700970) (lf 32438747488267)) (node (lf 16376283284) (lf 1116991671687872552) (lf 16376283284) (lf 16376283284)) (node (lf 16577781943) (lf 12818571276) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 107212852920344) (lf 5905874956) (lf 5301985295)) (node (lf 134702322573461) (lf 7600923328666862616592) (lf 127550597431364) (lf 134702322573461)) (node (lf 1135028616763637916) (lf 112161863761966) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 974959) (lf 105013292859412) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 131948911853603) (lf 7748434233061047418900) (lf 12282159239)) (node (lf 532543) (lf 963865983540641816) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 963882482657837110) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 1004423674323501094) (lf 3227925) (lf 3227925))) (node (node (lf 1269911) (lf 981890282822516800) (lf 108858899480612) (lf 1269911)) (node (lf 120410416455883) (lf 136347495694360) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 981897981886939214) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178821) (lf 12818677828) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 990866690986557448) (lf 13355901063)) (node (lf 16040452263) (lf 8043483056850111528976) (lf 1044936280565940274) (lf 16040452263)) (node (lf 999917328870719638) (lf 113263120072744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 1004400582565707784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956873) (lf 117658683621400) (lf 97861098684428) (lf 9731956873)) (node (lf 135802102669479) (lf 963882480107700240) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 918839889179967540) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 945837291984273428) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 1080959579020197934) (lf 1098959680724205588) (lf 3959660571)) (node (lf 12953526433) (lf 1135006070465789976) (lf 12953526433) (lf 12953526433)) (node (lf 136904835915977) (lf 1080973874214862906) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 122610311200810) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 13422559299) (lf 909818389160345638) (lf 4362346521)) (node (lf 1679562) (lf 810733701276532764) (lf 1679562) (lf 1679562)) (node (lf 8255332403) (lf 1117024662405972080) (lf 8255332403) (lf 8255332403)) (node (lf 3293515) (lf 1004418179181199434) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 127558314983528) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 113260637192270) (lf 1098969576328691750) (lf 88255274414891845003001860)) (node (lf 6510206993) (lf 1135017067730141212) (lf 6510206993) (lf 6510206993)) (node (lf 13724918087124272316468) (lf 138552156323936) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1006739467) (lf 3408255) (lf 1044909887320522760) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 8043564121643404345360) (lf 115461069619268) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 117654187327528) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 105013292728332) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 109961632309276) (lf 1098999263142838284) (lf 14161436819)) (node (lf 32439015923739) (lf 9150666003643397701648) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 7896134304032744914996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563659344281792) (lf 14966784036) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10477894764999764770828) (lf 109963377926198) (lf 7248101412) (lf 10477894764999764770828)) (node (lf 12027664488512300269574) (lf 119860189937688) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 112163071721536) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 12348809284) (lf 3440943) (lf 3440943)))) (node (node (node (lf 872488965) (lf 3162467) (lf 666607514460258312) (lf 872488965)) (node (lf 1035927981531652258) (lf 138549404860512) (lf 12348588074) (lf 1035927981531652258)) (node (lf 14430134419) (lf 8855419025868775440412) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 9150566962934502342742) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206980094371930122) (lf 810737552788455440) (lf 747678904554258444) (lf 1206980094371930122)) (node (lf 64324987412517) (lf 9297969740255699828752) (lf 1098999267706437724) (lf 64324987412517)) (node (lf 68725987057693) (lf 900822191732899886) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599029) (lf 115461539381260) (lf 16980599029) (lf 16980599029))) (node (node (lf 12147925125) (lf 100066497314856) (lf 7748380189865518874644) (lf 12147925125)) (node (lf 2072763) (lf 105557411561496) (lf 2072763) (lf 2072763)) (node (lf 7047274567) (lf 9298239976024551850036) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 134148203995172) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 963877535123947578) (lf 127555697704996) (lf 221207)) (node (lf 15570903238) (lf 1117005965339246616) (lf 15570903238) (lf 15570903238)) (node (lf 110620845065368920025317422) (lf 1116998268757999680) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391803) (lf 122608834625604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3342701) (lf 1098953083654012936) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 79171279847440) (lf 1044946171204288554) (lf 10994736874783047434250)) (node (lf 48934106587207) (lf 102261024309288) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393817) (lf 14965833791) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13892722831) (lf 107214463729688) (lf 134148203511820) (lf 13892722831)) (node (lf 16443154581) (lf 8855301925681393827856) (lf 990900775847395398) (lf 16443154581)) (node (lf 778327) (lf 963865984212058158) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 105013292908564) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346069) (lf 138546787147816) (lf 9002812830075578630164) (lf 48929945346069)) (node (lf 1581247) (lf 1116988373152940056) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 1135019268498227254) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 105015306240042) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 1080971125838446656) (lf 1098993765584617508) (lf 1237135)) (node (lf 129206375243915) (lf 1135043453861691416) (lf 129206375243915) (lf 129206375243915)) (node (lf 8657969261) (lf 1135020369217814606) (lf 8657969261) (lf 8657969261)) (node (lf 3293509) (lf 134148203995204) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541129293831) (lf 3375481) (lf 801715505026449416) (lf 22541129293831)) (node (lf 1433745) (lf 783705503087001616) (lf 945853783786160178) (lf 1433745)) (node (lf 66526963769431) (lf 131954818023464) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 122604673859592) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 10939531288) (lf 1098976173398310924) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1117004867438575632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 9150449850652492824628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1044957719029415956) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 864790095440904244) (lf 801731996492808228) (lf 6107389979)) (node (lf 614467) (lf 981884780365135896) (lf 614467) (lf 614467)) (node (lf 136905372803273) (lf 112162669068346) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227941) (lf 134153237332010) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 131954818023491) (lf 801731997700866086) (lf 6510092321)) (node (lf 1695823) (lf 918834390011133980) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 981897982155374670) (lf 16846332147) (lf 16846332147)) (node (lf 3211601) (lf 122609103372362) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 134148204101727) (lf 1597573)) (node (lf 25841275035655) (lf 117658683703382) (lf 1044926379995103270) (lf 25841275035655)) (node (lf 184724396556304) (lf 112160655802396) (lf 184724396556304) (lf 184724396556304)) (node (lf 136905641320629) (lf 963883576398102606) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2885804043) (lf 10939293720) (lf 909801897425715208) (lf 2885804043)) (node (lf 133602945179827) (lf 9297942718657935556624) (lf 12348915780) (lf 133602945179827)) (node (lf 138003407855819) (lf 119853210615848) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 6375637004) (lf 16846250171) (lf 16846250171))) (node (node (lf 29138736029715) (lf 963877533110681628) (lf 81366679322644) (lf 29138736029715)) (node (lf 11585104751532957909018) (lf 783712100156669976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258181) (lf 9150512901047276126260) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 122608834625572) (lf 3227907) (lf 3227907))) (node (node (lf 10478164980977407000588) (lf 963870386754863158) (lf 891810587452260388) (lf 10478164980977407000588)) (node (lf 127007486189767) (lf 138551887888408) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868458) (lf 7896134310629814681664) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277107) (lf 122609103994954) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 666607517547266056) (lf 1409392645)) (node (lf 22542605918217) (lf 1135043456478969976) (lf 12348751914) (lf 22542605918217)) (node (lf 8929206034056095482002) (lf 109962840096808) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113038991888536552793096246) (lf 9298276023513268551766) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1140973579) (lf 109964250185744) (lf 81368424022028) (lf 1140973579)) (node (lf 1387172460461703204) (lf 918834389205827600) (lf 108857557303364) (lf 1387172460461703204)) (node (lf 14832853197) (lf 112163609231406) (lf 14832853197) (lf 14832853197)) (node (lf 17249050845) (lf 122610311200780) (lf 17249050845) (lf 17249050845))) (node (node (lf 1677910023) (lf 13423108136) (lf 801722100888190996) (lf 1677910023)) (node (lf 1581213) (lf 119852807553048) (lf 1581213) (lf 1581213)) (node (lf 7986798631) (lf 900825490804703286) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 122607895887910) (lf 3195149) (lf 3195149))) (node (node (lf 778263) (lf 1116999922454822970) (lf 5906137124) (lf 778263)) (node (lf 127556839325832) (lf 1080981565829988376) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194287) (lf 113263389507662) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 115455096930372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79187223900077411688054791) (lf 3457393) (lf 747672310840082440) (lf 79187223900077411688054791)) (node (lf 25841409253391) (lf 702640709391581200) (lf 120952453791786) (lf 25841409253391)) (node (lf 103366625961301253300994070) (lf 927847081589604392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926621024345) (lf 127558314950719) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13892706439) (lf 107214866432024) (lf 91265370996748) (lf 13892706439)) (node (lf 11437260579116744491030) (lf 927851484065415184) (lf 1099005860212736104) (lf 11437260579116744491030)) (node (lf 1827023) (lf 9298239972726016966702) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 1004400583371014164) (lf 2105535) (lf 2105535))) (node (node (lf 10330320810210796666888) (lf 864786796906020910) (lf 101165002588180) (lf 10330320810210796666888)) (node (lf 1581121) (lf 109963242799128) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 9150666024534118629430) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 14966784042) (lf 3375389) (lf 3375389))) (node (node (lf 1826959) (lf 13691846851) (lf 1044956066809085988) (lf 1826959)) (node (lf 129207314768011) (lf 927827290380107804) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541480) (lf 1117010368754810966) (lf 140753663541480) (lf 140753663541480)) (node (lf 3227975) (lf 1004418178912763974) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9002812823478508863496) (lf 9739988966106397196292)) (node (lf 1581201) (lf 112159850037264) (lf 97863783186482) (lf 1581201)) (node (lf 1549304248956297302) (lf 117661435084840) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1121531563521933496) (lf 1004418174752014344) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3422773267) (lf 136350381572120) (lf 12348751884) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 9298086833846011674640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 981894682009878580) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1098959680724262932) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 963869287243235380) (lf 945847186716147748) (lf 14698127515)) (node (lf 1728707) (lf 1116994970222805016) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465800) (lf 9150566947541339553850) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162407) (lf 105015306387506) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 113263388508227) (lf 801732000385220646) (lf 1335331)) (node (lf 5302181903) (lf 918839887569354780) (lf 5302181903) (lf 5302181903)) (node (lf 16577880243) (lf 1135020369486250062) (lf 16577880243) (lf 16577880243)) (node (lf 3342673) (lf 1044957723190165586) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597575) (lf 3293533) (lf 747672307484426248) (lf 1597575)) (node (lf 56628003266567) (lf 1117010368419266646) (lf 1044926380263669798) (lf 56628003266567)) (node (lf 63228026216531) (lf 7896134290838605381660) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114405) (lf 9150566958536455831630) (lf 16712114405) (lf 16712114405))) (node (node (lf 80396297311661228071944203) (lf 105564055560256) (lf 74774039166984) (lf 80396297311661228071944203)) (node (lf 133603213631667) (lf 900818891184701456) (lf 1044943977549987910) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 136347495694376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 105015306240012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29139004465157) (lf 107212853477404) (lf 81369766330388) (lf 29139004465157)) (node (lf 16845856923) (lf 112160655245336) (lf 16845856923) (lf 16845856923)) (node (lf 7315693605) (lf 9150548929844295155764) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 122610311200804) (lf 3293443) (lf 3293443))) (node (node (lf 14832345243) (lf 1080963977066709046) (lf 97863783039012) (lf 14832345243)) (node (lf 127008023109831) (lf 13690994712) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 9298086860234290741312) (lf 7584211051) (lf 7584211051)) (node (lf 3391797) (lf 122610311954524) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 74769609555976) (lf 4630683653)) (node (lf 1333088032240467976) (lf 819734300642705424) (lf 108856349327402) (lf 1333088032240467976)) (node (lf 16443482261) (lf 109963242799144) (lf 16443482261) (lf 16443482261)) (node (lf 16712130743) (lf 1117024657037197408) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239499) (lf 1080953530431176720) (lf 97859890610188) (lf 3154239499)) (node (lf 101716973740181) (lf 9297978747454954586128) (lf 127550328864836) (lf 101716973740181)) (node (lf 121510733389981) (lf 1135017068938100782) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056863) (lf 7248535564) (lf 1056863) (lf 1056863))) (node (node (lf 5838659591) (lf 113260637044776) (lf 1098959680723828756) (lf 5838659591)) (node (lf 16980025501) (lf 138546786926616) (lf 16980025501) (lf 16980025501)) (node (lf 16577798375) (lf 109963377377334) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 1004411579695415334) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 112163273834560) (lf 134148203773988) (lf 1319063)) (node (lf 50033081278475) (lf 1080983764853276696) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 131955087179888) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 122610311200836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 101164196904968) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 900805697044971536) (lf 891813893235064882) (lf 11142328850567594852390)) (node (lf 118211661586583) (lf 1080969471201902632) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417176) (lf 105012487553032) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1140973581) (lf 13423370264) (lf 12348375052) (lf 1140973581)) (node (lf 101717107957927) (lf 1080973871396290576) (lf 101717107957927) (lf 101717107957927)) (node (lf 8657838169) (lf 837768493180338228) (lf 8657838169) (lf 8657838169)) (node (lf 2056383) (lf 81370236354580) (lf 2056383) (lf 2056383))) (node (node (lf 10330573015638421438472) (lf 927837191689322542) (lf 1044916484390289428) (lf 10330573015638421438472)) (node (lf 1441222253865320480) (lf 981883680853491736) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860044840) (lf 927851486883987514) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359007) (lf 122608834625578) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 117661167280214) (lf 134148204101668) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 1116978477548240924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 1135026966287581274) (lf 7852679219) (lf 7852679219)) (node (lf 3162443) (lf 108858899685446) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 945857085945036808) (lf 110510650499205)) (node (lf 1466419) (lf 1080943082922639376) (lf 9002920932959310135346) (lf 1466419)) (node (lf 1794139) (lf 136353133035560) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 1044940126038065160) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 138546787147800) (lf 115454224400396) (lf 10134659219)) (node (lf 136902151184565) (lf 9298122862643030704144) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892547) (lf 1135017069340753972) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 12818137124) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 98966986031156) (lf 1098969576328445988) (lf 14698111115)) (node (lf 1459221259480481796) (lf 963875879145439256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 981894682815184960) (lf 8255283307) (lf 8255283307)) (node (lf 3457321) (lf 1004418177570586674) (lf 3457321) (lf 3457321))) (node (node (lf 417827) (lf 119860459233370) (lf 101166210547750) (lf 417827)) (node (lf 113813078204559) (lf 8855301932278463594524) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 1117010369023246422) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3293523) (lf 127558314950744) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 1044957723861254236) (lf 155655)) (node (lf 10773132748219717271556) (lf 136353133650040) (lf 91265371242534) (lf 10773132748219717271556)) (node (lf 1071978770998018190) (lf 981894680399265820) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 1135026966556016730) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 109960827576454) (lf 3539325) (lf 1098979473275912200) (lf 109960827576454)) (node (lf 32439284424723) (lf 918829991159250960) (lf 9003056040948131495986) (lf 32439284424723)) (node (lf 104576584825608357357961242) (lf 1117005965339246632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1098983321566609416) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 1098987168514752524) (lf 14161207443)) (node (lf 136352328261814) (lf 1080943082923098128) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990851) (lf 1080976072835465268) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 12348547108) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237069845) (lf 1135014320561684532) (lf 111055640805412) (lf 51129237069845)) (node (lf 56630151012359) (lf 13691846680) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943819) (lf 927853686309896256) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 1098983324385181746) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3490145) (lf 74774038544392) (lf 1597587)) (node (lf 100617059360903) (lf 131952334995552) (lf 909824986230177834) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 8855401011470265925660) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443547829) (lf 9298239990318203011150) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559941) (lf 734172510832263184) (lf 9003056017858387312648) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 810727104206766096) (lf 127555697705048) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 810743596881182766) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 6375899148) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12147925139) (lf 1135014318951071772) (lf 6567788569145960087572) (lf 12147925139)) (node (lf 16980123835) (lf 1116978477548142616) (lf 16980123835) (lf 16980123835)) (node (lf 16376463589) (lf 1116991671688233012) (lf 16376463589) (lf 16376463589)) (node (lf 3178761) (lf 7248535588) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084564) (lf 109964250529850) (lf 115461069619236) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 981897974504865816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960495) (lf 8855419045659984740416) (lf 7449960495) (lf 7449960495)) (node (lf 3473719) (lf 134153237889140) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 990866690986508296) (lf 1006706695)) (node (lf 58827831894059) (lf 927820693310210064) (lf 134148203773994) (lf 58827831894059)) (node (lf 134155184259220) (lf 1080963973643681832) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577650871) (lf 12818571300) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 10939072536) (lf 120952453365772) (lf 9731956875)) (node (lf 12416622741) (lf 7896071233846752313360) (lf 1099005860212703300) (lf 12416622741)) (node (lf 1826911) (lf 1080976072432812078) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 81370236092436) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 131952334995496) (lf 801722103438393364) (lf 14429642887)) (node (lf 516155) (lf 981880382318559256) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 112162400632886) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 1044957720237375526) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 105564055797824) (lf 1098987168514752548) (lf 1269903)) (node (lf 129206509478091) (lf 138546787385368) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211053) (lf 113263120220238) (lf 7584211053) (lf 7584211053)) (node (lf 3195205) (lf 7248535620) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 1044909887320309768) (lf 13356032135)) (node (lf 16040452239) (lf 702640713149677584) (lf 101167016017970) (lf 16040452239)) (node (lf 1108007568553951382) (lf 117661166649384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 105015709597704) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805715081) (lf 117660831105048) (lf 990889780730806284) (lf 10805715081)) (node (lf 100617327796375) (lf 981896878617214992) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 7600923348458071916596) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1004418175557320724) (lf 1958079) (lf 1958079))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 9003056024455457079316) (lf 6107144219)) (node (lf 1597507) (lf 109963377033240) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 1135017069743407162) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 127558314950698) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 13423370336) (lf 1044926379994726438) (lf 6509830169)) (node (lf 14765629642) (lf 8855247889082935050268) (lf 14765629642) (lf 14765629642)) (node (lf 7718199347) (lf 1135039060915486832) (lf 7718199347) (lf 7718199347)) (node (lf 3342667) (lf 122609103208522) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1099005860212703327) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1080977171206242382) (lf 9002920926362240368678) (lf 10773348927598900822020)) (node (lf 7583948817) (lf 927853683893977116) (lf 7583948817) (lf 7583948817)) (node (lf 13724936101522781798452) (lf 1117024662674407536) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1812045835) (lf 3441023) (lf 74774039003144) (lf 1812045835)) (node (lf 92487031319406406267060242) (lf 783705506442493968) (lf 12348751940) (lf 92487031319406406267060242)) (node (lf 121510733439131) (lf 1080981565829988392) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 81370235961356) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 112161126055964) (lf 1099005860212703244) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 9298239956233342550032) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 8043708256622689763380) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 12818350116) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 109964250497078) (lf 134148203560996) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 13422559256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 1080976073640771648) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457327) (lf 14966784068) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 6567707497755597504520) (lf 1409359877)) (node (lf 1035923583015338118) (lf 138551552344160) (lf 108863999754282) (lf 1035923583015338118)) (node (lf 16309248211) (lf 1080949679992864796) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 1080981565830070358) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206980094170578948) (lf 819744752043212816) (lf 81366679191564) (lf 1206980094170578948)) (node (lf 64324987412501) (lf 6863008529720864587792) (lf 127555697737832) (lf 64324987412501)) (node (lf 1567320846489067610) (lf 918836590242381870) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599005) (lf 122609640030220) (lf 16980599005) (lf 16980599005))) (node (node (lf 810733704834072708) (lf 102265520603176) (lf 8560036929110215540756) (lf 810733704834072708)) (node (lf 16980074653) (lf 13422100504) (lf 16980074653) (lf 16980074653)) (node (lf 7047274535) (lf 9298276004821570879540) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 134155384815652) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 981886984287633466) (lf 12348915748) (lf 221199)) (node (lf 13490503816) (lf 1135020364117164056) (lf 13490503816) (lf 13490503816)) (node (lf 16175194347) (lf 1135012667535917120) (lf 16175194347) (lf 16175194347)) (node (lf 3440955) (lf 111057050353732) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 3211631) (lf 747672307753074696) (lf 4764852231)) (node (lf 10994736881380117200906) (lf 1080943082922508304) (lf 111057922768938) (lf 10994736881380117200906)) (node (lf 65426915254355) (lf 1080966172666970152) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440295513) (lf 12818571332) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11745222795) (lf 100066497314840) (lf 801731996492808204) (lf 11745222795)) (node (lf 1098979476296319124) (lf 9150449830861283524624) (lf 9002956974950468698186) (lf 1098979476296319124)) (node (lf 778319) (lf 9150548926545760272430) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 81370236141588) (lf 2105591) (lf 2105591))) (node (node (lf 18143619751945) (lf 810743601377476654) (lf 101165002424340) (lf 18143619751945)) (node (lf 1564859) (lf 1135002771930857496) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 963870382258569270) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408153) (lf 122607492284458) (lf 3408153) (lf 3408153))) (node (node (lf 1564823) (lf 1116998271643877440) (lf 127550328864804) (lf 1564823)) (node (lf 129207314800843) (lf 864776894657396764) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 981902379933450326) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 134155384815684) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 7305712368694143107080) (lf 22541666164743)) (node (lf 1974447) (lf 810727101253877776) (lf 97862441009202) (lf 1974447)) (node (lf 53332287348761) (lf 136352864600104) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284712) (lf 1004411577682149384) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422724115) (lf 13087014936) (lf 12348588044) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1135019265948090384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 112163609280564) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 105013293449236) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 109964250480692) (lf 101166210138148) (lf 10537361555)) (node (lf 680003) (lf 1080963973643681816) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 1135019268766662714) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260709) (lf 134155384815658) (lf 3260709) (lf 3260709))) (node (node (lf 10805813393) (lf 136352865214584) (lf 801731999043043366) (lf 10805813393)) (node (lf 5302214727) (lf 900822190524940316) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 113263388655694) (lf 16443662547) (lf 16443662547)) (node (lf 3244369) (lf 1099000918181838922) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 134155384815724) (lf 1138823)) (node (lf 56628003282983) (lf 117660831187030) (lf 91266713583654) (lf 56628003282983)) (node (lf 184725470298128) (lf 1080976071224852508) (lf 184725470298128) (lf 184725470298128)) (node (lf 16980549875) (lf 9150548944137946316878) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033287691) (lf 95668450910254) (lf 945830694444744712) (lf 5033287691)) (node (lf 133603213615283) (lf 6715425569931664982032) (lf 134152767569988) (lf 133603213615283)) (node (lf 120410684874907) (lf 1080983764853276712) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 14965571596) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004465171) (lf 981891931620196380) (lf 101165002162196) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 810733698323546136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258149) (lf 8043744285419708792884) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 122609103093796) (lf 3252619) (lf 3252619))) (node (node (lf 10478164982626875768844) (lf 981884785264377910) (lf 945853783786012708) (lf 10478164982626875768844)) (node (lf 113812943986823) (lf 113263388508184) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441399517284) (lf 927847082797678656) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309875) (lf 122609640865874) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 666607518889443336) (lf 2483134469)) (node (lf 57727112241189) (lf 702640708586242064) (lf 127555697705002) (lf 57727112241189)) (node (lf 16443482323) (lf 112161863352360) (lf 16443482323) (lf 16443482323)) (node (lf 16712130803) (lf 1080983764853325914) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 81371108376588) (lf 1140973575)) (node (lf 1387172460461703188) (lf 7600878292670588829712) (lf 1098987168514752580) (lf 1387172460461703188)) (node (lf 16980353243) (lf 963880283097710638) (lf 16980353243) (lf 16980353243)) (node (lf 16980549853) (lf 127556167467020) (lf 16980549853) (lf 16980549853))) (node (node (lf 3691192343) (lf 13423370280) (lf 101165002211348) (lf 3691192343)) (node (lf 2072769) (lf 6442778648) (lf 2072769) (lf 2072769)) (node (lf 6912794663) (lf 864791190456238134) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 105014501081126) (lf 3244301) (lf 3244301))) (node (node (lf 778255) (lf 1135009371618508858) (lf 120952453627940) (lf 778255)) (node (lf 15570903176) (lf 1117010363385823256) (lf 15570903176) (lf 15570903176)) (node (lf 16040943823) (lf 117661436018774) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 122609640030276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 8117315064743311228936) (lf 9597689991)) (node (lf 61026049810471) (lf 6420169578360718196752) (lf 127550328864810) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 963875879145439272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515496) (lf 105012487356424) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892968591) (lf 105564055535640) (lf 1044926379994693644) (lf 13892968591)) (node (lf 11437512784544503578662) (lf 963880281084444688) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321753) (lf 819754094670823476) (lf 6510321753) (lf 6510321753)) (node (lf 2056439) (lf 105015709696020) (lf 2056439) (lf 2056439))) (node (node (lf 10330573015638421454868) (lf 109962841055278) (lf 1044936278552674324) (lf 10330573015638421454868)) (node (lf 175926223028256) (lf 112162266054680) (lf 175926223028256) (lf 175926223028256)) (node (lf 13282196226605860044900) (lf 900825491073138746) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 12818350122) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 113263120769102) (lf 1098999263142838308) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 963856087935942684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 1135024767264325718) (lf 1990771) (lf 1990771)) (node (lf 3260743) (lf 122608834773062) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 101164197117960) (lf 9740061023700435124228)) (node (lf 1974465) (lf 927820693310341136) (lf 1098976173398458418) (lf 1974465)) (node (lf 1549291054346977304) (lf 119860458373160) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153058410315186360) (lf 122604674023432) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 136352529055768) (lf 127555697704972) (lf 5570256915)) (node (lf 106115288719541) (lf 963849491537641488) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 109963243159604) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 1099000914557960212) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 963877534721294388) (lf 91265370996772) (lf 12550627475)) (node (lf 178127595151426) (lf 109964048203800) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117024664621449416) (lf 112163609378880) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309863) (lf 122607492431922) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 117661435715670) (lf 9002812839971183280166) (lf 303139)) (node (lf 61028197556239) (lf 7600923335263932383260) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315731) (lf 981902380201885782) (lf 16846315731) (lf 16846315731)) (node (lf 3162451) (lf 122609640243282) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 101164196659208) (lf 1204363)) (node (lf 56628540137479) (lf 1135024764781297750) (lf 9003056034351061729318) (lf 56628540137479)) (node (lf 50033618214931) (lf 927827291588378652) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205941) (lf 1080977167783559246) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624270987) (lf 13423370275) (lf 1098953083654438920) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 918833289694183440) (lf 108864000065606) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 138546787385384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 122607492284428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182728842672787832836) (lf 1080953531236483100) (lf 1044916484390027284) (lf 10182728842672787832836)) (node (lf 1126004372998078618) (lf 963856087935844376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 981883681256456244) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 127556167467044) (lf 3318163) (lf 3318163))) (node (node (lf 10805813397) (lf 1116992774085738550) (lf 1098976173398310948) (lf 10805813397)) (node (lf 118211393151111) (lf 131955086458904) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 963875879816708160) (lf 7584211047) (lf 7584211047)) (node (lf 3424565) (lf 127556168122472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 801715503818375176) (lf 4630814725)) (node (lf 1333122667058085924) (lf 837748699420622864) (lf 111055641018410) (lf 1333122667058085924)) (node (lf 16376365266) (lf 927840484519739432) (lf 16376365266) (lf 16376365266)) (node (lf 16577880279) (lf 1135039055815114848) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 1116982327450206224) (lf 12348325900) (lf 5301723147)) (node (lf 134702591025331) (lf 918836588229115920) (lf 7248478276) (lf 134702591025331)) (node (lf 16980353229) (lf 927853685101936686) (lf 16980353229) (lf 16980353229)) (node (lf 1007735) (lf 134153237331980) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 117658683621416) (lf 828760197903564820) (lf 5838921751)) (node (lf 2072733) (lf 810743593928343576) (lf 2072733) (lf 2072733)) (node (lf 15638257863) (lf 1080973873946427446) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 1004413778718703654) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 927847087293972544) (lf 909835981346619428) (lf 1319055)) (node (lf 12175328519692063694914) (lf 1117012562409111576) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 136353133691000) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 127556167467076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 74771354435592) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 918820095554453520) (lf 945857088763609138) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 1116998268757737512) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710125199448) (lf 74773166325768) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 18143082815497) (lf 13691543576) (lf 111055640805388) (lf 18143082815497)) (node (lf 101717107957911) (lf 1117002668415320080) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471084095537184) (lf 8855274923874838855732) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 122605479165972) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 963865988708352046) (lf 1098959680724041748) (lf 1269787)) (node (lf 1581241) (lf 98962489376792) (lf 1581241) (lf 1581241)) (node (lf 13282196226605860028456) (lf 963880283903017018) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408159) (lf 122609103093802) (lf 3408159) (lf 3408159))) (node (node (lf 4362346525) (lf 117661167542358) (lf 801731996492840998) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 900815593455075356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 131954818023520) (lf 7986896979) (lf 7986896979)) (node (lf 3195211) (lf 122608834936902) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 101164197281800) (lf 79174032212100)) (node (lf 32439284441139) (lf 1116971880478474256) (lf 8560235103986494619698) (lf 32439284441139)) (node (lf 51133398278219) (lf 138552156323880) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 1044957718224109576) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 138551552344088) (lf 5906137100) (lf 10403094675)) (node (lf 105565532897460) (lf 981863890047156240) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892515) (lf 927853685504589876) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 6375686180) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 1080962874132037667) (lf 97859890659364) (lf 14698373275)) (node (lf 1459221259480481796) (lf 981890277923356696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 109964048465984) (lf 7315742795) (lf 7315742795)) (node (lf 3506473) (lf 122607492595762) (lf 3506473) (lf 3506473))) (node (node (lf 1368227) (lf 13690994723) (lf 1044936279760633894) (lf 1368227)) (node (lf 131405532717199) (lf 9298023790048298139676) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1135024767532761174) (lf 2007157) (lf 2007157)) (node (lf 3342675) (lf 7248535640) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155659) (lf 3277145) (lf 122610311331932) (lf 155659)) (node (lf 10773348927599102173218) (lf 138552156905596) (lf 1044926379994939430) (lf 10773348927599102173218)) (node (lf 8781650092016033906830) (lf 109961632546844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300533) (lf 131955086458976) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 109960827576452) (lf 3359103) (lf 909801896486141960) (lf 109960827576452)) (node (lf 63225878470707) (lf 7600842263873569800208) (lf 1098976173398786098) (lf 63225878470707)) (node (lf 104576584825608357357895706) (lf 1135020364117164072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 1098953083654496264) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 1098993765584617484) (lf 12013756563)) (node (lf 136352328261812) (lf 1116971880478933008) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990819) (lf 1117004869854494772) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 12819300388) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 837769597188259894) (lf 5905924132) (lf 18143888187405)) (node (lf 56630687883271) (lf 113263120072728) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 963882483328925760) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 1099000916571226162) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1098953083653816328) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 131954482479200) (lf 97863783039018) (lf 127005875364007)) (node (lf 14698602707) (lf 9150548916650155622428) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040563618513076) (lf 9298276019115222040654) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887580933094851559428) (lf 89619861667856) (lf 1098953083654602760) (lf 9887580933094851559428)) (node (lf 1482805) (lf 8855247882485865283600) (lf 12348915800) (lf 1482805)) (node (lf 53332555816989) (lf 9150395804158429397038) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 14965833740) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537312389) (lf 95668450738216) (lf 828753600833699860) (lf 10537312389)) (node (lf 1532085) (lf 1134992876326060056) (lf 1532085) (lf 1532085)) (node (lf 1892455) (lf 1135006070466150452) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 14966161444) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 112163273785402) (lf 12348751908) (lf 270363)) (node (lf 8486466157489704943750) (lf 113256140750872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 9298140903429819285568) (lf 7449927727) (lf 7449927727)) (node (lf 3522871) (lf 134155385372788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3260781) (lf 1044909887320260616) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 963849490866044944) (lf 1098987168514752554) (lf 10994520702000933650442)) (node (lf 16376365204) (lf 109963645501480) (lf 16376365204) (lf 16376365204)) (node (lf 9150697582724241866934) (lf 122606687084582) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 95668450738200) (lf 127550328438796) (lf 9731956871)) (node (lf 16443187381) (lf 8043645186436697161744) (lf 134148204101700) (lf 16443187381)) (node (lf 794719) (lf 1117004869451841582) (lf 794719) (lf 794719)) (node (lf 909407) (lf 122605478903828) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 131948912074792) (lf 8560090972305744085012) (lf 14429905047)) (node (lf 516151) (lf 95663954444312) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1080976072969682998) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 122606687453222) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 105559559266368) (lf 111056580591652) (lf 1564827)) (node (lf 113813212455051) (lf 1117024657037197336) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211049) (lf 1080977173689270350) (lf 7584211049) (lf 7584211049)) (node (lf 3227973) (lf 14966161476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1098953083654062088) (lf 1122313)) (node (lf 1071961176664227982) (lf 8855139796094808195088) (lf 1098979476094484530) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 119860189937704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283577) (lf 122607895642120) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 87970662170760) (lf 119857706909720) (lf 1044932977064558604) (lf 87970662170760)) (node (lf 135801968418983) (lf 112159850496016) (lf 135801968418983) (lf 135801968418983)) (node (lf 843843) (lf 864790090944610356) (lf 843843) (lf 843843)) (node (lf 1827007) (lf 122605479329812) (lf 1827007) (lf 1827007))) (node (node (lf 3959644179) (lf 1135002774548742190) (lf 1098959680724369428) (lf 3959644179)) (node (lf 565315) (lf 112162400288792) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 927853685907243066) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178789) (lf 12818677802) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 131954818023459) (lf 1098969576328478758) (lf 4362346513)) (node (lf 14765629642) (lf 9150395794262824747036) (lf 14765629642) (lf 14765629642)) (node (lf 111830139851395719213236274) (lf 1135043458961997944) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3457359) (lf 1004423676739420234) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1099005867393450088) (lf 1204357)) (node (lf 1368103) (lf 981902377450422358) (lf 9002956955159259398182) (lf 1368103)) (node (lf 7584096273) (lf 963882480913006620) (lf 7584096273) (lf 7584096273)) (node (lf 139104933028083) (lf 1135039061183922288) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885787659) (lf 3506559) (lf 1098953083654275080) (lf 2885787659)) (node (lf 102816619602099) (lf 8855220860888101011472) (lf 120958627840068) (lf 102816619602099)) (node (lf 138003542139083) (lf 1117010363385823272) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 122605478772748) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 112163273539612) (lf 134148204101644) (lf 1220629)) (node (lf 11584834533905444192282) (lf 9298275985030361579536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315726437) (lf 927840485727911988) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 6375899172) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875818004) (lf 112162401181750) (lf 101167015542820) (lf 10478164982626875818004)) (node (lf 12027736550504384708614) (lf 131954818023448) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 1117004870659801152) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 108864470450246) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 828743704423596040) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1117024659922944112) (lf 111063023042602) (lf 1035927981061849222)) (node (lf 14698569875) (lf 1116978477548699676) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 1135024762163822678) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206980094371930116) (lf 864780748316999696) (lf 801722100888010764) (lf 1206980094371930116)) (node (lf 64324987297813) (lf 7084369458605781860368) (lf 1099005864776204392) (lf 64324987297813)) (node (lf 1567305453124927516) (lf 900825490267832366) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224719069) (lf 14965997580) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 105564055535656) (lf 747678909252026388) (lf 1237015)) (node (lf 1581237) (lf 13690535960) (lf 1581237) (lf 1581237)) (node (lf 7449927751) (lf 900822192269770806) (lf 7449927751) (lf 7449927751)) (node (lf 3440907) (lf 1004400584578973734) (lf 3440907) (lf 3440907))) (node (node (lf 778267) (lf 102265520914490) (lf 134152767569956) (lf 778267)) (node (lf 127556839325832) (lf 981902372551442456) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194343) (lf 9150666030031676768320) (lf 16175194343) (lf 16175194343)) (node (lf 3506491) (lf 122609103093828) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 828753600028393480) (lf 4764917767)) (node (lf 90068884532267569981440010) (lf 1116971880478343184) (lf 1098989367538040874) (lf 90068884532267569981440010)) (node (lf 48934106587159) (lf 109964048203816) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621122649) (lf 122608834625599) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13892706443) (lf 107214597963800) (lf 101166210138124) (lf 13892706443)) (node (lf 1499191) (lf 9298023783451228373008) (lf 990902974870650954) (lf 1499191)) (node (lf 1827035) (lf 1116988373153349678) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 122605478952980) (lf 2105583) (lf 2105583))) (node (node (lf 48930482233365) (lf 819750800632234030) (lf 891813891221798932) (lf 48930482233365)) (node (lf 1564855) (lf 819754091852234776) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 8855401025763917086774) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424537) (lf 12348547114) (lf 3424537) (lf 3424537))) (node (node (lf 1826967) (lf 1135012670153392192) (lf 7248478244) (lf 1826967)) (node (lf 120410416439435) (lf 109961632088092) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 117661166731350) (lf 16175194345) (lf 16175194345)) (node (lf 3162439) (lf 1004413780866187334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 7748434226463977652232) (lf 22541666164741)) (node (lf 12953444497) (lf 864770297587630096) (lf 990889780730953778) (lf 12953444497)) (node (lf 66526426882073) (lf 138551887888424) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360888) (lf 1004413776705437704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 131952334995480) (lf 108863999754252) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 8043708236831480463376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 927851486481334324) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 81371108990996) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 112162266964020) (lf 91264028819492) (lf 10537361547)) (node (lf 1630403) (lf 109963645501464) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461640) (lf 981886979791339578) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309861) (lf 105015709941810) (lf 3309861) (lf 3309861))) (node (node (lf 12953329809) (lf 138551887888451) (lf 8117369124431514189862) (lf 12953329809)) (node (lf 5302214671) (lf 9297996768450533867548) (lf 5302214671) (lf 5302214671)) (node (lf 16443662515) (lf 1080977173957705806) (lf 16443662515) (lf 16443662515)) (node (lf 3260753) (lf 122609640079442) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 666607512983797768) (lf 1204359)) (node (lf 56628540153895) (lf 1080981569252753494) (lf 1098969576328855590) (lf 56628540153895)) (node (lf 184725470445584) (lf 1117004868243882012) (lf 184725470445584) (lf 184725470445584)) (node (lf 139104933028069) (lf 981897974907617358) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885902347) (lf 98966985793588) (lf 990866690986934280) (lf 2885902347)) (node (lf 133602810945683) (lf 6862999522521609830416) (lf 909835988728627270) (lf 133602810945683)) (node (lf 138003407790235) (lf 1117012562409111592) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 122606686879756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496389) (lf 89620667432988) (lf 81368424153108) (lf 15944596496389)) (node (lf 12550824091) (lf 864776894657298456) (lf 12550824091) (lf 12550824091)) (node (lf 7852630117) (lf 963869282746941492) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 122609640030244) (lf 3260675) (lf 3260675))) (node (node (lf 10537361557) (lf 981891933365026870) (lf 97862440861732) (lf 10537361557)) (node (lf 127008023060679) (lf 117661435084824) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441600868452) (lf 8855365002464456196160) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326259) (lf 12819300440) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630618117) (lf 3506535) (lf 9002677715489687502856) (lf 4630618117)) (node (lf 57727112241161) (lf 79167521751056) (lf 12348915754) (lf 57727112241161)) (node (lf 14832787605) (lf 95663954444328) (lf 14832787605) (lf 14832787605)) (node (lf 16712130791) (lf 1117012562409160794) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 963859940119330832) (lf 1098959680723648524) (lf 3154255887)) (node (lf 1387172460461588500) (lf 7896026197850478526480) (lf 111056580591684) (lf 1387172460461588500)) (node (lf 14832853149) (lf 109962840506414) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 127558314950668) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838675991) (lf 13691543592) (lf 909808493555695636) (lf 5838675991)) (node (lf 1482909) (lf 131948911853592) (lf 1482909) (lf 1482909)) (node (lf 108203214782563847118569510) (lf 112163609296950) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260685) (lf 91265841004582) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 109964049014848) (lf 127550328700964) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1135024762163740696) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 119860459274330) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 14965997636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 747672312182259720) (lf 10134560903)) (node (lf 61026049777679) (lf 6641530507245635469328) (lf 134148204101674) (lf 61026049777679)) (node (lf 103367511432038939215052822) (lf 981890277923356712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515480) (lf 666607518017028104) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 7600842263877932630150) (lf 13422059544) (lf 91266713174028) (lf 7600842263877932630150)) (node (lf 11437512784544503578646) (lf 981894679593959440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8657838173) (lf 9150404814656219037748) (lf 8657838173) (lf 8657838173)) (node (lf 2056431) (lf 122607895740436) (lf 2056431) (lf 2056431))) (node (node (lf 10330573011789929414664) (lf 109962840268846) (lf 101165002752020) (lf 10330573011789929414664)) (node (lf 175930450911294) (lf 927840484519739416) (lf 175930450911294) (lf 175930450911294)) (node (lf 13282160193960349040680) (lf 918839889582620730) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490077) (lf 6375899178) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 113263121031246) (lf 127550597431332) (lf 1318945)) (node (lf 8043708269824413548682) (lf 85768349745180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986913395) (lf 119860189986906) (lf 7986913395) (lf 7986913395)) (node (lf 3293511) (lf 990900776048754758) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 891813890416492552) (lf 9740061028098481635332)) (node (lf 1974417) (lf 981863889644093456) (lf 8560181060790966075442) (lf 1974417)) (node (lf 1549304248486510616) (lf 13690994728) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153058410180968632) (lf 990866691188293640) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570453523) (lf 138546786885656) (lf 12348915724) (lf 5570453523)) (node (lf 136901614297269) (lf 8855401004873196158992) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 1080973873812209716) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 105014500835364) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 981883680853491747) (lf 990883183660941348) (lf 14698111123)) (node (lf 178125514752004) (lf 112163071459352) (lf 178125514752004) (lf 178125514752004)) (node (lf 1925227) (lf 927851487286640704) (lf 1925227) (lf 1925227)) (node (lf 3375401) (lf 1004411580500721714) (lf 3375401) (lf 3375401))) (node (node (lf 319523) (lf 117661435977814) (lf 101166210383910) (lf 319523)) (node (lf 100949364644899552838074382) (lf 8043645193033766928412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 117661435166806) (lf 16846315699) (lf 16846315699)) (node (lf 3227987) (lf 1099000918718709842) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 74771354189832) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 1098969576329019430) (lf 88859811084653856798556166)) (node (lf 12470512453668972421186) (lf 8855364982673246896156) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114357) (lf 1117005965339394126) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624369291) (lf 117658683621443) (lf 8560280116893024223240) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 7600869285471334072336) (lf 1098987173078532166) (lf 8929061901273753084066)) (node (lf 9224371956933029609626) (lf 1117024657037197352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 12819300364) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836929063844724740) (lf 1116982328255512604) (lf 81371108507668) (lf 10182836929063844724740)) (node (lf 12953542837) (lf 981870486713761816) (lf 12953542837) (lf 12953542837)) (node (lf 7852564517) (lf 8855419039062914973748) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 127558314950692) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 1116999922186387510) (lf 12348588068) (lf 121506840682645)) (node (lf 8486466157489772093634) (lf 136353133035544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 8855401031261475225664) (lf 7584211023) (lf 7584211023)) (node (lf 3359031) (lf 127558315606120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 101164196855816) (lf 10000343173)) (node (lf 1333122667058085896) (lf 864770297587499024) (lf 5906137130) (lf 1333122667058085896)) (node (lf 14765670548) (lf 98962489376808) (lf 14765670548) (lf 14765670548)) (node (lf 16577880247) (lf 1135043453861691488) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 1134996725959720976) (lf 4563697676) (lf 3154239495)) (node (lf 12148170901) (lf 900825488254566416) (lf 134148203937860) (lf 12148170901)) (node (lf 14832738461) (lf 963882482120966190) (lf 14832738461) (lf 14832738461)) (node (lf 1007727) (lf 134148203995148) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 119857706909736) (lf 801722102096216084) (lf 12282159251)) (node (lf 1135012671697354908) (lf 109962840096792) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15638257831) (lf 1135017069474971702) (lf 15638257831) (lf 15638257831)) (node (lf 3490067) (lf 1004418176765280294) (lf 3490067) (lf 3490067))) (node (node (lf 1564833) (lf 927848738507571264) (lf 108857557303332) (lf 1564833)) (node (lf 12175328513094792527882) (lf 1135026961187029016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 138552156946556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 127550328922180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3228021) (lf 909801896485928968) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 7600761199080276983824) (lf 101167015854130) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 1135012667535654952) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 122604673597448) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140957193) (lf 13691805720) (lf 134148203560972) (lf 1140957193)) (node (lf 135802102669491) (lf 1135017066924834832) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 9150422829054728552500) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1004411578487455764) (lf 2023647) (lf 2023647))) (node (node (lf 1946378259) (lf 981880387217866798) (lf 9002902902068126203924) (lf 1946378259)) (node (lf 17248559289) (lf 1080962874132037656) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803303) (lf 981894682412531770) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 122609640030250) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 119860190797914) (lf 101166210170918) (lf 6509830173)) (node (lf 14765629642) (lf 918829991964557340) (lf 14765629642) (lf 14765629642)) (node (lf 7986896947) (lf 136352864600160) (lf 7986896947) (lf 7986896947)) (node (lf 3244363) (lf 1098987168514957382) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900799099506311300) (lf 3416479) (lf 990893082218823688) (lf 900799099506311300)) (node (lf 63225610018867) (lf 1134986279256391696) (lf 9002956961756329164850) (lf 63225610018867)) (node (lf 67626206978131) (lf 981897974504865832) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 105012488142856) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 89620666974236) (lf 127550328700940) (lf 12013707411)) (node (lf 1116998273120780468) (lf 8855419019271705673744) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 963882482523619380) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 14965620772) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 1080962874132160564) (lf 12348375076) (lf 8043618171440365453450)) (node (lf 1630279) (lf 105559559241752) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1080973874617516096) (lf 7315742763) (lf 7315742763)) (node (lf 3522857) (lf 1004423675128807474) (lf 3522857) (lf 3522857))) (node (node (lf 1466531) (lf 13691543648) (lf 101166210711590) (lf 1466531)) (node (lf 1071978770998051014) (lf 112163609083932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867123) (lf 119860458422362) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359063) (lf 14966161496) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p35215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8aa118c1fd04610a760ff829c854307fc150443386e610ca114c1fd04510e961b783a488d31344234446789a2119a232c4d108c90bae1a782ea85df0d3c17742a583fe0a9214fc1ff053d0a8e0ff82a2874f0dbc1d343a386de0e8a1cfc36f073d0e861b783a087b30dc41ec43db86e20f6a230c4d108c1118e26884628943133c250449d899e127224dc4cf0935127e267849ea78f0dbc9f245098a124f1a98ac4d126294d260ff9348a6430d3c990459783fa165aa02c03f278204b29ffc5230c4d4f6e03d8d25130626049ff846d1a3610ac0a3802702f24f6aa01c1552803208c3a7c86f0e9d4ffe98a8d1b08da34929fed2e5045e14fc1d8422d8a9208b23aec75d036d4fee090939906f94fe6077837aa7ef148c2b693f589f2189a3c8c2890f2221dc42d860a8ef321bc3bc4803904e200a3d1c86f0f454bee97d8288a7e7182c1be93f18f96218a9f7c0ed06f54fb63c48776a7d71d1c43153e98a8e14fc33753e780b201941d853e580ca15241d340cd81a2033401353e389f6006c9b053e1898e1bfc26e53df83ba4f760b1818ea7b703140ea47598f821d629abc1eb26ad4f6629f8570a7af16bc2d6850aa7ab208c436c86f10d94f4e29f856ca7a301649e7c03f00f94f3636686d50d6d0dee1b3803b023e4e641bd53cb86e6110a9e4cb9100e22b729abc4c70dfe13749ab835aa78f13ec00d822ea78b15fc04784eb049620cc3c3c7b30f0d4f0e009801b00f94f0600b807ca77f016411753bd8a8e150c374428983f60a229a6c70326991cae40e872aa77707f429f822aa77302dc12f53b78dda181435253b5a74a4eb29d9c5130ab14ec60fc808f048d4ebe2dd85b70a1511de2258476a75b07e4047824ca75711bc2368ddea753144c1bd53a78afe07e4047938f049a4e9697a8730a7471b543658674a743380470784a51c0d4e7e37786a4a5e30dac2c192f127390de601b8378a73b07e404c824ca65314642bf836703f2023c01b93288f9720743e54747903a1d1a9cdc5d10b9e1ba29ccc7cd0e931ecc3a4539789ee13e434b539589de13c434b52e58a924b929c9c6db0dae1b5411382f30396099a1acc6f306b14e461b383798a320de29c7c08f26694e3628d857f03f2023c996824b25ea1d9a9c5c5db01da047c1449389a6fa1d029c3c6870e021ba29c2c36f09a613441d353838cc619ac374538182a2047a9bfc09904954df643b8790a6f7032c0735379a3ee08cc8cf5377a6ee147c28d92c6a6ef46e428b91baa6eb042c21942d7868e0b5a9b9c03106f201cc9b8c70f0f894b561a192d4a6df00c41bc536d86de017c06a83a6845b07f4032826304594dae207840915c14d561a186fb26aa4d649b4c7b50f1322243c441bf837e0744073536790421d5643f8754a6cb11c498146878d121a1c28553638b0a16fa9b0c1fd04594b960fe92e4a6bf161c1ec83d5003e1a34285535d8a4619a42b6535b82ca121a9acc5a10422097a201c4d301aa100a9abc7bd104b209c4125355868e4b529a9c3470422168412f81b105b14d46342816b06254d3e1a68693269b16b4374534b899e0d3434a86e8a69317e408582a0a68f0ab40768120a68b145410553438a6a01441c7534184664cfe104932380ea1c9e3b4870f90f21c9a33bc70f254a148c953928d264643ca339c6770d9a19ca99ec71d0ed54cee3ff88890e954ce611c8208a66f1a842ca533580564cce06f80a8908b1f1c2e487158e2a21142c853318f9e1f0a1bac36706e94cbe275884110ee20aa103c1f5040d4cb60fa803504194cae2be859086fb0d9c1be53258afe164298fc3790b2a1e063e3871d90ce2112387c71d234e4a3401e836703ea4a9c28684f509da082411a823923f641f402c822d246609442bf837b0f861c3c8798781011e092a98ed31d0f011c763b7871d0f96469c946803d263d1c6638c88610c194c8e8d38035255207d428684f509e20d9c292932526464c5c106925f22a60a9c07f82a3061248cc047857f265309343c0870f264f1f0c1be532586ce14343b7871d0f960df2991c1fb0a1a148c8d392a905560832990c645028e0bba98fc3670a1a0df23edc7db263b21dc3e1531b8a3a00ec1be531981de048298bc51f055e083298ac645028e1192989c1df036e13743ad8889103d1d164278744a62306dc406887f0eb94c3e054930d881a1642985c7db10ee1cc2984c65f0cca1ba2983c1370c56056432d93058ea2209c4395303868e04d431682d90cb61e7c444886a810f1a2c24e4085810e002c04245978a7e0b84030822e8b27165c2708592a60303ec09652ff8afa165297ec4e30aad03ee07e80fb03a94bee3c8887710b5100e2de8402a5bf07fc16192dea5f3134c20147d7903a1f5a97bc8770fb51f3e38787cea5eb21dc3c047dd8fa21f72979c35d060d1fe638c87f8907714ac1c647118e2220ea3c9c7190f251f4638887d0a5e30efc3f18784a5df1f6c43b88408fc71c743f152eda22e0b148cf477390ee1dca975c60908ea196a974c141028a009a973c143027e009a972c065045d4b8e26783c308054b863d4888910f50d6e1a1835aa5bf03fc2f782a0a5bb2e7c704846d1bf54b6e16d8300841307d410452d99b72103c568437786ce0dda96bd2d725b200ac01790a8a5b34b5c8148035202d4b5e01680330072406296ac1eb06b1) (ReplayFast.packedGroup 6 0xd6c0c8944d8eae1ef2a25d42306f95126099813105121c5e3c98716a88f05b40b78026a88b07541728266a8871654a20c73b109550fe31e86e88be717cc374543d8b520972a1dc55928731c443b4543782c60642a1ac6dd04cd18ce0b18681062913ae31984eaa8671bcca18c35b0d4e50be41a87b6a85b200422b542b8e761d7aa14c17313055006a008158a84f049c0d254238ee21f32a07c35b27fa0562696d2e705e1349634a84a082bf057c0c74d21884e1282689c631027a115a683c68102c60d1425586f103be131c40f88210f521d5441a83150626063c0c886a70d4a2244047857f0bb603b42c8884125ea4df43b0824b051218bc2d3882a99d71d543ae4c438eb222120d8cc430361337e30a86b68363341c0d88be789460fa2554c4bf087906c6a118ceb1a4a06c4554840b1a26341c0f5940f0f7a1ecc5f38d2d0652337c34084bf07ca0edc1e18d21263f05ac24341b184ee06c25f3cd25284633ac0f58d2d03622f9c255940f0f7a1ecc13b8aa90816341c68983e3076e0f0c98f8d20a84b01649b0542384ea06c2a10c5b30ba5507e29f9360a83304dc0ac4d2982e6127a68dc549074933e60e280e699af05942548ca78cfe121a0d8c1b11887341c5b0c4bd07d1260e1e1849e9303146c9f2933d0b2906c66838d1b1a4a50646758d291a5a1bbc0f5835b0f6e20d43da87890f721de43a787bf0686310c1838cf9081e2aa42048d1303da4dec5b0807b00ce032c26386ef065209ac66f8ca70d02168436486291302097c11f81b10b92056426a86a69303260c4c0820f0422335c17881c325ce50761e380a0a8330ccc68d54178786100a68dcd1b19f14f6e1e1817d0d2a127a68dcbe7188634a4a0c8ceb067e505ca0a87bd104a1ee43bc8d2d1a4a12ac20493e11a26032c9ed81bb16c211b468d941b8722101436e8466a7b7134c1a6937b00ce01e41358b61194e11b468d93db0722335c1d582110a9608faa0cc273282f2aa42078d24a82b0774a09c6fd06b5504639e87bca81f1bfc1ad540d876e0f9aa05c68b093d215e3df8856a8131c343e153fd8ea21ef29e2c27301094ee62d4825ea75314fc9df538b8ff21f229c0c67f09094dfe41a8820a6e71f2c3ad536f9056207a9afc05500ae07529adc71b0eb54d360db882ea68f16c420253458a3a4fca9a0c4a3088d4cde2d885d2a64f0e44233531f8cfe213a98bc1470c8a4c5421482f302160a8a989c6f1260f12ac26e52f1821617e415148918d4a145c353488f8a3a4c9a446c1f92789222e263931291130d9c98f488783fa4ff243fc1fb271521f61b3937290f300bc9a0487788de4c1a437c02d270121a628b933690cf00c49d446898d124d32430c09925e121661a493b886b30d0c1ac485586ce4dba429c58326fd213e264935a90770da441d484d80724c5a413c1f5268920761b8935e902700ec9a3420583ea081212ec34904b909260fc8248849b07e4126424f83f2093a125c1f904950e261b48388871f0da41c742d9868e0b62110c1f70441087e0fb821e844707dc111425f8692097a12cc34904b10efe1b583be85ab0d1c16a42d3868e0b4a188c3450621096e1a4825a841707d4105424783f2091a106c1f504190a360fd828c851707ec145435786860d5a1aac34306a91f0601d837688470db4211438b86d20e2a1c6c3690719107e1b6841e88430db421044838992120a243c4c9090d120626484808e5f1f0439747bf8f821efa3d8c7c10f611e9e3e087a68f1f1f043c7477f8f821dfa0dbc827036d03e641380f88eaf209c3ab47e9904e1fa23d9c82710251cf6413873c8ea3209c3a840098f6600223b8c7b30ee11cee3d9873a8e5b1ecc39647978f661e5a38dc81d0e35206e40e881a9013207440447f1903a1fc239cc81d0e711fee40e87fa8e3f215438f483790aa214a3f3c8550fcd1e3642a878c8ef721543bd453790de14da3cec86f0f3920064378800906b21fc43e480d90fe20323d5c87f0f551e6e43f879a90572224415472191121c82405c88910151ffe44487fe8f5322243d4479f91121e7a319c84f0c6520ce42788609033213c40c4807909e201a40bc867102d1fb643387ec8fbf219c3ef473590ce1cd22d5c8790b55201643c88048fd721e43f5476190ee1d82386c8770e191fd643b87f48d932244364483191161b22417c88f0d9120b644686c89057221c364463390d218ca2f3c8590bcd16ae42685aa8a6f20d429b4765906e14da275c82f09d51d8e41684ea8ec320ac275475f906613aa3adc83109d506de3b181b68e7f1d840db472f8eca06da391c75f036d1c863ad81b681f31cfc07c409b8e5e026a029c72100a51c7e391805280131c7c004471b8e36002238bc71700111c4e38980088e1b1c34004430f868a0c3a189c34506250c561a28314890b1324242445589961152229c4cb08a5115e265845687ef13341fb43c186d60f021dec36b077910961b6842489bb131c26e53e183d64f82043c4cf010d4efe0fe93bea80f1bfc96a539d8b064e729bac5f926e94c6e1b3931aa7cb146c9965351868a4d429a1c3692685099e1a88266880f134c2034499899e12621eec37107b90f5e1b883d687ab0dc41ea440189a610021ffc4d307fd1016269840485db0d3c17642f1869e0bc2179c34f05e50c761a6831c845f07f4117422b83fa)) (q (ReplayFast.packedGroup 6 0x1642ac6c0910afa0efaaa7c52b2a9d54e621295391075562e16d822ea95714b4a55558985b60a82ac3c749023d532e32294caa8970e7c1d3805b07693aae01a802f203d1d6e74d875b08723aaa3adc521007a512c3ad4e99a7160df23adce9f1d721794290803d06ce3bdc0fb8e9906fa1f1c3e5871d0afe1644104875b0b8208d4293935d1d6956162909583807a0832745ce911d46025474d8e8b055254baac0c2892aff4df43b3544f83ba513aabec0f70bca1092abdc15100ed55e63df8874908f20cc42355778df2195c43a95758f7e0d6aab9c6f906b5012e0fb809300960022a91c70d0e815476a9188490b290256748827b012a148428f951d1f920af47c455238f964c6aa7cc4f909e215c2721c37d0f0216423a3c37d2716108a04acea32ae253e404a4341808e555204ace8b1dee00f4a9181f71c863aac74f83411d7a0abc04a884c86830d341a785ef057a0a7a04ac5d901de0db477b81f706821d9c3b7876d0fea1d1c4198423084a4c6408f860b0c1a11bc31581370cfe12a40b281d90dda196c43b8873008e1ecc0db870d012a121aab8c34d069e0afca4a556f84ee15baa7ccea3007a3bdc11a94f8aac31c74ab048698afe21a2ab6c47d078155ae0c4951aaad314ac024855700ea10341c64207840e4cf699e8590aa9f0124aa755678e3a3cc2ab0c3c1015a12a497f4f31a5fe15f479854ff86a20d2c13c54bb87da0efa77bcef729fe52ecab055658e724cd2ab1c52b0aad1f763ee83beaac31b943698351069606fc2e98278aabf1e1439c951aaabb0d441a581bf04f1556e1548f6eaab303bc08f5557811e3d52aaac03106fa4dc403a5553a63a0df2aa8d2f504993ef67de85150a263c327decfbd0a423c72aa7c3ed071955369828154aa97012403b5549807a512c1055545aa8a0822118c29f053a13e400b8230aa3b0d341a78fc92a3a3dcaaa3c08f015134c63e787c306f909fe1a6834f050609fc698554580621dbc3e59390aa8750e42ab4109aa7e37dc0848b96a97752ec77b5541854e0bf2a9fc44925ba11ac2378b9aa7d703b4156953527d621baa9ec4711c5154ee07785d9084554d628882ad2a6954e63fc87d4a8771454a1d8826960f11b471b4af588de11c457a4af995f2293c2368b06aa6f133406181b6aa6b176ca9255338e361dbaa5dc34f06a24eea79ac56b0cd93cc604894bb01593bde77b8f31054e3cd4a97c5212a5d4c3e3b3876f0ed64bdc39c871d261e0efaa98c5152a5f00f4a96d44b041954ae06f8074aa53016c1d25527812202b2a92c6510c15548e1a6834f2a43042c2fc82a4aa3f545c054478f8f1e1b22a8ec5ef053d546e04780acaa3315fc9d655178e6a1daaa8ac6490601544e2958049071d544601e94daaa1f14f41d2550d8bca03dc211550b96ba2d6c2528b62aa13176c30555078a3e176ca82c60b10ca1dc41065503869e0d2c17e4f31869e0d2c79855018c320cfa798c2fd1e6153fe1a7835129fb0164114445588de11526e3c3450d0220aa569cdc715a637142068ad895a7103c2048ad29b8f2b6c6e3840b1bb953ee01e94f986ea508ea1182088be717dc2f954f78c5a09f416a54f58d021a9aa79c1c30941027604e83e2a9e301dc393820aa9df011c018807729db4dc41bb54eb82fa1a5424e54e98e021864338537f8de24dfaa73c0c5018e009aa08d41106b553960b186810625538e32182f2a9c318c409e82d8a9bf12ac0c84455826e18ac22a54dd8f461eb2a6dc52106f951de0b19476a9b312947015477a8ee18caa6bc47108da38caa6ac4091811534e238846b08c22e22a68c1350c5a0b62a67cb8d299b4eac6e754cb828e11a2593c4a5164d53260f281589ba72e446e9847117112e46235846d1721531e3158656821311c496e4105821204140ea54c5885e130aa61c46b163953062138460a97f2e842558b1aa97b04d409b8d429ae31a0433f8d70a97712a41e054b983c60d62a29c0d30b62514aa16c4bf07d1386e33f86ff02d6121c40a87bf25a92c0670d840b1601509e25f942702da009a711c13d0c6250b43dc4af195e238ec585840b1c452bc6578840f081a387a578cb0708122bc2a5bc5bd01aa1012a0ec0cf2839521e09e94869bbf103c6ef54b5862a52ce3d587b6a9634da412e531f8d0a4c7aa57caeb1c12103c7065477a8ee06422bac4bd28b115ce2b984ed0ae952b62138464a957011c11054a98356054aa53c11903b2063aa52c67f0d4d528e3d5874ca94351dc0c7549f827e0baaa4ec20f04f60bca0b6c16d02460692a4dc137036d52660d68312a92f09f49a85491827a5242a4ac0ff0539524e0a38466a6ff13749bf86a4a923132c1a2863104fa0b5ca47c7a70d91523621386d50939522e1b98371093552262368e2aa90f18c416b5485802e04b2a40c3c329011c8e3918158a90704f4318934ca9031b2c367947f893e51f60e292f89ae71a0433f8d72a8f7310c0c8547989664f6aa3bc7570f5d1c8e3a78722a8eb33ac0c75473838a127aa38c427262951be01b946d86fa51ae054815f8e761f3208ac11502bd51a638887c4a8cf00fc9af8026a8cb00fca31d35f00f951869bf84dca8bf1d3c3dc835aa8bb043c2fe945b8832110a4c1c68b130551661e183e0a8af1ecc0b2867f036e113c24254558eaa0642a29c395080951461c883aaa89f) (q (ReplayFast.packedGroup 6 0xb2c3fa957d1f024b7c07f8f9f05b639f409640c1895e3f0478f85211d6e00dc06081192a5912be7e08f1f0a423adc01b84af1dd630a47b2837c985302d47e08eb7006e23ec06084cf086a3fcc7fd80ef06fa1f0c3fa842108da30a425f8dfe9ecb12bc8028eeb0f9a1ceca3a8f64895f02d47e08eb7006e23ec060843908763fcc8028ffb06ee1f0c3e687c90fea1cec40c80ad095e001c2368420816b3f0475b803711f603041bb87cd0ee2542c802843b1dd602d408c95851e3d02d67e08eb7006e02d41bb87cd0e76549a05acfc11d6e00dc47d8f65011e02d47f98439086a3bac802818906ee394e3e6873b015902d675b8f65011e07e47e0803706ce23ec0608e53098a542c802843b1dd63fec0a7814b01de402c9c887c30f9a1c3439d808f006e4ca405680a902d61a1442780b52621542e75b8f65011e3f0401b83770f9a1cec80585190afe02b42548888a8eb3adc7e080372ad54f56a8d815f272120b6436882ca01f13446e784091ba10e36028853507193d162f284229cfb3d1401f95b91cf9308e2388e1491f723ec7e047df8e261f7cac648fb91f600dc75b48fb984610641fa88fa960f079437b84dd27aa196a47dd00f0a3a0df43e687710182134447d8b071ff611bc238950b1a2d2c1e47d8c23083210f48078605018213447fd846f08e237dc25e8e2e91f73bac8078c230bb22c1c28e837d0f9220cc3e187f506ce030472986d1098a1b7c26986090c1623ec80281a31ff619b4adf80e901fe108c7c0813708da07ec70f8c2f017a07640b29474ab7f3e7c153851d025a00fc78f8e7d05563e04a7d823306060b6c7a24c23960e403c28e837d0f9220cc3e1937d0f9a030472984d1098a133c7f9837326ea3e042ed85e31dd610dc7fd9005184623ec3044c23a00a403c2ed80c10db21b44268846f08e2308c30286b71c5d308e268860d1a2e12a40948c228bc7176c3a4851d06ce0ab440980ed0c1a182c0ec81650bc60a2c14484a9090a04d440788150f461ec439794d1009618ca583c0c10da2134436f84cf1ff619b4a9e8b071c5554f626884cf08de54f2a01c13703ca11b4378940309b956f602d9384ab7308cc78f55878e321f22ac1d5cf08792efe26884cf09a60f5c1ea801d16fb13fc21948f7ab0e1f32440c5ef0545121e2fe83f5821e110a060cffb16fa23dc25f80c1094656e472986d1098a1b7c7e08881201e2efc336851d0cfe3f64ac186f108d62c9447a837502ca077c3e488332b7a182cadf8ff30886113c226810f031e1d4c405872110560fd424355bf89a2133c9ba84371f020ab477555bd89a2133c20d85db1fe64dd47c055839f822204807851d0dbe1b4433680c10d32571c1ba87cd0ee2542e15395831e3d22067e088f70182128cadc84cf0bfa10ec21a8eeb1fe600ec077844d0f821f343e487c70e921cec403871d023e542c5dc84790cfe1bb49db888110da1952a85cfc10076402c75b85191eca15fcaa3840f0b213fa61db83e296fb030434c88f72b72133c261818116fa10ec21a8fc11dd63fcc01d87c101de57027ecc4d31fb1030606086e30da2174c7f48b9b25ab10245ce4fe989a62e52060c8f7097a2f142698bad0dc61b4420485d3179102f605e80c10e193f665d3846b17552efe2678bb92b721b4436f8ffb0cda572a5bec6d10dbe3fec336953e91ef23dcae490052b7a2f1247bd005099e572458f81c1039206948059005099e572458f833316fa1bcc7cf88f7058e542c2fe810f1d6e2efc25292d50f7210e43ce8ff31f820ad4abe8519006e3a625dfc3e917352df62678b7f094a2df247bd005201e23dc47dc6a1201523deae88eeb200a133cae48b1f1d6e574ca85900f030256e42698bbf11ee23ec5d681231e3e0aac01a8f812b9e3fcc20e847d1fd2575415184f909fe0f740448015270a3d947ec951b070656faaead0052b92133c1948b1eaba757447759005099e57240948b1eaba3070480284cf2b922c7c0e4810f0349542e267950aab9f134426795aaab933e7cae486d90da21adc19a95cd8c320c1aae5c46b177953be11994eeab933e7c36c86d1058e1adaae3cbc516ba18145e14b1f963e571c5dc84ab177d571e25384a917895716061943cab8713442678df5094a37f2ae0d3990239201640287c4ab7f1cd438955bd89aa3feaaddc6fd06ad56e626886e30da256e42e98bb2ab7313445d884d308122e8aadbc1eb0dfe19fc2528359285f50bc35254cd8c92134423894cc907b20f43e58374ab6b0eac04155b3820210caad8c2db05f956be2378d16ab5b3ab474e95ab86e64dd2ad4c273060d3aa675493c71d2d55b602d83a0a8631bcc33f94309c87146472154d5855a4d422f1c5e30d020a2a68dc0651a352c9ea6a8c00963f2c7c5938b20a7131c1433a4cf981da176c156811f27120a2a57ad4690aad06e60dc8cf8870f2bd457c421f80a2087a10dc53f2b1504ee048956c80a71d8404781f925ea4eb4125836d0fea1c342128423027602fc10d838726a21eac02955a78f560c4a816d02d05560ab4814502da05a0abc81e55a586125462ad1c5e10bca0c4a987c0910afa4c3aad0c53d07451d163a28736ab3f1b5c24c47958ff61e52acec7050cda566e36e85d2ab334cbcac755978ca21552a1cd4390411565604880a8ab270db407a808d0e1956462be958f8b92) (ReplayFast.packedGroup 6 0x1b442e94fe79eee4f1c7974fe389a2134c79f93c71fa53f6626884d31cda4f1c7304fcf89a2134c7c893c71e653aa626884d31d513f0611a82391cc13bae26884d31dd53ebe02394f09f3f13447cdcf9b2b5e2d727cdc46b08e22d62747c0c11d1d3e4e28a803d08353e063e183749ed31f3c9a14e83a8be0552422c8451861030674180c1016a3bfc2bf850f1e2200dc20d4f3da8d24eca78ac6a10c113bc609d93b29dd34dcc1bc4ecf86ce21a43c083789d07030479343d78bb2182a060c0b501820f5c77880351d9e3a0c77482391eca1dbc395952a9d9f145401a8f1504121dbc3e58ece9e2b00d428a82351e8e4f4406c95470e761f34767c37d1f8d38e606c954690f3007409647e1808e21e21ebc3d7018215fc0478035016a145437186d12b1e174c420884925ea1ce4125954704a203643f08278977f1f3439d954687af03042bf8035016a14541eb951b0e76212cac743d7818202d41eb857f011e00d405a85150dc61b4426785d30b92563c420884925ea1ce4125954704a2036413c833506ba3e6c79e88459c72129c71e43d78afe00d428a81f5086e10ec1eb841b908a0df21ebcfb51f9a209c1b685d92b3103060608ecf016a14540fa84cf09a63c545df83d707aa3d7c00a857709ee4e147ad852b06da3da405a86e30da2134426785d30b9256646fc841b1c013c5678a83e89e7b133c25484ab1c693c5621d8f811ea530a6aa182088a9f03fc096454d87da0e3209dd46906f90306060813b086e02d47c98f9f1e2a1b7c368866d185215f479e80b50a1e10dc0fa854d06d61d9c3b787cb06fa3ed47e688270bb21d822a6c0b51852143c79e8209046a07d42be836b0dc61b442e98faf07c63f042ec8fcf0a9e15347064fcf8a1e56627e0c4371f023e527d7c50f1d6e56441f6884125ee56327cfc0c1087604ea7c9c43b1f263e0636886df058a0d7433683069ef3510499a4f3d806a00dc7884c29985200dc7e34c29816a30a47418f3d0f9a1dc47938f658a2a4ce2614cc291fd53cf67b280b4985300fc79e80b50da2134436f8f79002e04b421d84bf202a19b46148ffe9ef302d401f809100fa0364054873b0f9a3d967e38f5d8a260df279ec09106d610dc7fa80b5054e3e8c15d8f271f0607d401a88fb01ee1d9c3b7870d0e72010c7748e83007e01f406c80a89dd313442698049008e3ba278ac4d109a63c447968f171e2a3bfc1b38513006e17641be81f90b061f0c3b08eeb8a5a14ac770cef9278e3c4a73ec15f06f930a632892dc82773b7405a8ee1006e144c1be813b0d323bc43e3871d0a264bfa09dcee102763bc40608ee1016a00dc289837d0f864bdc04883bf0f9a1cec37186d1099e174c1f185c9098630a4703413b8afa3bc2060c0c10276111a70acc17094e3822614c1810816029a413c4d109a614b429584af9e724f1c7d5413b895e030405a86d10dbe19b409d8faf1f9a3edc3288c291e7238544138fb69c2b14b40fb86510a220dac23e8fb51cfa38542ea87630e22156411a8f1098533f347db86510a220dac26884cf09a64f1c7d5852b104e11f47da837326ea39f47ba8e150baa07ec3b0885b0c160aac788482789a2133c7158e3708da2ef209dc0c1095e02d4289803706fa1f0c3e687cf0ee204ec6148651104e3baa78fc04701be5552413cf19046a209c15595831ef93bae05a84d109a63d049e383ab07723d047f28f312a9e39d2614ceeb18510ee626884d31e824f1c7ea413b816a04ec296852b1d6d04ee05a9003006e144c1be87c325ee3fb409d87cd0e5a1f3c1b384d1099e30a421e8e7d09f23c7c1b9937506fe3e1c0fd876107723d2479683ab299a3cc474482392a953cc601f805901050ee62679343071a11ac23783b917713c7e26884d328963f82775c51309ca14b42958eb7006e1344269837d0f9220cc30486a11dd33d1c9e38fdc9d6f13442698f49278e3f82614c0370a260d9c26884cf18523fb41be87c325ee04ec21e837326ea3e1c0fd87610afa405270ac4d109a60ee470f8e1508da3f6273ec4d1099e56ca09dc4d1099e13a42ea813b2b663fda614c0370a260df43e48833185210f2737c0ff054530a628984d1099e0dcc9ba810108661754304860b0d423c9c1558f82895f030405a84d1099e402428884af1f7630a47f8837326ea3dfc7fc85db0ca24fcc1558f1a9853030420c843c895f00dc7dd40c181823ba477084af1de123ee28a932c8fc30d7476b44af812202d4287857d1dba00dc1be87c30f9a1f1c97b873b2ac1030605a81d3039210e405088fb018215fc25782c306124eb499487851f6a3ebc7dd87e3027512be2bf850f011e07e421c84af0fc23f8c7d78f790bca00dc1be87c30f9a1fd461447e19cde3ed423e813b0fc21fe4abe8f749cdf00dc1be87c30f9a1f1c97b873b2acd12be2578fba985310e47f1836d1fca134426980f72afa108c004844b00863f3c9c2836f278e13f479e80471cde00fc01383e1024654fc26a8619182612a470542c38bde03fc16182a291f73d647ae8f630a2600dc1be87c30f9a1f1c97b873b0e3a3cc47b444af9fce0d9c1bc87c325ee15f4ac687c70e3a1f3439d80370a1e4c34aca40c187ce13442678feb200e3ffc7fa847d1bea37fc2368b98816b02d47e08eb7006e23ec78f8521095e06040608eeb08723fcc1be94fb0f86)))) (q (q (ReplayFast.packedGroup 6 0x201c1dc837f09ce114423b85550b923fd2228d5cf0dbe3d12027c3b906fe152c7a383ab11ae09bc289803b06fa1f2440387cd0e921f0c341837b08a21a0c1dc81f50552013a341c0e91ca239e2027ce490fea1f3c1b484e709a21314267811d1dc23dec225847707120e3c23a8dcd0846193405e804f0d063fca770c4351efe062474e445187720dfc2a58f470756235c2ee845100b209bc289803b06fa1f143f587c9100e1f0c3fa8f0301da3b8421a8e511e36003c26a808108f231a406c8553082d3d1e46b826f0a263d1c7be80ed06f60aa478c4f4791ae1774228805904de144c01d837d0f864bd426784d32b9e17bc7f78f1901de07d41bd82a71f320b6cac58229054213dc128801d07ba3d844298fe49e8b534c5c64ee185523c5c2258f449cf303bc0768f7a9ca313442678b918bda10ca46bc5dd08a20ee41bf84d1099e152c46b85ed0866003c02c95b491af09bc289803b06fa1f1438888d71722139c2aa864913b23e625c8c8d70b923ffa46bc3b906fe152c46b8b9108da112c7f883ab1fba36e425f8c06972309bc1dc837f09a2152c5c883ab1b9d2e46289803b06fa1f1438887c30f9e139c1c484710812155246bc10f094610fa228c26f0772144c01d837d0f9a1dc43a4810f06fe152c1d8845111ae128c21f84d1099e0dcc9ba8b911cea3df478c82a920152e4626785ed09a210cc074837326ea05447338e631cbe0aa40908fdd058e33c246bc45111ae10d47fc81511cf1235e22883b906fe152c1d8826f0a2600ec1be87c50e221f3439687c30f9e13445c881511ce6112c46b8dce97231f3c01d8513077239d4ab482391e31235e1bf84e70dbe534c236855508120e22228c3b906fe152c1d8826f0a2600ec1be87cd0e5a1d243e185dd0da2134436f84cf09a62e245c58b87171a235c1c18ee11e8e114407480ef01da3fbc7bd8b910bde19d430f958888a30e0c1b4811d017a1c340ef8165077611447a18e7488a31314228844b1ca24c442414f47971a134c5c3803b06fa1f3439684351cf23d0e20580729dc3043c26884cf0946129c21f811d0bda03a4219426f87720dfc26884cf0a963edc770826f1cd60ec40a88b8917162e342258b911f6a186421a8b93094a3eea137c4d1099e09bc7da85ed0866003c2ee805907720dfc2a595b484df3b847db83b906fe13442a5844b1e2209bc7c682c7075633c2770c54b01823a9a74bc5ef0c4d1ffe3ff886a93b30b1c97945dd9e823ce42a585dd01823a5a2eecf5b0a263d1c1dc8e4706d2139c26884c509a60df43e187cd0f921f143e787f50e9220cc40387111eca3d0c7f68ee11e7e112c211842113b237046e7838f0bba1a0c05e804f1fc63fce08e84770ca605940ef81b707e220ba770c4d1099e0dcc9ba84351dc13fb626884cf01de03b479f95ab1e5d3f8e7a383b909ce1344269854b299a15547f18feb9b8210246e74fe38da21b7c22593ab1e7e10d43364f65821e3d1c26881c10392133c2518f651b9a373c25381a518053d967ad83b90a260df43e687491e8e1344267844b1e7e0dcc9ba8f2f01da3d927eec46d2756046430f8cf49ecb128c08781c103923a5c0d28189180e11b408e4f5b807a3be27a3c3b906fe3fea770cf2f2a6a3d22754c0ed0bb64beca9a426f8da21b7c2a582a7055e0aa41378f491f4e3e1c16d866d11f70d7417f426f85520a9c79c8f8d1eea0b6c2f782a1001e016416d807d045209bc17e48658fae1dba1dcc3b910c9219e1ae95b090cb13442698ee0877321947ec82390a2a1344267854b07723a3c4338fe306e64dd421c8fe71d6e12bc155954890cf0db425788651fb200bc4338ea90f9912be26884d3095d0ee647d83b89dd700bc7b248fb9f9e21947ec81510472152c1ae88fa9d531dc47b248fb8da2134436f84cf166a2ccc5988b2b08d62ce433685fd0c3256dc59d48659d52219479d8f130a2a01642a580c11fba3d6c047857f2b1e210442592f50ee2092c47d8251055208a47f382db1f9d219626884d3278e3be426984d1278e3ce42a58eeb1d1e144c01d837d0f9a1d244328fed09f613e42678f4726ea10d42198fe71e8603a4154812103123aa27a3c4d309a24f1c2738f390772152c7758e8f0a2600ec1be87c50e221f1c38e87eb0f861fd47f180ef1fd603647a385c92b1e155420b84e908d6108a7f5c4d309a24f1c37181d30a96099c7e7835d1fd609e2775c54b1dd521967f684fb09a2134c2a58eb70a223fcc43293c707723ce432890091dd7043c77550099d6e3fcc26884cf1d1e110c01d937527e60ab47f34ff389a2133c2ec85db1fc64dd47f348658a963bac75b8f13055e14441dc952510ca1dc40fa884d1fe53fb68048fe71fda3f3a804d5bd1e7601640e786df04f64024177822ea01356f479d93bf284a3c4c7f985150552094479d8f5b1d5200e4047820d0ece4bd49be824b09d240227fdc54b07553fce2a58eeb81823aa2273c54b0a4e14b429584e71fb256f479d8eeb1d1e0eac7984fedab7a3fea775c52d0a56139c7ec8fed0a4e3cec77582a91fce3fcc7e744e789ce08e477548278866110a273ceeb005e139c96e8867104d4b7626f94229fcf13442698fe6a01708e41055009859e0b6c7bb80ed0511401601d837d0f864df4076828929a20dea7fdcf3b1fe70164ac54fed904e54c47754feb8dc6) (ReplayFast.packedGroup 6 0x5752b43c02f26460812b42c42b08c9353e315862d1a9d4afe0f581df03ca2c5a936d2bf055649b2b3dd4691ba5533e2a0839e9b4f13b4b3d4bfd97fa129c6d34dd39ba6533ab41c137026a34e232ed6310cb95a065bf81d917f159fe09b9636acdb17bcb364195acb251340ca567d9b1a362c2048d84acf713bc2df5679895237fab3bc6211fb9555628c955483170774b2c944d031559d618e833eace716141ec550baa1629cab38c107062e0a72b37c27d290d59b6b178442acd7051cb1782f2938707fc4e195db13454b8697094f49adf19fc6b74c438cfe12a40b28c429a031294680519989564664a6f566990061ef2aa6c62b026e553432d566780ae0522b32c409170d58e625b9638acc712f47ee56618dba051cb3094cb06de4ebc0fe81ff05e559862db85bb0dba0dccb1793af03fa0bcaa25d44b0755597e10894e0acbb1b3c36e8f34acb714e42b7565983ba0d6ab2bc4f909fe16fa621c18f18864edab2ac1632a61594e6e387b4aca30bbc176814326c1593e37881192c9b12ac0aa564b8dae1b7414d9647ac8e0bca214c42908c9587e376961eac93070c043561f83be587ab23c1c3063959161c88460abd307f40ff82ec82ab076426e882310421d3c3aa95e902a9587e25586052c3e1372b21cdc70d0221ec35256418a7215b2a50d4e502c65282b1fc3912c413f962dc8fe4ac7b17f4221563b8f721e7415a5639885a4efab1bc1e302323a0ab1ac42d093158ce2328461028a0e8ab18c37306de1182b17c1ff06e617e4285562da62a0bf2b15c2ad232d58a603182f2ac4f1a140b58484ac4b146c10446b98bf2110a32ed2e908cd196632e86b90cb1588e251843cac4310a4230561f9046208443688350cae1af49db561d8942070c234561ba6765322b0cc67f02ca1a94621818eac2f04dca07561580ce584e1bf83aea8c35184a7a561183b221da65eccc3081632f2af0c14705e54d9e36786dd0cd946669b384dca28f451caf0919923b1583e2368c8e854b0a941665199855a0abc8cc548f868e18c4a4794e0ab97572c6ee560d89564d5ab05c13527e5115e3158456abc3451c88e52dda5ba5782afad5f50e9558263d182d8ac0f03ec0a45605872216fab01c6f3281d58063128524abff078c08c945f02ad57f608381d4abf703bc21155f9807a00d488055f7828e0bc2873c2ab21cd087e29a821eabeb1e7c16c55f3a24a0aac89855f1820e5742af7c80d0f6d545e01a95172a8d57b601a80ab2a2f545c10454a582ca51eca5255eb8232054a816d02d206e0aa483941938326069c0ca415b807208220abc15b0352055aaf4c1ab031d43a615590e8a6730abca974e3babb201942de93389c6338ec5e3846d1c6134466888aa70816348aaf3c6f9281d29d653d8a7514f3102453c55e580c208baa07c1e3281d578e1569112abc3471488c82ad2325577e97882f2987730ec5968119179d5776076935aabb705f418e55d980ca4d82aebcd97081636a2aeac1e32ba70d6cabc865aaba30c5c15155cb88e2378aae4c4b3084e10f2ae3c43508c1570637686050cad56fe0068015010556e63168135269956ce02c805705e51f5e156916a8eeb1dd43eb9342ab5f11bca0c55a1a9e24e94aa3559982aa06ac0c5559181fe0a82ac7c105086502be316865a815702bc00080aaab170ea402d95a0a6e34dc442a5583905a196a428c86d10a1548ea918120aad7176c076828aaad32bd41be556781da39e2447c367111d3bc62898ef0840f146c10348898a32222297fc1e725fd1d6e04a875a9e2b145c78a55618a265522a6fc1df29bd21fe156887eaa9f14641ba41c7820e071a7f8c1df1fe13d1e2538f46a0171454805554b806a0822754c2ad1d5154de01b837caa630d24a9b552d83c20d529acc34926b14d9637b9364a95708dca554eab807a3aaaa14c1dd06b1260e25c8982897712eca14437986ce0de2429c1f910a521360fa884caa5705c418e55258a262152a85cc71081631daa78c08f29a715fc12554cd8a3a0df2a49c48907b551d61e380cf080151a63229492a84714e429d86e8a7a312dc9e853f38c5a0b5a9e8c427277f05cc24e53ad80c60e829c2c1c3037606929bac58507b94ce62a083a2a65b017c0ea5311881e36ea986c0c30b520fda97fc35526d2216297dc1ed018e075296ed2dd05560aa48af52dda2820abc93c5147a5ba4a141579146a5bb0aac1549164a0134ad415592689ff73bdc11a8f9c8eb71d6c75141c78392071c7fcc5f305453fce0f181549fe3129c26e48e591c623942854fef83ba079c0f18a349dc31924a9f8df708e22e5a3fbc46b1dc112c625888170fed28a650c846d14513fb613e82b49fcb16d42854fe38dae4be27eec6cf0dae1ada7bfc7010cd93d960f6937a984b187c3394c1b983610246124f4782ca3d1a7adc1df031d3d1e0ef81909e8b0774a1b4ee18dee531a73cc5db0511394615782ad1e05235e26884cf094e37d2228c4d1181d09be2528ba0809f152c02780c11d5e11442a5804f1d1e10e4060826f0a260ee474e8ead1d2a179407b844b0e8f00f43a345dd88965432228c3b906fe152c0278e8f0872177496f82db1ff63e6437186d10a96174c2688f951f46112c2e48dd0809f09bc1dc837f0a96235c7a383ab08a2013a341c2bd05411146ae7851300760df43e287110f92)) (q (ReplayFast.packedGroup 6 0xd0204bd2f5012e09340b3870c8513179414443c18afa0f02bc8c7711dd55e3e207840d1a1d36ce5688db9081636cabc6c34f0c761ba2bc5c1e100e221dabc3c0652f1544fe2b2855f0a154396bc382af055644fa862d0c505564392bc5c54907455e263208466af0f445c1569190aa0b147ca825785979e01c458c45f18bea17c437457838a7e08babc0cb8515a201c46304417882e5dfe3f687c6aefb17ac2f486e8aef715ac2e953b98246049c0664f9981864ee27cbcf991f2e0752bb5c5a92a73084442c45c78dfe07ac1ad87b910da18ac32d81372ed618ac37f81eb098e0d0c20485c726ae0d6c3dc87b50e9e20044158ff308ae11542f0847f01de0124a9c46378c6e18d428557798c5611bc32d57778c7219b2bbac6392ee70e44993977183961012bb7c56b27114c2eaca930b2b195db6038976ba9924ff69fe940688af04dc2378456aed34ff4a0957678ac615a434357658e021adabb1c391296d5d8685482ad2175578eaf1917caebf007c1ed575da4be4aa415591a6aeb718e423357598a8a1ba2a1ac1fd04cd2e46a1a82f28743111c5c8843e80bf017c1d0575783ce0d6a3c7c4cd069216a43c7825ead73079cb5c5755874a017c97c575380b60202ad3c6f3285e52e20d4c58707a9069e0d481a72b4d5af63dc87b50f461ea4b5e82d6aea31b2c36a8670ad4f5a9c99055df828e51a498a95d92bbd5d3e30c8f7eae9b15942af8686809f013c05a55338a7a0ea42b7420583ea08cc023953304095d0e1b79742ae971bec3788db0ae9300b41be570d8a425c32b4ec6f72d395aae0f096aa885318f421456218c7a5882ba3c0312999402e017900aac731a34b1c55f78c8a57daaecc5492bb1515e2649456a88b0d44a225449826a512271dc5431c755d166ee8dd9094e3022ba1c5410a155cf6b9e8e0cae831bdc26e573f8f020dd25dfcbbf06f95cf670384711739385670a8e02ae77003c00b808294535ce451488f2ae735ce4475846f14255ce6238846b11c95cde11f97358ef21ee2b35d66b26295cce008801901055cc620489e89917326c645846f16695cbe29c85beae5b0e44a34572b88de387ab94c1592e4f4ff41aa572580b25c22b91c1c30939584604f849502fd3da67b487c2aa931484aa452198aa65842111c0510445474e90d8c78a0ab41548e9823904664862b90c54304555b662368d9eac1f2ddc2368d869a9b04d409b8d4c96735b646d54b31ac1e2ce42358b30ac1f11c4b07571f82560102b8ad1ad210608cc8ff5099a132414c11a9042adab4e3483053a5a136485411991cea43731dc2048c70a1474e3c9d294f0a0af415c90d91d70466428a82bd6d5209208d482b56d584725c52b32d665171d427eb6a8dbaa0ab41548228235213d4356863823321a94d6e1199200a04701449ad501ba03608d4811571da18e08dc85c51d3a3a608dc8bb571b98e611b4597571991de285c2368a24ae2f231449e846d12815c568bc823723ad5c4e4198782a5a714549695711ae1e40fcb82d70521015c3e8fe916d046e46aa8fec239046647f2b86c5190a26475ab85c5150a36148496157098a864d82b83c54304c64d82b82c235209d5c0e296943b846a50eab80c03126895bfeab391e6841708cc10550658bb61832826d065046a4132b7ec5d90c194c8e1199322adf7154cb5c56f9a0fa469c11991faadef31b4634846b18c95bd618282b92bc15b3e6358c63081231a26ded6cf1b795bce6368c6908e22cb28f2d1e5046e08e48b451e5a31208cc8f256f18b924622105c04704155bbe287851925754c8e023851b041700bc991820aaddb0fe49b156eb80764d12b74c03920615b9e2bf808f288602a2b65c51926ed4afeb6592beadcb14e49b1568182c6513a95fd2bf2d015ae637c96b906b55b8e31595d2adc3301c7a28d60adbf07ac0f188eaadbb05942538f5a9aef35f46bb8d7e93af0fb44eb56db8a2a545ab6ccd9d08de2dfab6bc52129f55b562048db29aef10246bb485190a21732b69c3c30801215e37e85cd10ae504ab68c1bb0396039ab67c47117095b361b783acad974afc0f181dd16415b260858442ad8f19fc0b284a909095b160f181dd16495b0ea5684c2ad2305dcb485689ad123832b02c5412c095b0625e8d8aab4f569c9f947b1868a18b413e86c90f4e1ec4b5fd3f32d7b06ac18956bb896a1adab5cd5790cb15adeabc95c0ad6b0a6c19f56b3a5e2532ab58c05104414c1e3768471260d5abe238964eab4f569c3d052e1a5c218cab56c749107d5a7637c969c832b04640ca56ab83c6076452c4bf7894a2fda152c32705495aa62078d8cab33076408c9598ad4f4bc498a56a588d6291a55bc62b156d209e2598826ac7f1b74b1f8fe4999b11b46664ccb88e211bc6654101820210f2b51d2f1058610fab50c57f11115a7e14985fa99bf1b5c3678cdeac3b1b5c36e961cad3b1bb46d65625806a5892b32d6651719574637286e30dba0bcc0ea969d2ba151862559460a94704d413e94a329c95a7637286e3020657f2a51d4a302a55a6e4409699a5e2110ab4bc0bf0e195a562538d889c6304d41694e2d9c6238b4b4a8bc09c5b11c42378e2cad2b11ac5d956938a820e9ab48c42f09415a3e88f82ad23355a362f782a0ad17032c200514985564522b44c4091be1574e37c95d2a67f00bc99f55d58df2) (q (ReplayFast.packedGroup 6 0x206a234c6c507fa132426386c108d228845118fe5080a072c6ff83c51d0d1b0604d84c9098e148c1d58dd688d30ff423444998722375a234c4c9098e0f7c6ff43fd8d8a0ff4213849887fb1b141e186c1038a0ff4a4684688d830f0c36286c10dae39c420246c187861b142638427093a070c3608405072236e2362c77f098e132c2648e2928b21b12771c68d0a160f3424f477f8996131c264877f1c513b6e1c8881a9da355d44424ecd8a7a54a2762c639264d3afe29185d29d7755e432a4e5d8daa116472e446983a2072c26286e908d239c61c88e7088d311a424983fe9d6321049924ea5aefa17b42f481cd08c93a4e36786cd2ee539a627c84fd07363a3229bc10f088d026e7498e690a6e132c263809b1d620e447524eb1813614dc74984c70996206c752c77f0879026e7498e690a6e026c26284cb098e0dcc75283ad084e284c217842d1fca0ffc20283cf092a12240de81d128ce111a752c3731d2639a429b809b0996131c1c8839314261a342168fe50a160f3497c81c50efe127a0bbc177004d3a4e26684c70996384c29b8427087a3a062598dec87a7109cb1094c108c61b5432081c325d2142c1e984a09cd313342638dc50a6e39a42138e809d1b3f941ff8405079a072c743d7890a153a0626584c71b9d39a629b84cb098e39a474083c31bed3a0629b84990996131c734877e9cef070c0e58fe3094139a629b881b1cd21b7436b83f929e61192734ce690a6e072c97c83c31ce3131c6dc4e6990360e6c1b785370136131c23286d50c7a397497c83cd13c2142a72ec1c507f6128240dc46308c2072c36e84048a6f131c2648a21099a385c2658e291446206c04d8e570a6e58fcbb884629caf13242638dd69a4b51341ad4871aebe142a40dc4c9098e375c26384c91442133470b84cb1c520dcc04d85372c7e10140e58dff2f124c9c36e863d07fe0f14285481987fe100436e8817839611a2402c3ff08021b5ca3944998932126c36b947c8fe34c3c9f247d382fa34923bfc4b31bed1a46b0e83fe8d1b1a34348850a8ecb16c497c46c781961012362c4cb098e37da360c6dd07f211a235dc53b0c7a142a2c5c26b2bb114de26684c90996131c71483911c2d12b6047824a877b1c142e940f98e0a5dda04dc09b1f8a03e43bf8ea5077a0f8c29284cd098e3c3c2568edb109a0abc3b787f10826104406c85c11eae4e34128827906ba3e2a256cf0f095a037c734803f09ea13cc26684c90996131c25984371c2e375c71483c707524ba423144ad806a133426384130fe61cec25643bd8136133426383bd08261fcc39d8f0f006a12b6aa38f56877b026c7e280f90efe149406f8e6901b202147878569077a4f9415392f31f150ef678780df1cd20ea47d4803501b213bc28684cd09961d9c98787cf0fea3eb41c58e8700863ecca4981b5801a01f207cc09b0efe3ee40da8fbf1f8a3a941de8fc50d42143426684c70b2a138c25680f9082512b626684cb01b2037c734808507523ea41c484ad102e1f4a1dec849103612b2124c391075906d604d877f1f723f1426684c70b92104407cc7ef103212b204dc77f0a1a026c07c84cb098e19441ba880508e503e626684c706ea1f143f584110b923ff204dc77f1d1a3ac43e68e770ee2026c7408e5d007a21c47388437109a395a04dc7c50fd613342638ebb0826104406f8e930a1a026c03594fa81371f343b8884d0f86143401887c9100e20cc3e6872d0a6e1aec03b82330ee2026c155958481371e2c0da86c704be1eb426587cf099a0e2c3b881f525ee0ef42868ef325ea0d9c36081af03660c4c2c580f90012026c2bf82488b171b1c36288730eca162a300c6010ec114de28685370d7701c4a7d453790da132c3e784cd071600c43b8872d0d8e1b1403b82330a6e162e0fa850d06ce561475f87610b161b1435d84cb098e4baa75fc4e90c062222758c50d10aa3a0472e803d272139de3e488191d623a042568e769d631f2440c850d1d7612b475f80df1d613aee792979701be3aea746c77f1dde143426684cb1d8a010c02d83750f861f243e787f510320e2c74384ad1fa23f5c21b8e8c9d8b14347c087f51d0e3cac9e78e8d9dde3cac26684c71d1a3b1498d87c50fd6104474985c125ea3bf4a78825104f20d747844e8d9dde13c4a8887cd0ee23b447668e8c9da321347714e8daa221f343b8884d1d193b369f2884d054e0aac768810b05460c249948ecc9ddf3cac79295110f861f343b887cf1f964f3c4268eee9f971334265804300b60e2c7ed4f2b81b2143475f4ef386fa4e2c7434ebf899a131c209977f06e93a1e2ec84c90996107a256c4c9098e12b2438c4c9099617644389390895b1a842564871a716107a1dec4cd099215f41de477f9f965e6477984cd0996131cbcd90010f821f0c3e687c90f8a1f3c3b888070fd611d4239841102a21dfc80685c920251dfe74386c70d8a1aec265854b075219547ef887510e24d0c3bf88371d7e3cac2e6823f2c495e6e80097991de6133426584c70f821f243e288070fd611d4209815101b202147435799af323f2abcbc4cd098e5e5abcccf2b2f323a1c26684c72a221f143f5841301be3afabccc03f1e56133426395110f861f143e787eb0826036403e84cd0996010c02d838b1fbd5e5ea88977f08255e56153952eaf2708ccb6b43418466) (ReplayFast.packedGroup 6 0x40cc49a921327c6442492a825113a63bf2819c4f309f622ceab788b313a701c446d489da6ae279220ec025002604b21ddd6cd12da1414012837106e64254849904307762634150907105560aa413e909d212e40ca1ddd04320fa1484a3996cd12da0dc41dd907105560aa484e903313a60f9e21d83e687775b341b78373299627741b89093212a424444e8505004a0d9416d82a320a60c2402889a5083a0df43e187cf0e1a0eec1c65097934a11f421d9096a8e700c401e9042a87f0aac9a253fb8a3216443c08854a6e34dc403b53e98a6a5ac29c5c4bd07bd0f861b884bf07c14cee2b583aa93770dc41f189baa6670dbc1b892d4916309ac4584ceb85c608ba4efc135068e33aca5349a586e20dcc4d287d313bd4356b8e823921a9272e28284f306e610fc4e5843c916309a4458530f804a004c1b9843f087a187c096510b8dea154cbc550c5a18a442a458c26d1161272e0948626937f18e4b1848b1a5d626fc4e5840d11614bae2de836f06e2035420352d58b620ffa8b1c173291545161478204a1cb0be431d834f05de0bb40e781432e0e1ba2811c63b05da4fa4b2850138ad603e27edcfdb18ed4036a599428a00f003c006819b02fd400667a847116a53ff6bbf841499f3449c9008cf923d13f8e3f4930c9fbf58345e74fdb97a2583463e4fd782f20282631c40918c53f4604f83dc8927124c222471fa1ca1c7a7e5c2fd11020bca7e4c471026a53227e2c3970c8a59aa7e1d16322360aac8a24fbf8c7653a27ddc7010ce93ee625393569f6711c4b064fb197025b646d44fad9906102c64c44b99d46042c98a40878972021a7d4c6392d093e2e36e86cf0ce90f4606783d09f135c2cb8691b90a1e46da7c0c60f0c2e142a3d3c7070f4d3dce09b846d02b24cec2294c8b88da503a598cb3119153d8e63b8b2f08e231ea7abc5450c720e9a7aac379006e51aa79ed73f0b253cae31d82f29e3712242614f0f898612242214f0dad22130a784c2c502590f461e892f89dfb00dc04780a90e621cec97a87cd04961386270837c9de700ec9fd4ba988162ea2777c46b026e586c22b4ed98b625a4a759c63908c93a961fe97769d471914af04e8d9e7a549238fc71f23753a1eaaf95189d030e443634e718d260c72734c27d292e5374a434e5d84a253c272bc48f0351133605c84cd0f721ef43a7873d036e054c726c18301c128ee25494a4938f16c41ce840492975acc9904931855654ba48cd37d03ee176c07687610e1a087473c490189a250fa46fc4472926110a43dc26126c1117e22f83a690d70d1c09a872e90332e6c40bd2d517291fe637981650952513a3f8d41502c652d23e8c2370cb51ec63bc82408ef71dec3d247a785f218ec33a47158a361c523ccd5290d8d1e1e27b84ff054659423bfc8df11ba009a3afc62b1b8e21acbbc475b8aa608fa144c0f705111d163ad8e908e87581c0ea415f82be029a38fd0e524ea0aa48ae40ab9cfa02aa38ac0350fe11b1627b84ef0ad91b0627e84f50ad90b46a3495d92bed08661a7813f2bfa081631d82ee80a70d2c77b8e4d03ee3c3436282a7066e0ce47aa8ea31f86555c01a857f27ca4e343b3876f04aa4bd49be824d0e2a3f240298f89058a3b640768e7905a20864108871b120224c44a5818706aa1a7cb2940538e2a3f247868ea30d8a0a9c7e193e50ece146c7aa857f006a555c77b81f7069a0d3c7b995210d823ec41b685d9040a014a38ac6c5058e3e22362d5031f111b06074834d069e548414e82bf1f6203bc76c46a38a364cf4b12469183c6079c52545958afe1652188c3111e35179e0fc808f0e19155e30588470b21047e3a2811e884307dc81143119d6600d47dd852106fa1f3439d83110f8e1c742108f62836b00540da442181b2134c80383e9264a4dac2068dec8623551c7b142d5881e3202159d46b10a906ce2259512835f00d429081a790aa1f3439d933282d328ec51e827d1471059e59b8bd90232310209cc27d0c5a1a0437686052d7a1a440d3879910d621ec1ac8fed0566570432a86a3007207d428781390f5a53949a88313062206b40d581af02ce05a42bf93f30f621e943d385c30a5206cc11c823505aa047438a874285ab11c4237855705aa1f543e887f908421d8a2abc9190666271a16ac2d50ffa1d7c210c4210bcd0b563c3800904961c7c2d48388836700e461441398c0a1a04376827d0d2221ec35186a50c5a21ac32a850f0a961e647f682b300725af40d383590f460b54b0593f3046a14b40d981390f6216642e186c109560474b5685568d83326462c87090ba5069e13e81a68d231e7c3d496be8bd312ac0ef937e88d318e423043fd8c361844285417b8a7a0e7a0bbc17b02ed026e26684c701360ff41f48dec87fb026c26684c709923a0470b43f9a8f61a9204dc09b0d8a3a4c2638db901360fe4259948087f3026c26484cb098e38a47498dd683a3205c202409b81361b140e885ed0bd20fe440c83911cae39dc23243f9813607442f686c5098a3a941fc881a83a311a41fe86c50136131c0e8852328a212cc6dc4499980e33d408c8b8c83a31b14234849907fa131426381d1096627fa24cc37306e20dbc34841d19fca39a4746868d0a160f3497c81d11cba1ba2234c3fd0d8a026c26484c7086a126440d43fd8d8a132426383fd09321b1404d84690bda))))) (q (q (q (ReplayFast.packedGroup 6 0x246c25f88c2923711c425f891a922b12fc490490f86de58c41b8837308c6070c36a84a10302243c261891386e20f8a487c02500360084009890f097a1dfa487c9bf097a1f4e50084711409093628284f30a0213ec12689ab1435093650a824d13f6128c1b9890f1376245430f89d30886244c08787d30eaa1edca034915937607ac50f84a306e625d448a8a11090e17f4156844306b2068c3de89130eae5b72487c9fb143e1414279850109f62394197890f12ea4f2c2fe89f70666244a4fbc1e50de2128c08c9619142212cc4fb49fb897a27da4f2d4a7289a52e24eec6690755275e500846d0efd274e094861f279526ae50a847111c9265e1a19457083b1ef4a14424d86e61074153824d137e243c4cb86b50885265e28284f306e6189c22147db8c7619c2126c41d054e009400987db04991f4e1b8837327be23b44d587d3142123b60ee8165031d0936126841d054e141427993cb0bfa1ad431389d711da0d744dd89151422265ca43879f0f6a501c511496d8cfe1bcc35248ed883a09349e585fd0d6a0a9c28284f30c4e275c28084fb12da239447e88cf11da39a44dd832111a525b612693cb0bfa1ad44b6847b094623b44e9848693af0a9c25182f91376245424388e911da23f44e9c46d145923a6474846d144524561b883730fa612dc19f48ed894656dc33f95a711d91f8e44287bf2851121e28284f30a0213ec4728a11143e19fcad3424d883a1414279850109f61f8c48a88e50a0a0a9c01282a306120dbc243843b13ba09344e9922d13ca275c87749e586de0dc494b424d86de0dc488c91b1237a460c860803b0122160c12687850f960dda243c505054e0094151830906e20dcc24389e508964b3488391cb24a2275c95c49e586de0dc49649105256a47144eb9246890f0dbc1b889dd13ca147c94b90ef245a121c94449edaaa21f0a4f2c36f06e246c48de918313ca43024eec44b13b9279628e8487aa6e121c3e149dd86e20dcc95091a521e248c494589d78122160c12689a7a63a544248ac9150fc61414279850109f623924c2c1db294124561b7837324b6112c92e47e3883a0a9c251850509e6243c9e585fd0d6a189c3f1846d122a12dc5118a2d0cfe569c492c3331375245623682a7121e24544928119123524961b783732286112c8a04915854e243c9e585050d6a17f4251802506e20dcc15187d3134e046448a89250cfe569c4c249a786e60dc428282a7004a0a8c3e9890f279613cc35a8627054218ec2fe84a31236288c51689e503b25864bb786ef144d261619089ba921f009400987da8fc7107415384a30a0a00941b883730fc60a841518fbf0fa6287c508867f2b4e26ec191891302320764b0c86f114291f8e20e87e3122612fc4fb47e3854e00940098181023204b489e441d8fc6068c20e82c5057e243a3f1c7e3279525e6a5994e492db0d744dd47e38946141401284f306e20dcc2fe86b512da189c4c287e305420a8c3e989790cfe269c17c88cb2b4e26ea4d3c9bf12ea0dbc4d3844b13a654bc8d049d386de4a224d3c37325160dcca9791a48fc71f8c487496d858e0b0448747e38a0a13cc1b982c70c4e26fc334897512da112c935919524fa558411c87e320dd25b6334836f24d2464c93b956104721f8c836490fa4b254bc8c747db834604b22f4c63b05d913861f695370fb656321f0c51d0a2e4af21ddd2f51d610d96270802500260dcc1b283bb07c217a4096843e8bd328042fe890f06e20dcc35a8a07098617a43e98681134d0f864eb83bb94020cf45038329134e1a0419989bb03d60eec2fe937f094612948b189fa87770ccc4dd83732c464d5a1b2c3e106ca13841b8938b07d2141401284f300260dcc1dd862713a50eee1dd896d13ae1f8c94649d786e6009400989d292db009400983732a2254bc3e192f512da274e0968442934b497c15592a892db0eec21d896d134a0aa43f19152934b0eec3f1925e92db0eec282802506e20a8c18487e325464e7491947e38036004c1b786692b690d968c3836f237e0dcc8e48371238e46cc2708505004a0d940fc80990b061f8c3c2939d06120a8c8cb896d01ee0ddc3e192f70fea1c341df83832a1925b68d9803721851f8e1b891c70b0602641b791bf0fc652ea270c96d054e54bc1b791bf06e2471c1f6896d134a03648618037012202a4398873b25ee1f3427083be934b4f0c1dd496da51a0dcc1638935858a110a459c02f0a364cf410445098de24662243d2f527390eeeb6683bb0a12121c4b684f32d9a13ec24388b3126925b64b68935131b484c11991cc92db24d446dc239046e45d2243d6cd126a121c84c489d806e195eaa994f0890f0dc4849836f21225b3427984fb11390eeeb66836f06e6532c4ee83bb12da0bd417b89bb11b627b40f181370df218ac1ad87b90e9e21b47f984870cad25b6b66893506de0dc495192992df24f8c97589d6913b15bc99989d687775b341dd90892366227449a48b188861ad421f489d847240cc95d43bbad9a25b4282802506e20dcc4e991c723920eec4c682a1232e09f44d2847d234e0d7444e89ba87775b344e983bb06e6469c82985fd087a41c449a84f309f622c44dd93e305f245d42b882372399414e8d3837312da0d744dd9053021e10fc838c4a31139414e15b879d0f72501c4f249d3ad9a0eec49a82390466) (ReplayFast.packedGroup 6 0x25024b0c4a7109d257e155950692bb2714457840b1379256e25494a692b319e433f86811385255633c867f0d024f444d649538de65d5ca1488a484ab0954415495184a61c824a7d6df138a079446a494d8996526a493c1dd2865240e108855326c9232e453840f1289231e108935927da08fa45dc1fd06ba5c4207cc61f01f122d628381ff09ea140c0fe84fd1d4622a417b8a28915307fc0fe8ea30a0e13d428184fd0bd228a244ac6190ce5087649d840912890086010826d04392236382977a910b271446a846d138108764428021043a22544468a0b081a22e244ac021043a22ec506840b1449223620784091169221613580208fef47fc95687e3846a46b238dc1ff2a5518be0fe8623a1aa406c80c458183fa0eee86790bd04664072187c1cb04cd087606a85bd2869062e25f8129088d00864d989530316240c0ee802112b208744b3832b0e060ce44a8894d02c60d543dc87bd0f6a1e743d1886d0eae1ea44b084bd061e0eec35b86790d160c4c4af82ad0552129c8ea43bb9366254c37f8927129a07fc0fe85fd0c3225943fb895d1d46253c17f827d0c5a53dc8c782350ca90c3e0ff81fd2dba257c34589ab0d6d0b5e08c807102ad0876010818b120617044d989530d320874193895112c212ac34081630de60774a14968128661ed43db87a9106a0c54143c891077653c210ec967120626cc10e418b8316128c1f4895883170ca44a88021067a0cdc4b3894d031609dc454418b8d02272c3db8835276e25943828961081625544ad856b266d0086010818b067a240a0c5c021067225340c58119118d062e4d98953129a07744b186fd06b61ed43d487b90f3a0084195895102c60a1c0c5831305620c3c2c08035011e092c4b087850e72103caa34287929a09f44a7896103fe07f4751895d1366254c0ee89630dfa0d6c3dc874f065a231a010c9b312ce0b5c4818021043b253410e895f02fa0cfa10ec9b312a6059425489e5118d00864b382d7120600844b1832712a2188c16288c71366254c0ee83590f7221b437e81ff03fa08744a78ea305ee25744b2801b124d08764d9895303ba0d643da87a90c66539434081630f6e20d43de87570f721e8c37e889503e60a1414381350fc6045c4e981910d4e224404794f1111a1e14317871b043a0b623f1c9b312a607741ac87bd0eae4d049ef46239366254c0ee83590f7e22144b042d792c60b5c46588a885af0b5c3db88350f721e743a7896312ce0cdc1948951004225640f6894d1366254c4b086230c0a259425f89bf12be1f8c46349bf894a503470d47e39366254c0ff81fd02e60694087832d12ba3a8c9e882fd2ea1188e34089b312a607fc0fe939f2b6e128c4af8173034a231c08789be85af26cc4a995bb12c500864b1862305ae008419b89028043188c4b385fd1366254c010895f0fc6267a010c9b312a6258c31189670bfa1bf40be89510d0200844e9c4ab12c10b5e16b8960933f12a44b642d79366254c4b3894d09ea141c31385fd03fe008c0fe899f12060ca44a8868113961ee43db874f0f3a1e8c41a939f094612944af88c705ae253c75185e90c7625747e5832d021e4e1216bc8c7026a09f47f6966f05ae043c4ae8629270a52b24e5c9b312a652e4463499f9366254c0f589670dfa12ac20788a9133e25440be95b712bd267e0c089b312a6259c18481630d02267c1fc4623867a240c195833912a225344b088c70bfa26cc4a981ff03fa188ca0387b90e9e1e744dfc32d1fda2574751894e8c470464311894c937707840388152936709cc13a88a912c6232e2078960910b12ac378888503fe50a43de87571366043c16685fd12da1a944af868112a205f60be88ca936712ac0ef93dd2dba3d6c4a8895f02ba232a4d5c5fd0c323fb44b2894f0fee3a8c4ae499f92a2240c06c89ab12ce50a43de87b50eae1ea49ef8033133d26ae4a8890302c62584a0387bd0eae0ce44a694a7118d267e0ee86810c665684a1949758b6e099a492c67b0ce618ec17e492183be12acba0429985320c7248dc6f7015d2456b448e089227004c30c86d52ece3dfa3ffd7790ffe115a196c46d0659243e6f08c070952375a47ec52d0a2a08d42ac48f58de650bc1ab48e989860e82469c0130d1e1a4c89f48cf80622222465c1ff0d2a0c72461c1dd03b622ba3e9c4ab0d4d1e6e74993368ec73fbc1aa467d83c65da47f9467b8e0a3cd2282c63b05e1140637884dc89f700c49b844f38cfa19ec3b1448783c6504a203c1192db90dce3fa950c86e3072c203436f8dee3fc21b2d11322660aac89d432d826e3fca012c79305190086a1794288037154cbbc401386ca00940098373003610f421f810f00420dc2126d28f2a5e46a2010c3730036008421f89bf0252272c1b9801b087a0cb42fe836f06e600842319631025e18a44df94cb049a267c0d889b304fa121c16b424d849a0dbc1b9802108c604bca658471119e232c469827d27e6121e3d0879b1fd90086010824c86e30b2c096424d80360dc41ef8a008043006c1b9843d0bfa09342368021261e18648b188fd11d20cccadb89ba849b006c1b9843d0bfa1414279850109f623942388a1b261e18648b18a1f142212942438924804311ac23688f48037244c12680250036008400989d6849b09344df890f004a006c010801311861f4c3bf48c3922a)) (q (ReplayFast.packedGroup 6 0x7fc751835501361ed412982f30c52131c18688c1122e247448f85c71221131e51888f91466154caea430d80421bccb0689af144a16846e34253825e5b440338fcb11f22304b0688ea848b00840f986490e36266444c8989134224144c3899b119a131ca0386ff0956583434085a108da1ed449388f50fe2371c2bf858d0bae13aa109c02104a2025c1978279064e0cdc19c821109ea13f4109856d0e3626644c489a1120a261c4cd84c7280e1bfc25585a10f6a263c6e389910c52226c5164213812e0cbc193833706720a9c612809b03fa5c3c0108211069207fc1098899119a26244d08905130e266c4ce94150dfa07740b185a10aa6498c87a923523561ed40478253006a371c39085df1395084e010825103fe07f427e8ea305d6594409786291152091418682132bce154c4e4424591e63f2c4e64213861a57544e7890713921bbc0ec95d510ee2702040c4f509fa02042b78097054e008412881fd2e66084cb8888bb20ae3fcc31785c9058a0b1c13c808f25ae0364054873b0e721f343b793e5236e476498d911c8103025c15384f509fa170404082130ae2091438dc1ff03fa0bdc2f44245804208444c540818032004413b808084273e240fe90571fe618bc04793251092212c39c87cb0ee24cd49f295372081025e0fe81ff0e363a8c122835d012e2704109830711aa253c4428a15026e271413b89c90df626e4b68806702b21d3c4118be709b9084e122835d012e00841288279060e1c144ae93370ad626da04bc1fd03fe1c6c751824506ba025c10988b9115622dca0386ff0f721ef43a78825060e228c50a813708da0cb4b1b93e1021e224e45284a32709084e1ae802104a209e4109840b03fa07fc7518307142a04bc44f976d1125227e449846d13b61544504489391b223842a8c5b11119084e00c801100fa0c1c4f0856b0769025e38d824506ba0c1c4a78a1506aa1ef4412809701e704bcb6880671f9623ac9f084a307d2237204bc24506ba253c1aa87b50f121ef43ab87b90ef21d3c38d8307142a04bc13b80d903fa07fc751802104265c642d086fd2da2019c07988570482025c2a88153112625ec4ff8119285a245a449c4d50efe11b44b98195285a24422a8c1fd03fe3a8c475840909aa1dfc470942d12c60f8c7a383c311cd025e04d8757004207cc01a80972b8a097404580a90e661ce439a87eb0ede104c9f284d50efe15444498713022a50b4460455183e611b40a9889f02261c4a04bc021069207cc129857f2a8e06dc39880972b260da4450889281e7026c0108213069207fc0f982350aa217248c590c92336094c04781b701e646e44c9c3672a6e00dca04477f8046006400f80110efe11b44fa495593aa5cc44f0471b9d620916122802104221c6c2c0c8ad12d207fc011801903fa0044466807d00e25c542c0905b20d240fc1548201205e04b40c093d520e91c6e0108211048a23341228021042209cc4c4896904ee266c37e83570f7a1d5c00c81fd00221c6c4aa970f2e22038c0418993133226441c8898f08020f0c4ca8407285a24124c9c993026e406ca07495584e6262413b899b0dfa13d427e856d1322263c44d8993203604dc7e5963700ce3d94482489b89ea13f4ab78277004209442818e812c0a3a4c23086710fff10d41f4471b84e6262413b899b0dfa0d5c3dc886d03fe18a43ff86390e36197c80d975c8e3709cc4c4827713361bf41ab87b500420d242d086290f7221b43ff86391326132c41581370e9e07f4b87871a8fff266c0ff899d0d82154c93191ab0556195238dc6d503c6503c0a98119120a406c38d833d12aa2682122c021042a09440ff81fd09fa3a8c2f482eb2ca2386c0978629050609dc13986c12e1e026c18688a91e563f2c4b5889b139a270412289c8861b1b04010834903fe235447988d111de1bf4add85a10aa61ed44159235061a498a141c1fd03fe17a400c84f509fa004403e97110ada09d40ff81fd0022006403e85e901360bac0978e1b00420d2414188f3139a22f44d881e72a5a02dc03887bd20b641a418581b6850707f40ff8ea30506141c27a850309fa5ce2141c1fd0022006403e96f8848b154c37a923524c643d48d587ff048a023c1414e1b804209440ff81fd09fa386a450c8a11ee6227a80dc8cd132611b44cc4ff383fa3fb68f2904d20753f2e0f197289e6b2874b0189c09e5726a446889a3026e503c37f89ae9d630d7417e499193322644204899a9cd3141c01182c5058e209a70dc2eb2ca2070c36a831c945b26644c988cd145311b49ab4a279d460c12146c5e50519288e01b8376943f15ac31c93889437433c11a90f4942b07fc0fe8f2a93e3077c4f849d789e2275a284c1df0a11284637994f489c314642704a0d8e0e4392503c68b2d7528168fe9704853305d414c4a0185ee451222fc54508bd271e06989c68d2307ac34849fb8dfe5d2a1e8c5b507a103360098251004203322f1c4c90bc527de1a395b8904f209c22349f18de251824ebc4f92cd9274e2549618939707eca24488f807a223a0cac1e30329270e265948e884307649834283840608041418281084126f64ff840913e126ce06592f8935b07fc0fe8135026e24ac751893c8e4711bc09b8722935709d418249678c725d3a4b2c9a302c6241a4b1c1ff03fa3a8c483891126ae11b446048cb9196) (q (ReplayFast.packedGroup 6 0x43c096843b087206040f98201006e45ba0f9c24506ba253c0f9835507d226e20f9cf89010200840fe87b90f7a1ed43ce8789056a07cc12c91e1016e02aa0f9c021069207cc0fe808f27aa3a1ca8d8f3724060a04185873106da5a5c0db40f3810207fc01181fd002203cc2758581025a060419e81a311f2175c35091ef055645da2ebc1fd22f6479c01a93d5241513ae0ff81fd09d645ec15491f489d707fc0fe82af0fad03ce1228eb1142a0d7404080f309d6160408c8907270a12fc4dc44eb86ba07f40ff8eb11d4627040118011021e04b419e8885138a273ca0186a1242d03ce1228eb1142a06ec09781fd03fe3a8c040802103c60d543dc87b50e9e1e247cc80f3141213ac08781531376019c9bd88b689d7078c1aa87b50f52160408c891106520cf49c284b71352287425185d7141d03ce04082451d62285427585810232078c1aa87b50f521ef4412812f0c5e11b4bb6935701e6224a317c91706520cf49c284b7135e28ac2518a210baf1a04a6a88f48b0307fc0fe95f3222113ae0108081048a078c1aa87b50f123e643dc874f1d62285409780230022043c0968153065a26ec0338a0b1eca22e217fc253048a02041418eb1142a04bc0fe81ff1d460d744b589731192078c1aa87b90e9e131c17f810f065a25ea263c081048a0d744b581fd0cd2131c7e588db2425131e236897a85ff02041228253050600841ae896b1192078c1aa87b50f123e644b887b90ef207f40ff8eb11d46225c32482ff006a4f943b3937d25ee563426382892a0e141c01181fd241e483421983c312dd131e9f2876f0e7200d401081ff03fa477427595470b424bfa17fc08103fe07cc0fe916922d644448bd823b011e00cc076806d0e2e39e2141c64903fe07f4153871b058a0b1c2c6830d098e0a0c8b54253848a0d7404082ff04a60c1c4ec82a7058a0c3217fc081048a0d7418389d9054e0b142c64253848a094c1ae89cd0b021ed43d487bd03fa07fc4ce8ea31432132c010834905fe00d418388f3054e0ce419b8327026e078c9f28a33123e26c43b781630c661ce40db80b72a8d0bfe122825306ba020417f83068b0356ec1aa8a2f03ce09dc45e42ff83fa07fc8b582a7058a0b1c141d11122f603b42ed85170f21094e122835d010207f4129898905fe1be41ab82a7058a0b1c3dc858d061a1de4263823d047645ec32888da84a709141ae80810042094400c801104a609e42e08283054e0b14163807d0b1a1604186c1ff03fa42e486690ab061a43622c6c1ff03fa45e48f9912f243e0c36076830d109916060fe84eb22d245ec81c857f0a2e4e3ca20859089d707fc0fe851b27ca1d9c3b5937d0e3a4c948ee96ff22450c362ed958085074bcc122425384ee09141ae830706720cdc193825284ab04dc2378fca848b02040fe916d010207fc0fe8283048a0952141c08101b207f486791ff09d60c3212ac28304aa020428381ff09ea07f44ce858104ea0cbc19a899b0d8225a4313855323e20aac9574581804222b412a899d0102094428381ff09ea07f44c4827903ce0d5437c91e9219e47fc97f87b9098e1b0c2cc886d054e0aac90086550c4e152c27ec7030ba5131e28d803512d24f9419c8337065e0c9c3b7876b134224144c489870e721c74a1487b50f5218cc71c802104a2160413c425584aa07f40ff85e901020084128916d23be433c8ff851b098e036427e896927ca0cbc3b582790e3a16062e0932489fb02040fe81ff0bd2095426380d9054e1602275c1fd0e761f341bc91f6898f07f486791df011e45b401a91ff03fe47a444c802103e622b413b8273061a266c4c487310e721cd42d095bb25ea1dbc3da951927ca1e24140825f017e1c4a186c1fd22da00d4aa391de84ab02040ff81fd22da09168f491df219e47fc01a851b04260df48fb42138f861f3497a87712a3209f49f2409780664c2a040c097064e084c13b80210422025c040824500420d240ff81fd06720cdc19789a1136a248c45f96ab139e3a8c0b180b706aa28744a687bc848b0ce447c4081842609d41098081012e09142b587050ba6187cb2e4245812e084c13b8021066e08441a481ff03fa09144c48907115e259446a89cd1d46230c05b80711382132c39142458042084404b821304ee0cdc1a481ff03fa254c7f787bd048a267447988bd1362247c75180b702c6253450c4245812e084c13b833712a61ef441287b910da1ed437981ff03fa0914751825511820c3448842558de60954210830d142509563d480210692141c27a850309fa239446884cb0c561a0412a8632861b04dc237862b09d5091604b8021066e254c3de88250422241446684211331084e04b802104a20ce419b832f064e09e41098021042a084412282c703fe07f41828ea3061a131c51888f9143a28cc2a981e308de5b8a263c6c1013607f40ff8ea3061a1bcc1ab87b90f6a1d3c43684c70c521af4179812f2da2019c2c6862b11c6244479a81e30c96054c326910d031223d22c6c7a900420d244d8891f2d8a058c4a88632898f1bcc26388ef142e28bc09b846f09d71f44a0744c7804216846e389b11352006c468430d804227244e789a311aa27344e085a10dea154c265875e84a707f40ff8ea300420d2445a82531392273c48388d5139a27044e285a10dea2564265862b26de1082129c94f03fa) (ReplayFast.packedGroup 6 0x1b8e76082ab1d3911464ac84cf09a611446f5840b08122b9413b8e0088a325642528451067a133c199892d2b8607ac37f83291ada1b8c9d0816b09a637cc1ad87bd04de24ac23681372eda54c4576827112751b8e228833d12b2129426984091be5114622884a30db21b444a8892888a32564267876b12520cd44a68e1512b207ac22889050dc61b44267846b0c56574c2a585d3120d1dae4ac894f099e134c199833d125a570c48e893703d611ac315876b1be6102420593a104ee2bb24acc9591ad60cac194892892b3253c681895b12b22b9a4adc4cf1bfe1a142698ded09a237dc0e786df04ee09ac1398e071986362c2cf80c30dfa5244add8d450f6a1e243d4825f293a4d424acc4d31bda02e42678dff02d60d142688df7098a256413a8d8b03ce0d543de81b7026e2e6a4acc4d312a737b42068e0692a3186435b494f86720cdc494494dad2a2fca49ecaed094a2b9249dccc9094a330249bd4d91c2124b66c484a51b2124ae63e84a518e909be1378b989253133c492c9231c1637fc2548c129247247c60c84a51821247e25384ab1c09247626786078c0e342248bcff7055e3c5a488c9111dea3b1c1558ed2922339447c382a91e59241e2048c15094e3802482c4cf09a637ac6f684a7181923e60238049077123be2ec85db11af3ed4ae78f7488a3235c22848eb897a18649e648e7817250f2249c48f0925239636e86cf0b7216d4309867091c73fec78348e1ad1e0abc8a448d9a16a0abc864461d83ca046425594a9294d184e30e861303e52346aec9468919737242388b869147228c456856b119323245d5846b174523262368c22915b37042368b86914f12f408448a39c2637145d3856b2e55226e28e86a12b0e4e4231ec63d0282118a44cc5230cd23a5a303cd011a0505f6008817c8997168442b417d82fa24a444c833706720cbc47f8949125e50a43de87b3126e0f8c1db83c319ae24fa0bec011115a22640be827511360cf41948949125a24dc4a084bf137e0f941e1893e84fb42f487c82ab21c105f600888ad0b82228c44c83eb04ea226c45388ff03ce0d543de87b50f6e1ecc3d4883504fa24b40be832b127e25243fc899f19ae12a4a1886072b1a4bbc995427d83ce008405b801111fe0a9c1a481ff03fa0c240b1833f0e0609f44958ea3127a132c0db812f05e64f3425e893691870abc89e427d82c609f4a4b83130cf21adc25e8a0713f122fe398951a917b18e433848a99dd61d9c3b487730e2252ac16788a8917704dc74148b982ca256a45bc46f2c2d22d608c86ef13a522be25487d69147228c456c0111195228e451801111321c1499b856b1265228e00882a70a0e13d431386b507d224da44cc8a3114a102c44c48ab884e118a454d5150ab1156e09a81370ab51e3e9a1838f0a621e3a452c0111281228e00888a691430044494489f802224da44dc011125d2266008893a912f018c99648938ad2158c0f9488586160692438c7130349212e0f681a4908f15ac492480d841e4ef429f804e8ff7034c01347f1884e52b425a96488faf05949c095ef28511f46aec84032f0d1e4e2068a788c7b1184a34863d054114be33f838f071614bc1f68831101a329a18dc31b067d1e463fd88488eeb19fc252882b103e14022aec6dd0d9e19ba2adc77527d1137e2ae84df0ab51e0e016957a8eff1504bac476bad6e0d62009c0131f011d7e0098ea487fb004c1fe4723802621c238dc0131dc51a36009868c87a7004c1e946bb80261aea0bbc01302ed1c5e00993b88e27004ca23468780265d9a31bc0132e9918be00986368baf004c696458d802644fa2c0c0132c7d142e0098fe489d7004ca7344c78026509a186c013275d0c2e009946685ff004c9eb428d80264e1a141c0130d0d094e00992e6848b004c97440278026009a0f9c0130a1503de31d95de81e742b415790de81035d8486540258bea122c2194011848a00941678011058e3ac2008c025059e09141ae8305004a0b3c1228011066e3ac2008c245010207fc01181fd002203cc07b81f31e1244920f9c649004607f400881f31e124442109c869108e3c520f9c02303fa00444af80351e1242aa07bc2450102008c0fe80111e1244c2079c025010207fc0fe84eb01e645ec8fa90d9243e479c1098379241503ce324808103fe07f4079916b2a5e47aa079c08103fa176c07990b922f2145c30588630f960de48b740f38072257a012c253048a02040ff81fd05063ac47518a15025e00948bc91f301e644bc15489731192131c2c640f3810207f40ff82451d623a8c0118011025a068c07b9214804b07f40ff82450102094c1418eb11d46008c008802501e642ac09681a3010207f486980f787d20c2a079c08103fa07fc86690b904a609141418eb1142a04bc751810f05520c344b984c711910096129824501020a0c7588a1503fa07fc751835d05fe03cc0f9828d006a00940c09385097e03dc15491ed06171dfc4ff40f783fa448c9ea9128804b07f40ff8ea30a0e008c30c833f061205f4219830b224a448c895951901ee17940128782861707fc0fe82a923ba4ca48f5428d83fe07f48b5911101da0c2ca8081fd03fe45ac8b4850700460c240be951908661e0c8b9879305190c2e0fe9111006645a40c093d522dd07ce12280f30cd217f47588a15025e07f404080230022)))) (q (q (ReplayFast.packedGroup 6 0x3eaa07ac47701ea0a9c2288311021e068c4c5813b09ca3c4a09dc38907ea03d415384510622068c4c5824f03663a2473586d90a3e00f409d41b381ea0a9c22883110346262c0e4836d036626647bb8fab04365e4c79d41b381ea0a9c22883110346262c087824f03921b4436f80b50cda03041dc835d06020b3ca5587731d4e223c2a740f58712073c12781c906da0a9c22883110dce03d47bd8959122e39cc0d1898b1f6a3ab4060821b2f263cfa07ac38907ea1b9c39381cf01ea06cc2288311071e068c1c541b3816a06cc735438f8e4e0fd44ae81cf07121b9c07a81c906da0a9c1c7898b1eea086c79c438f8e4e0fd40e783890dce03d41c5c24f1f9a0abc76e40f5849e110c01e94db0f861fd44ae844b03920db415384510622068c4c587470bb2108c002838f09ce02d407a8e630436258a07ac44b007a536c3e187f50bb2108c002838f09ce02d41c580f5083e1f2440388330f9a1cb44ae852103920db415384d10ed61f6410d8e490a5e19243028471060e0cd4717452f871e14c422884c50a5d1f661c7853108a2131472387d90a5f11cc30486f10a5d1f66228831109a219243028471114e38ba3b5c44b09a23d0c5d84747849e07241b68f871d123d240d9821b01691c9e37383890f9e1f0c39395110e8d1c9e3ec872d07ea112c3738389049e134426989110e4e3bd47448151005a01245d88f4317451c9e0e482a7055e147c72c872710ce3b22393c02f0fb21dc439347478fb21dc412781c906da0a9c2288311021e068c4c58fcd1cd63dd428f802f1d4e030410d8f390e4f08cc10446e79e220fd41c48e5f039e3c5c225836d1e06093c796893b03920a9c22883112e8e1f0c3e787f512ba06ccafd8ef9016a3b1c10d81a313151b8e7e68e8929de3ada36ccfd91cda266405a865111f913962728e948a9f3f8476084e5933203021fac36d1efa0fd477384510622068c1c48e751e320724153898b1d5e3edc060821b2f263d021c4c389039e093c22181cf049e0db415384510622068c01f812d0a9e03a47c38f031ef63dd42ec851f0e8d0e260e7824f06da0a9c228831109a60e240d1803f0a9e3e1c7818f7b1efa3dd43b5844b007a562cade8fe7016a149c11a86511de10e261c48ee7049e134c4ac8e8f0896562c76f4477839e093c22143f5849e400c1578f188713093c0e783f4849f07241538451062210d435a824f071211dc44c80b5009e139c78b8f191e2200ec289837d0f861f343e287cf0e5a1c444ae8f1309ca56f42768e970c9215542e48f2689cb241c72f88f90f0511de1b68f03071311dc12780b5009e0e2411a89691cd63a9c7db8fc702a2589403bc72700ed0e2623b804f016a08d42288311086a0e247538fb51f6e139427695bd1f8e3eacb12886512b913961c4836d1eea11441888477016a013c11a851509ce093c01c86b5054e3a5c32494390ab10e261c4847792ca07221c4c04f12d202d2127c45106221ad421d81c906da0a9c74788991da501de0178047046601da0e7c4510622106421a843712b107267d181c91f4e3c2c1578ed7054e1b7c1b68f71039e093c178949506123e347a993291d41093e7a98451062207247d38f0b055e3b5c0d1824f054e14fc23b82511d423e8ca7887850f960e2223bc98b26c10e261bc8f8c849f07247d38f0b055e268a0e4c9af06da3dc415384510622074c0e784d1038207242918f97049e229c74b424f899e13441b68f712b563e544d88ed70392074c0e781c11f2e03bc153845106221b9c36c86d10dbe134c3248f8d00763c2c371958b1f22112ca6d87c30f924bd43e787f5100e2574211847708e63ccc27484e5023220341c78389284a000c128824f11025cecbb78c1b081212fc6fc424f8612093c7a946e38a42399c48e97490f92201c23b94ef1f9d1796228831108763a3a1b6c6e305523c2c37182a9021e09ec0fd8451062225ac05a8911086a3c5c2f28451062210d478b836d09ce3c4401d851306fa1f0c3b0894f1e4d25ae087827b12d526d65258a4708d6293a371c27b0dc63b5c747896b92ca2442371c451062210ec4b586e31e5a068c21b82a71e2e3c6474a8f110a3a00dc4c58999136a3c4a4c5c00b29091b8e2288311087609ec15382ab1f4e262c37149b59d3217724c5c451062210ec7e685210346133c4c584c30d3240541bc87c70e3a16547b6498b88a20c440d1827b097a262a4b5c0c108a20c4421d827b0dc625aa4d8c45108760c424d7c04f016a3c2c4b48f8c93534f9c11749a381823a824d0c2ad27dd26764ce803b006239624cecedd005a39aa4cdcf172ab23b1a4ccc4d109a6265247bc03b11ee1f024cac53d074d264613b8084931f00fc096498b8db207241ae9674931314fc2b7492b9bc224ac5c94987aa5e3b724bdc4e72b2d25ce0c48ef292e32df41ee496f89a2374a4b5c0c11d2925a611a96d692cb19a44ec49639cea3984739895d88964d0a4adcef91e4e3c4c7888e951e2e3c641bc844b1ed1256626784d1122256ac48b8ee492a3147c155906488a3128c1f48450927717642ed893b1e2d253e2bf8efe9137176c44d494d89a2133c7c195ab1fe924eeae78f02926f29a453184a514c924b60768f86925711b46ea4929a63600ec47b491d82a2399a483c20f1f8208dc72f4905807250ea45dc1e311751dae7bd844b1eed) (q (ReplayFast.packedGroup 6 0x4e443e6877101ea114418884351d5a4f9478b4187816a11441889015086a3fd205ad45d016a253409d851d00760df43e488330f9a1d243e1937d009e152c03b806701ea134426785db049e03b473c881305165bac306834703b21bb42f188772a7a27c471440b589a2133c05a83b9030e07e42bf95ad0276147401d837d0f9220cc3e1937d0f9a013c2a581c106ce03d42ed824f01da39e4b75860d0ec20d1c37682170bc654f49814187816a04ec28e803b06fa1f2441987cd0e921f0c9be80f508a2061c2ed824f01da204c145860d03b251da0c3c187077304ec28e803b06fa1f2441987cd0e921f0c3fa804f0a9601dc03380f50bb24c64b7e93f92bf65bac0ec869f10ed02d609d851d00760df43e68771109a02d477f41b389d218320c3c1b31ebd02d609d851d00760df43e3871d0f9a1cec3e1937d0f9e4bd42fe84d300ee013cac5810f01ea1344262857f011e4ca499294f111120d1434085c50b9602b40548251016e061c0c1840f081a0e24709948307e2110cab3838d2b9e3cba027c1c1027600ec05a8f5d0f8e1c7402782350276144c77f83f51e4d013e09d803b016a3d743e3871d0a26013c1dc90151eda0fd62e49324877302d4027813b00763d743e3871d0a2607041dc83f50aa619447ff93251ec10fd609d803b016a3d743e287110a26139c07a85552dd617242ed894c838307043e0813a83830fd432481c087eb1f14388813b07ea02d427393b287eb134c20f8c9b190a102c2048a7d04ee327a0e0c1c107e9107e20f81c11e5a19a4785441f81ea04ec0e0893b2dd619241fac4d116623c621f8ce4f027617f43e488330f9a1f0c9be803b01ea3f541dc8fd32b9e3ddc2ed824f0bc654f4b7541c1838204ea1dcc10f28b50e2e1c5813a871f1f3c3e1837887130164a0f4385984e11c458e43819be22bac2058e08827704ec7db437b84ee36ca1b6d3e5006a547a138c13728025d0209dc36d00ee1b4426886df099e134c09d956d1f56374c338866d010a5cec1bd82f727523ce41c2838117122d94596844b04223ed41388b3e870b1b441b686df09a204ec6e9866d00ee19c41bd82f727523ce4b9d808509a655b47d584cf1b9e34ec634844b04223ed465b8271886609c41c1c4f909e215ba1c0c2f707ea13442368c651a72084465a8271201d0dee07a838e82770dec1b68fcd11de01dc03380f50da2134436f84d30276343c7098ba708de387c338866d0cf60bdc17d854b2b16387464093a91b2a3eac79c86fd03c60d6c1c687b90faa1de441982410a3e182a09dc36d1f9a23bc03b80f502763eac02d8999016a1444328860b10ba1c444bd85c91f8d04ee1bd836d1f9a23bc07a83f307e23d647e38ea703f2145c2bf83830c9e114418884d101ea0db47e688ef03f2145c2bf83831dc212fc7c68f9b0c96023c1bf8e4b098a0e04306869b10560b1419787b51e223b7495f8359006a04ec6ce43818afe07e41b4885b10be4bd43e787610e3a5464a78838507021654340878e87070da4305885b10c61d84404838108e50dee1b68fcd11de03d41bd8649070610247ac8fc70a2e15fc2ab438389a601dc368836d0dbe19b4ac58fab0ce219247e688ef01ea0e0c17b93a91e720e343ea88330c16145c7e3438381ea13442698b5708da342a1bdc4d106f610242058e2d04ee2be41c396a486f7134426988c886e714d43b0413b9f5604ec1b68fcd11de112c1c083832bba235a1b6c451062210ec76e837306da19a47c643739f6e03d47c682c707110db605a84e7009e03d432489051e21070607a954880ef01dc78c81c10ede3edc07a958483833c6473a802f0f96536c7db407780ee39ac1c58e5e80ef0db403b81c109ca03d41b9841f00ee03d4268837b176a05441dc437b80ee139425780f506f605444c3437386da070403b84e506e611bc298837b095f0b1c796437b81ea114418884d106f610d459882332a5e12ba298c451062210dc1648ff71e5a112c371437380ee139407a84d106e62ec40a8841f01ea0ee64c38ec686e711c403b84e501ea114418883b9133a14c47968435057a3c5c4cd8f0306e61d02298c2c706f703d47e68ef5088614841bd95cf1259107e164841e89cb03d41c4441f883e3cb2257cfb5089612ba0e0c36d00ee03d40e083899f3e06c210dc3ad0a7a15b20e0c36d03820b14b1e8451062210dcae7821b071214c4781438981ea147c11983892a92054476e421b88a20c4421b84e5043614c67638f1102a2093a10dc4e508a20c4421b84d109a614c40a8821b1d9114c64ce807701ea261c43f82cf0a5f0d7418244e589a2573c269821b1e5d11de278856c87730b2423b8f2c80ef192407a80770cd20ee40178477071623bca82447781ea107ea978fcc877303d4796893b2e023c4203bc6d10dbe19b42f2815108a20c4421a80b501ea01dc7888f170bca144c9fc41c181ea1b4436f81c112de19b430f838f871e2d4a0e0c1c10771074e6bc846d16e907060e984d10382037c0738ad915aa11b452043b987723a9a1fac4d109a622b46e243b986da25bc334864901ea00c41c58f2d12764d121c7c0f509a233c42368cf4871703d4a974389805e08cc7d7407781ea02d4027807720150db678580f52a5e3e32127c51d1341086e9e383ac839f4f4c17941c9a83e09b49e941b3ab9e3d3209dc36706d2) (ReplayFast.packedGroup 6 0xa3677b828c96af337c17f43a5abb214f4b1483a489270484267849316ad23464688ea29a1b027c0134d0b8d961b5c2e94d098ba626d62d789b4852b0a5414d82fc921f243c3938c0b094e376a511c1c30142094a0afc03702be288a680cdb91aea36fcb068bfe8e8b1d147454cef8a5a20f2675c34f04a6009c07a810705e51b9e0bb86e693f307b40df96d10372039c23989f899b706e442549b1837206fc9bd89b09983583c6c54a2194423162648cc91167611b464e4cb5888e110c0cd848d0985229e1c588a698eb08447cc4c65802a0e9a5b4cc6116d232ca631c03d217920f6289883c98ab00ec8544a2582822892625d1f7233e08d49484a1b943642f2615cc7d18a231ec5978c730dda22da611cfdb18a11b8e1a680f485230a443714c1b8cda0b1c7c54c198c325d92608c6cd2b352fde0138be781f604142214417882e54da44bc03d0a5a08d444b4bb585c20c125d8c2c11d2d2ebe91392571d5244e241ec83d0aa912461ee849107d12e8e04f817707b92e1eb7a8306960f3ff49c843418a420d023eed175237e02648e345838732009a1f6c471160d02662c1809907da1f742a64b69842234da5abc5870d2d2cfe2368db4963b00c4a768072870b11ac1c2441f869e07cc48b841f2ca12be6681935719c52bd60d88b5508e2340a572cc69165a11b46324ad9af0e0e7c9d694e295ab3a8cbc3946894f3374cb3d97871d4529a6012844294c714ec3234a4797422dc409c8b6694672e4c5ba8b190ff22e2a49dc93b15b128c6550860515f528be6a28d4108162aca516c58903e528ae1e28588944b10ac2314a21965611b462a4a1d885a130a50cc6930d1e224a50bcb471996333a389cc4b0d02327232cc53f0cb21c4a509c6f50cb5283e37b86ed1c79282e28e85212d96476a48ec31d0d1e2472504c523098a189a4ffc4c5099e110a4fcc0c5098d27d671a88af1b51211642284ab094a30aa4f0c6dd0d9e19c24acc53d2f11061e1a68121030e25624edc6e1039a119a092c125004d1e563ca950c93ab1a3c18e49c18daa27024e7c2c5060127362558bf6939336a495f81590e9e208c9898bfa938b041421949c18b12245a4dfd5cb171d26e6081880c936f1a54aed49b58b5a0ff4b2e48d9802a23624d8c04f074d26be1e392f88d671ab435949a3922e04824d0d1af231e0ab488a499d85e20bcc4cdc2b9060d2666b7b8987989e31bc7ef8c6892f74d9c7c5861305f923e68d688f922ad25be786802692d71c04257496385c604824adc1f1060a0b8407a463da69218f2086c10d004d256634781f2929f240432081f2927724ec54d47479f861d1cb1591d0929b102c6c2493b94b62b7c52096af15b924b60f28a3e923b1a4c0f946b38d66048248bc6430c7e07ca1c3c387136924463168b68920f094401085bb0b6e24161fe936691f7161c09048f985524992477c6610cce048246cc01d0291074e0e98d7c91af151c6754713845e1c4c12980f491a71b54365866e914f052407a489981fe203244bc5132ad1223e2898af52a6d222e38980f487f3059433f83f8910b4ed4aa3417183da05c40d248778e020a0e14186b690cf1a343ea4865a00206c2431c09f01e92176076882a90b70ff405a482baa8e179c398481391b2443a406c41f05412026047836c8da71b4c37086708ffb347c68e84091a19125e24b87d48fb3173cb2d47d58b0e0f723e0c669058e23ea3c7c2110de61dfeb9b835a8dbf084436f476b869a234c090411f8066047caca47479f860abc15492828e8742f48d4818922291d0667b8cef081233d2393c4ab094a3012374c105004d1b9e04f83da8dc704fc08644eb89d6039a36fc23f2e6a501a36ccc6b14e231a43638c6286271aec32e404b8d0a077c2389741103e202c427836b02ca121441087550f52208c3d183450dee3d1c7ad83150626568ca538091022e04444e5950d11161ff4025879729a20a22368c46b08e22eba353c427096653aa053c03f01f60b1409d8027030202240534689819a099a32cc06100ba03d22fcc40914950a2e08585f92b11013628e80370bb60da4076931b049e0ab430587c30f9207649a2818326fa20ccab3828b0c1a04d434086ed0d4e4b8441a85e7009a1d720d3c031034d194615695668c17204c9cc94cc827700fc09d45f388e21bdc05793051f9117c62a986588bcb0774af545cb81ea1c4c09d45578c8a051caef84b9004e13ac0bc80f48a9f339c1928cda809f013c44b4531809e518a273c04f0efd1396027888489a7013c3a14219809e0862268c04f1ff1133e02785f0898b013cbbe44af809e5e32239c04f25f5114602794228897013c9cd441f809e17ca082c04f02090c2e027830a87e3013ca3243b9809e51121c5c04f26bd0c460278688851b013c9de4217809e4e0a0eac04f051907060279308830f013c9a7413b809e4c0207dc04f01f5048602786e881eb013c0ea40eb83ba34949ef40c1809e17c4ac740b58c5e19c203bc0eb03060482027c4d308a20c4403b813b009e02d401b80c12b160e2c07a8ec7086e4e444ad87c307124bd472e8efe81eb0e2c79340b587163a52027c13b01ea54bc09d80b500760ddc3e192f50832134c03b804f2b163bfc4ad8f271d2a53c41288388816b04ec01d818727221f343b880b501ea070476093e51e59070609d803b030e))) (q (ReplayFast.packedGroup 6 0x538c9b644538b7a5a4a116c30700b607f446b95d90a9208b41358261036a3b744ec833706720c9c292895b0e163d840bf4385860e22dc163830707520ce402d827700fa3e24608826d2bb200a49e78edd036a1704153830506fe019c19b8b87133a3b6409785d30dd64afc1f484a307c60edc2218e991d4a10641f586d108220e1422946d18fe61fac3b887c5108608341ba9181264a46e21c2c3851c561b4471988150f7e501c5bdcb7b08d62e0a368c6d1177938ce0b284829c5711c42368e331c561f5c6d04f7d872629d61e281f29193102c4644453a6ae1374411874f100253242298b7a870b0e1453a4b79947e102c5bc48b7860e0b1c183833700b609dc9e78443088e09b418383050752019c19c82b92c02342c7878a1d11a228b41c988b6833706840cd80f4916f042445b4f7b888e110c7bbccb50986109c4534ba98bf2103c5d44f758c7633aa734ce690dd2110a7b9c61f088d062e30f818a9ee31b744e04f6d89da4fd27b4c2a32cae1342712cb0d1c7a102c7124e6b91ae5094b9293970241040e0818e6a9c1b116c1d542559c1a36345ce82551bf13d8634681209ebf18ec3364f4982e63d227aed5e323193d6618b819b067d3d4e15482af23e93d364ff88269e0719a453488271e06085a7a4c4b710953d0e8aa91ab0552498a7a0caa5147211b45504d199a462d7c2368d189e7f0bcc0bc888096fb23ec1ea49e582ca279246fc443088e237c2448b7c8dc75a342f78107820e040c371829e9e7723ec1ed4f39973a37e42378e0c9e6f16142c382170d893cd65bc8b8108122dfa785c67313c23c2a47dc58511f524162c285b912092ba65368c41081e30fa4a9cae912a53cceb1c898e9e5f1f549ba84ae9b9337249ab8ce11b062dd4b278bf082af04640ab4f2dae4a1b1a688c50b0d8d22162bf888495d34dac574840b1bdd33f667e8d050812340a54fcd112f1e2a7c2048aa48abb0ff42ae4f2baada54a42dc89b29e4f25ac17e4f258d5630ba65fccbf08da330a6c9cb7908da364a790cb3f1b71291607f96c88aaf155c0ff8ea28bf329342fc8a449e335c6c63b40fd833a03f278bca43173a103c5cd4ec99c0e2e747648df8953b341454e840f1a053be601e8ef89e27276c4a749a3869e268a4b7c177093e02844b74f11abb20eaa786c4f709de15ba35cc6b9104d190e3218645122e0f141d34f0b87521b1a784cd7f26ae3772781c4f12cb53bfea978c55806e315277cc035007242ca77ac04d2a5e4b1c4af92729de346dc938895f258901368dc8f212386466c79291db2192013488f495392a62b9a617c6d50d9619b2616d3310719309e84f8db8983f55fc328447789f211da42fca69042d1cd639a885e964f2c9c6034a75984e30bc7648b248f27307c533840b18590b5653a8fad14ea1e4c16a4e358a161012539cc7914e6103c63b4d59806e2efa618cc15181a102460949f1986238d46d48db113e2356271acd711c7a22bc71a4d71908a4d5a618cc31185a2fec6b8884528653b9e60a8d8d1c0e58347074ee5982a154c60b4ee398f62cbc2378c729dbf290c575846f15c53b7600793c09c7315f42c843f1a39a54bc95d40fd81fa065c1f8476b8e0a1daa1fac50f07e926e61d48e38839b07344dc460b8076182a03bc03300ed3b5e28d85949c3f00dc9ea49d789fe275a2fbc5f71c3d283e37a8a0e9d9b077c98946838bde1a0a22fc3a91d9905060a08fa880c7018c22f479784ee05f2146c20f0519178e3cb85e2899b078426649978952265a4efc1d913bd0ace01882b29da715fc9fd47d38de21f4a764c1e51ee53b1e7e294688157144c05545c788de171a760c6452bbd3ade20195d89d5f3abc2058df108e22e52757ca4308e22baa6c2cac1129a362a490d2532596484404c92ce81fb263c07e83f0916f22dcb4e8e110de2382245bc8b7124236142058ac09d5b4c84113962e9d53027406b47818f024c92753d23f256e481404c92b29d4b3a7427f88268fbb1f748c34a2d84ee05f45164207840e467a750c443088e12dc219449189220f8a74ec3e307ba3a6625983e89d2f0b3419f4e95ab6633aa747c163294d3a264db833e9d0f176c4e54e8396ea04645f84e79802a4d82490d357124252fa45bce091bee362c45b8b9a9243501ca0787bd026e20946fe8dfb1242303a73ac4c3091a110a2ebd5e90bad39ce1958e6da5e222c22c7c7810b1d291e5238b9e9cd7041c07a4e67ab2a51049954e63a9620d6a730c4ab1b7d37266f08b8d1afa301c6e48cf49cbf37846038d7d201a301c3198d609cbb2f145908bb9163e1f5a72cc68d0bf539461228464945b0bfc5164e4f83ca2dda725cc4f195e08446994a6994d2111a245c48b08852cfe59f8b849c93128cb1a89229c8f4a34b6b91a69c730e24afb8ecc8097129c025494f929e048231bc637042d387e18c829e9c3b159c0f94e1b86320ae42684e13842247ea702d5d911b52636aec9710911707b4071807900f6222a46dd09911b62632700c1ed01cd02ae01b80aa9bd71be41ab4557869e155a6e4c6f32bfd1f8e3f191fe8b231464b9f85909b834a4c6b6d52f2359212642487cb10aa544481f4d419dee39941198f069a734de483a4d2d944a588401383cb03e534968d392a5047241f2687d1a72a5e4a32309c5ad0b5e184c2ae4b57acee2d5a66fc20f0456) (q (ReplayFast.packedGroup 6 0xce4a34825509460f943918a2301ea05dc1f2802500f209dc38581091cd61d6a12ac0250572087413583270672185c12a475b8fba54bc7534255860a038c03d807901ca09dc03383e30e4609546158a2301ea05dc3ad8e6b098624823adc6eb0d9a0bcc10787930eb62fcc5bb92191b1d1d6e1ab87b90ef21d6c11f96c51c0638442e494308f2737ec6c38deb2e6a1d6a30bc30528d2185a391c067002230aa30bc3e30211087619b821c8b7f10246f4421d81c60094200807b04ee16fc0e180a10c2e0914008821d1281185e2df81c305ee038c0728be7114d16fe012975b01c601e403d80e501ea0f8c16285bf0c2d1b4600897168c2f227c0bb8027020a110419c84c28bdb22bc64945bf81c6039417b82c506723d322abc66d099e224a283d45f02a512b62b1866b112616fc2674453a5820aac9374393804a0eaa116cdf11bd211bc5ca4025875208b42568667004a3b741c98329066e220417e845307223b040a38ea3284209840cd83e912a5114e1d4822d095a199c0128393066e0bf476e83291102016c0be86610a0e09e422988ef2726155ca254393804a08b425686d1058e0bf433383a9072e4c542f683930e463c9430b966111dd1c8e163817d067e199c483875f0d2623ba1c9c17d07520e4a368c4ad058e0bf402d80251dba05f411686670752141c13c845311de3c9418d8e1b067e4e4c73883fc8a0f3b642e943939a1209e2012c22d095a198402d80e301ca01ec28382fd004a051c98a8a15020a009c2c58efe804b09ac02d84ad01c60394012850705fa210c116807b04ee199c33095d905e604bc0e186d107d2212c08786110c361c8c1c98067113e3dd41e7967d1032078cb9381528e47227c511439391f61c8c1c98b7c8da30cf419486670cc2128c21d8793144623ec3088f490c360ff49cb97431345009613580248aaf100c47d83fc804b141c17e822d00f60394071827701b212b433083a900b6576401281ff05ba3bfc7ba4025abb204ec17e866100b60dfc179813f004a186474483a0804b0bf433082f3027e070c097813b0bfa019c25186b5067e23f44db8679004a130c1f183b70aae1e4c7ba941d0da11e4e00888a5125e5c5c9ab46d18f2620f447a86d113f638f241ecfb11b6227245c046d186ae23d436887bd1fc6334a3c9d2bf107a27ec20487930da24dfc6cd483da57e20f46d18dad17f222d45bf483d8dfa0d5c47a86d10f7a3f8c668479393f610246c986d186ae23d43dc8c21175a1d3c2f24557859e3e242ab88b70da202244508cea8aaf29946914507895a187c11644ad875208b4ace850704f2155c194805b279e4d9c25682fd0c761e4c17082610336111a3c9c279061e5a64179455780b6141c1d4822d2b3a09e49e79367185e12b417e896b0c760b3c324833f0aae0b6c4db883d07224c5420c8a9f0f264d044f2483d84a20cfc4db83091f12110c2238419094627d438f91470e8e0dd43e192f515de172441e84e30b212bbe5d793b1102527d64fa8a5f081e299668c8d7119d1297e5f18d1d19ce22bc69349f595322a947a093568aaf09e476e82672c8e072c06a8557262a106422394ad09462a7c4f287938f26389452f8a65081627d2532ce19115e365a52fcaff115e2b2a4f2c9e5081a103c7108c1d1b2a22bc70b49e58bf2297c5648afd161227945324a5f88122bcc52f8ac30fae2bba2abc6b912a514965218ae708da2b8a283c07b01ca038c11683a9185e4d9c25682fd12d618ec02d837f04d657642ab852511fa0cfc283884383fe0b74445450780f6039407180d900ce18ec1799385094604fc0c0959d0c92110c750942d0832141c7648e691eea022442148fdac8e235e16e831701e9149613595d901ca12b417e805b00f6155c071822d07524d9c61784af0dd65674324837f027650b40cb81a301ea10f416e841901c6039407a812f0276060407d80d900ce3b2429288430112227c1854843908623f40af96d711ae439c88648fd91fa44042e490fe91fb3e24af680351c563bc246bc2350b92435a421c84302be46e42e491b68a4b338c5aa8d03191633fa256c22d07524d9cace864900b60a9c17b92e511ae4f3c13c8339064e0ae419b826701aa3d5c22192bf04f2099c0e5825100b601f401481b502fa0ea47c08397083223f429294ad085212b42bb81f291fb3e24a9783851de21da438888fd241247849c690d0895b3e2425691b9222e46048dd9191217e46cc8db89f1aa6a5c4ca7844ad86ea1f0c3e492f5106612b42c889f1223e475c8ed9535233512b67b084ad10853e0613380d526da13dc74e89529c5708d42e4920891af08b407280e305ee0ea419c8327058a0cdc5f38f7b088638acb0883e2916f3e247b08843011e235c45b91b69087210c8634f61ade2462a7a6c01d114e027c1f18f7a9e7f0aec4eb4eff803a3cfc07a4e6996aa33fc681846d15f138ae07a8be70886383445348d7908622dc2e491b8916f3bfca3648438b924322368cef9070a54bc3b3876f26fa1ce405490fb0512438a1c2cef9041908b61838339070a08b407180e500f609ac3858307060a016c4ec82c5057223442a483e317ce39a441386d1078e595a368cbe71e99152618283070572234419b82c513b22f9c2238a6911d23c3c44f896e845b0e141d4822d060e0c1402d827905723a8c22982670396) (ReplayFast.packedGroup 6 0x9561b28f5d05520abc9144199904e237a026c3e907c6123c3ea4025809a27640268307058a01341838199060a0a9c167802504aa3a8c04282770ae6374c30b844709460fc42e48f0884ab0094042804d060e0ce413580e501c656fcaec8bb52e4a509407a86c709ee3a7465a4199809a266a07ecdb926ae35d2026c025010a0394071973b2b7e5ccc07e86610332013401f82c91e623a5417e404d804a5cec04280e301ca03f40cc86670cc217f413580670c3e184430c861b05fa2344026833f1e9250b41d084a3033604bc7908254809b021413588d101c65cecadf9733065226dc1d088e909460f8c47d8f2f03e638d42738679009a074c47a892a809b019c02642559aea4d5c7e58b9a843b4e141794199857a1a0c46b888081fb009404280e501c65cecadf973301fa066409d81970615066607e82fd004a021413580e501c65cecadf8443043a109c07b88d10652066210ec025010a09dcb9d95bf2e66087446f8f2b2d16309a10ec27707c6209c7528f03120a13e43cc42139b6212946d2419985ba03d418b817e81fb0b1419c80252e76021407282f7066e038c07e84431eee3dca07ec025010a56fcb9d80e505ee0cdc95f864901c6110c74c83e308320ae4193817f0da20e2c07a8083025e116c014808507c60edc1f484a31d3209ac19b94fd054e09dc06c80671dea084c10e854b04aa54bc1bb87cd0f9220cc0cc941316ea34cc7258d7b01fa0d1c88885e322f506663dc87bd0ef21ecc120819884ab0a9c12a829923624bb48c090bf22de0da4028885c8533257c8818809248909568c892231012438a10ec6e9116e54bc77842139afe379460488af1bb106666378bcf19ae319a07ecc4f1a66392c11f877b05a503ce7f58dd0809b243c6e44025809a00944ee89d8809b03cc1838847004a013413c94b701e60bf4a348edd036a06649e780fd131506667528952814f4f3c053898a81e70094079819928d20c120ccc0f3009a3b740da817d004a0bdc31c846920261974bad8279007e06ec0e58e0d0b2e52dc19c833712ea3a747bd40f3809a05f40cc83930672159c07983051dba0b1422385cf14d2112c31f83371382209c787419f96f22dfa0ccc0f3054e013401283930d8a09e4a5b81b5033e0f640cc8edf045a103479c419f836a3a720ccc1992a5e471c8e791bf09c2430a0ccd1b3256e43f438a92bc81e703cc2b58705009a05f46844175997a2a12079c339009a09e40798edd004a0eac16282f714d20cdc10b81f104ca3dea0afc0cd12e9041671281051612103471041058812103c57940f3804a4cec012804d058a3b740da8279296e3a92053c03f033e0664298404d804a041417e9469053209ac13b80e301ca01e403d8175020a0c1c17e82550c76192406c8025014e1a643808f7f067a23ec2b485630d0e224c1c4813b0dce0754bb285d51eea03d49b184a301120b741f58e6925ba1c7c02696cb06ea1f0c3e487c70f9e20cc38e838d0c1216548f3404d8e3e013440995f928d65442053c0e301ca01e403d8175020a0c1c17e8255043a0a64135833f1086029c07988710e8e128c57c40f3820a0bf4183825501c6039403c807b02ea09dc10e833f111604fc0d1825301120b8442181810532192406c8025075610f479b8893095a175479983eb063a114c0af926d2365029e08282fd00f60c1c12a80e301ca01e40ba8277043a0cfc445825301120b8409f884303020a6432480d9004a0eac79b88930baa03cc4388f3307aa0fac18e8f1908a6057c39182130402402439b80a70eb7438c15591028e6f1cc439b87cf10660e3478a920a8427460410991ba8e4746e4303d2c7055649ca0afc15f0a925b2c1ba87c30f921f3c4198f1521b20e348824549a21e43a48644453a18a057c22991b4863b181c73440f38302128c0d18e690e3e4b741b38f1902be020440980f303ea5444101857f0f861d8429a8f5321550a6607180e500f201ec0ba8105060e0bf412a821d16c20a6210ec8d704390a66a16833e843b087418e82991a1904160128105060a51a42a44617a5a245848e79281183e21322a4c0e301ca01ec082826b0672185c03c85488dd322dc77c85c91de9185e08280e501c609dc01282c5075611dc24bcbe7104d087650c8c2e820b0bdc16280e501c6009419c83370dd211a40828f7b0dd2009431c807b043a5d6c09787230cba11a419c832704d60b140ba827728ea125c30b472380ce00444978fcb11891ba607180e502ea0bdc1938337126a1b460829611114d087619b833905ee0b1403d80e501c6009410e84692eb6106408286d11ef651d4b6983e9048a128c008892f129223fc3eb893e895b3cdc25646d184ee05d41358497004a08742348339064e0b1430bc639075619ac249421d866e0ce417b82c5057201ec03c80e501c60094368821d0d8e16d436e86cf0dae306c44985fb1e9a1ba210ec2f704d605d413b821d092f1b7436796e518350876368817501ca038c012821d11b20eac2b4856310ce085a10ec0f5013e125c10b83aa82eb038c0128401043a0c1c17e82550c7601ec07280e304ee09ac51181751efe0e2434382172cae574212ac06703fa07fc008892f118a3a8c4d697171f9505d603d807901ca038c511888b01ea0cfc0ba8fd7004d087619b821d060a0a9c071802500f601e4072826b064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc1a6831a86bf0d7c385431b81ea0c6c0904101887a04042194ac3a11e0aac83548518c56214250bca1715f22b0c5a54af9942e332c66649f593ea2b22080c101088d2bce0388eee94af2f8c52b840f17c92bbe6518c9b09562f6a09ccd6b0272382a561c46b08e22d0a118c2db04612a6e20083ff01a65c22538cb4700e230da532ca4505e528b685282332439288e11c823520b127d6204840f158527966f28de10812372a4eeca7118d2103c63549c9881a36522fcc5f9174e10345e0482f8b4220ba422c40f1089204e40982f2938b283c37886fb1c811fee06787fa93830bec13c45bf9bf216fc6fb49ad9ba6236a4cdd2d91b75253e83591eb046646424a4d051046a422a428c6f510a2284a4a0c0a1048924fe04782b2927708cc82e492f81be396a490c25305e5245eb3484569203072c71a41cf922e073a15dc2bb2b6123fe8dd908f0466482a47ed089240a08cc8d948f7a096476411b917a91df4f1401248df85f60092370ccf719ea103c54d42a18daa1b74370894e820f041c15048d9a96e4b943c948b785ea0092459d3a925ca0eaa452d42918a5228656784ab14b12266253931e90cb17bc2f44849861e14121e8c3d118c920f6382827702fa1dac268481383965c7c51147dd8afe12b23ebc0371c851e662bf8e428f0314643c095368f0f072c511442f885e4efa04cd1a122fe45b404c91a28e6f2edc5e2846b1795163e6c78d8b08e22dda031c0630b1e41f4953928d00625bbc6929545234d164e94890750472467a2c7c0630b2609b439b81450b1e374a39bc7051f164e8c2578cde8d1f09b4aec46158c2a18840f9445b8886116c3c345938b26018c323c7051f16174a2c9c0630b1e5c442b8458f80c60ed22c3c4e7145912b628d933d0419114e84282af205d081e92c919f05564a520c3c5190b1e0df2095c5791cc5018e13b80630256061c13680630256081c0a28f20840f09b413b8f212f020b445b4904e830f5e0483e412b84ee05f40c385650abe174442d812b00c6081c256827702fa15942af85d110b615dc2e7826d0b820f8c3cc85871079081e31c8671087610e41ef83c52c65061e03185cf0ba209b413b85c1040e148c3238d41030e19dc6e9967b089205144098593054e114c9e486050889191eb798676830f09b4aec85c1030d081e1038571ade6391a103d3d9030f1e64b8a857f116905eebaa817a825709dc0be812b0aca157c2e8885b0aee018c2e7827504da17041f18587079212bc11582070f320fa45b084bf067e061c31c84ad95ca391a103c61f0ce2110c31c95ab059904ae031827702565bcc9468677254e14641ba857127b231a453887c30a7a47ec20587cf071a4a62095c06329f2173c2e8826d04ee0fa45b084bf0256148c33b8d410886374c0a282d108560eec152893b10ca037c229412b80c609dc2e0812b12764f641dd97150f32037c2bf905a8257018c9ec85c10fb9018e031856b02563d8c723412b80c609b42b582750a960eb4aec82770b825c54b7c8d390776164c084851907220b440ba8eaf1b0a351420b869101be1e3a031c3e9097a21242b585cf0ba209d42e083e3114a081c7238b312b9250b403184ff0b822294124890107ba1a3c044833f054e3704095907521da467c06f836c82575b5c3eb859080c73a64a1685d10b9e159c2b5856107c61704452826d075a576413b817d03e623ec1e280630e6e04ac32182eb057e262a095c27702fa17442e785670ad615841d6826d2bb20f8c2e088a51d3207cc47d83c500c61cdc2c3857704ea50b40f8864707323aa45f38899025622842568d0e9143123c22985911166467a39bc4430e6e1164ad582ea840f15842b585670b9e174413b817d0b82131450481f3054e15dc6e08591040d212625e88a08b275c5469c85930a322122450c26d075a576445088b6918b14640d3489989fe0f2c2c188988e6f27fc22188990e6e07ca45bc5c12e2a0eec69c96cb2a6e1f1c38e9325116b45fc8ef823320b5228613683ad2bb215ac2e785d10b822282452c0531ea23e847698e649143350450487dd854e1f721cfd787073d22660f98a6311f5222ea5b8ad290e32784291965a90bb217480e4867886e0fa242ed0f5047242f2425cd071d99210e20280d3283d20f625793ba90275c5469c952f0a3240fc8b691a1006234c49a147ddae2a34e43cc952f0faf15fc8bf4799ae2a164469c44df8b92137a2a2c45103e50e7eafb839f275a151417847938b7a035413347878886111c22c96c28ef736f46dc474780e22b9a39bc45911f518263048bc28c8f048427386468e47245c1764005800a23da374c5130a324ab2373c5230ad91b46aec83ac8d0738fc2378e2e8cf70edc71946179d6e4f1a092c12b024918262058baa8a63202c9c044e1897a111a256c1b1187e11c4594448fa56246b415782ab22ae56449324489887253aa229d03f210a0aac1579069113240ba222d35b235d0fc628589b28743507c00b878687274b94af2975a86ef12a457e43658e0a12ba0a2c2d10452576411581452f110c7683f86a121050c5e08182a285a7142c1ff42c9898627142224299888612242234025804a0d3c17e83050c3e00941a7830505920364012834f05fa0a9c14c42c98dc20d44042867b04f10a66029952f05321474794429980a654bc7488d591df5) (ReplayFast.packedGroup 6 0xd41b686052dcd130601e83750f861f343e7873b2686551c877446784e6009407282770ae601ec36086c50292038c2a580670d3207ac29d85230cee0424b9e8f630b1e276ca0987b90ef2090423393cd09820ce409d8af50c7a3be471586e511f1119e2c781eb04ee5cf4a0987bb106e1bf4084869908ce118420285991fba0ce42e6843715ea18f477c8e2b0dcb5a8438f453b8d3209dc36086c508ee03642b68e350a76119c95390f3251a146401b96e72465119e08487f108ce0f544a046bb8a422efa2eec07b112623ec62944938c2238d21e5d5e905da17bc0f9434d8a6a180ca15414982920f8a0e6c3fd0cbe199447d41498dca3a6435d8079003e17741a680e501c609dc0e683cb0d8a3f441ee80f5003a124c0a44503aa5e3702270c35d0049124e13b86c508ee2d84413852312ca4fdc16093d30e450f2e0e686e51d32007c35d942d0bba0d3407280e30ad2158c249801d0796027c1fe88a709c21ae4534891d141a009474b449381ca1b9474c86bb00f2007c03d85dd01c64dd43ea802703822f9a0e6c6e51d321aec03c801f00f6124c0e6401f8a06007c1ee46bb84ee3152249c5690ac634b20e6d4690dca3a641f4942d0bba0d3407280e304ee1b147e880f50d7610d422e827708ee1b141ee801d09c2106404480e501c63f4407a8a0b04d65cbc13980250e160a942498e25039a0c243fe871f04aa23e45fb837d0afe27b23fec2770362297c23887fd16a22d8c4578b149b83202494946bb84ee1b14360834d08c21aec29184429b0f2784b2045dd869a0394071834b004a17741a5802500a60d3c7838ed51b0e54bc371955a8bbb014c153952f1e0d0d36139826b071200941a682a701b20b2c15f83e9086e177262ad5bf1e1a0f722eeca0b1b822024a9783750f861f3c3fa8c5522e645d48b885dd22d531568d291a712ba4682404d19f21da20249154931931a43e21a6c0e501c621c41a6813b03460fa21a6c34f069a540c02994951f4a3c1c4988f6e90e310ec1f446e581c609dc20294750a7216d4438807b00f238dc37285232c821b7406c8c55004e00441f48e292b8e5c5a62ac02307f92fde77c8c548dcb038c202807b01ca01e437282771e161b045fb4e3784e600924bcc979285121c647780e3080a09dc438857283d707ac6c581e3173507ae0f58e4e9c5f1efca094e2ba47244d499c922a9c534a9c8d3928d21e648cc28c95169c4b4aa494691a72672454a710ce932eea16e42c085b51c3715a43af4e19855a55aa06bc05501ad385e1a383431a653836171822a9c0737140618cb69bf732ec1088d3e9b93373c69d966f1ac136f6213892497c333d45f08ce11f7233ca2a0c5412dd9369e6bf8c091bb21fe46f24d9b9bda57146614b89a1a6408410590c296cb5a0c5c4813d16c91a1e34397649b2f3bdc74287e11e51364e75194e3074d21f6023887c9b1f496494a919f055633f26c3ced51e0e4ce47d24d71854e0cfa1e0c091078126f62bf89bc9adf38d461348e191c24a1c8ed82a922cd282e50593769a6307f403280269a1f51344764d0d9b4e596a4f4d0570c4622147f6496384c6258a4dec5172a3922c64de89e8818353a430c870111621b7450380c09a0f148c4f04cd184ee3342675c4c3020123ae475974e99c7346c1338793299d24fe28c893e99a71474ac34cd1a6f6309a42fc66910bd125604f849512e1333628f933e99971d3c40094192c2a115a496c691125929963488a6503c22b2255bc62d156d32f625484ab1925211e1c486d08b0f161c13a8847060d32d613a830697fb174447d4a658d2224b45bf49cd80e21332488c9cd17f9204e31589108c87341c2104587858a09d401283b5075a15ac2b385d10b9e09d4182834f13fe1a3c012826d088605f415c88d11026299414c8433002e190c19b8443088e0ce422d94c51e1e29a42c348139ee2204a645c01d0856394231ed4690c7929961a7812114d204fc53249f5948a20324e4c9f52bae103c4e44af99c6e2ee422b8e28925b07a4496480d95f2203261eca6d187a102c61f4c69832e04b2632c00b002e2f0a58bcfef162d2bfe94a82ab24b111ae23581b085430a8457f8f1298a72504bad4c2b86660cdc1834c218d0235ba0f3c1e728220382590cb2129862c9249ec93d15cd11ae552846b154128762618a1d1cb1307e4ca83ac983b00941da498d931a54da5d6c6d7093d216e31786750ac6216a501c7870a09247e04780912491190648f8bac8b3b1b2c2ce43978c820e5a217c4b7085d27a60be8277140525160be827713d124660be8277128922a611b88a88bc700ec2f1465983fa19623bac2ad12311326264877498370ce473943f989520fe24cbc1dd132d300e75695f68b3b1b5c70d459b8b3616743b04be3935e2f0e1ca8afc9283070c0e5894090f3003443c4123824e048c0134bb78f0e0bba5dad6a915810a8636682a0931b00dc72943b1931a0ec25d7c3ab076a016c9e7421b84360ed25d6d6791c150e5e1cb846097574db49e38266974f09841794b79a032405c157902696d3301c601846d16312a6e20195d915352d2e28592f89687106445746b9948a1ae2499c01112652ca60ce81970715087e97a877310a648ec10f91e095ff17d423042df85be0c640904afd8ff6101257cc34d053926be01387fb135d27d64fa8aca8637)) (q (ReplayFast.packedGroup 6 0x2972105c7871ee20bc2039d185247a082c8f18221249601cc91742218532417c86e85212a6e5e443e6420b8416026492582352dae48f2105d05f0466011c105924b245e0d04927866904410d0606c8ccc844300bc02380d9046601d4392877304ee4d742938221059e0c0c1539686841708cc017804701b214b428a820b00ea0a9c392872d0ee620fca558559059e1924181922e853338dc917407384ee14fc9ae924f0132417c13593bb059e0b6c912918505321d9c9be865100e644da15dc0630ae50a6628f802f041a21341559137244a0d7415d4073a30a437401a82c506ba01cc8f182bb060e48943248299249625944af924e85330d7416283070c92138482f924d230a08e477587690e22137a039c4e120be461486e8035249a146c162835d046608243b787cb00e6492c29688a880e7138482f8965249e5d1c91e4039a33a00e401e92748073467401c928500e647d411a852d0a2a30a401c838f2509014606f8340807301cc8fa803920e6467411983d4807349d401c803f013201cc8fa919d1f0a54443e187cf00a2499c9419279279e15341c6934312ba009476e805500ae49ec1f5844924fe0d8c24a80f480a302641d49752807300e402890730132056e1d4808480a349d403991f5233a452ca778151250500e603991f524f201448ce914b007241cc119815b0ede1cac3c1928282b74674943851b02b500e68a583d3250e49e48ce851b04ee170401c807323ea49d41be87c30f9e15341c6927b07d616440da857705320f721e9c3d324e9056e0ad914a87a746748a5807323ea117c119907301320f4c943445f807214841be87cd0ee2056a1e9d19d229600e4290837d0f864bd4933835d21d60f4c13c407380e64a1c8ce92752a221f0c97a83d321d5030698e94f080e701cc94280c1071f172494340c1a4ce01cc942928721d64674914857f09c21a8c11c907280e743ac1c4907300e64a1c153919d27ca1dbc3e5838e80e70304039926681834a1c12890a3245101ce039919d250e146c060835d04f248a42e08f79264901ce0fe826b283e4a0c03980c1811e48a2039c0170086002c06c919d005e02a4399870f018201cc0f681511316452a1ead6d724e90f4e12894f1245100160028b1c871f0e3c28c9274871f54dc93a43138a32172479e42c9abee57644a542938cba09fe64585828433098432c41c78d5e1aa4262854483531be432a417984ee0214031416faa3651042ca41498b620e441d583ff2c42159c2b08a74820f09dc2c340fb83c611bc31595768183026427540a1983e0ed204cc099075223bc05080990752562c22f839d010600fc01482770ae61924a9985230a1a0e0cb9d80e501c60364152810701820df43e687c90e7620cc07d91af231e4454156950881f754bc12a954721620abc87c40c1a33e4a544af92588143026413589b88133038c13b81490352227c04c9469018202841c18f210cee35ba050c09903520284060c2f90049028603c807b0352026431d9469069e052444f80e501c6152c033827704320284060975113c23c2c338896b19fa474c40c86eb0e0e07acb3e835b0f721d3c3bc823f041e0bc4176812f0526054c08784471d420b24787896e8183052444f80e3035202842b482770c22187c71a8cfc814301e40a4889f00f6026407280e30352086401385630c760d3c15380c10cca0ff447d8a0301422edc1c4826302f2071a060c0c104d60e22060c1a90132052431d86710e0e07ac3758f0b00ce09dc17882ed025e030408788190a0e59f2060c0e503520264a34814913c25d444b580e3043201e403d889f088e110c4eb8ea11e1e25bcad540998292227c07281a901c6019c9d4838f054e0c4c27083d31e4201ec03c80990da62f9c4539667004e05bc0bb85cb018223a204ccf210ad2158c15386110dc60ff471a857701323bdc0298f8f1e0e3dbc0fb83670a420dd429a827f26e5026615386e30cca197c13b88fb013209cc0f580fb11f22064b3e94bd06aa1ee43a781530bca0aa492c92211c3e438207dc0fb18d2134a1e9c149113e06a4071827707a6148c3088e35184e06a4332863913b6052444f85dc87a706a4bad812f071e0a9c31e863909c2052444f854b00ce09dc50589e1117a1b1c38391d31032309c6c781eb2cfa01ec1aa865d0f7202243a7877902a6179412082af12610c4e06c84e106250e3e0a4889f0352038c2a5806709c20f4c6768569071e124c78543d389c2052444f81a901c6152c033834d071f09dc06c91d304e607acb3e83550f721de42818240869b239420241a981b209cc01281a906274a9c879928d0a3200dca9b87cd0e76551c91941a984ee11dc07186c1069a38d4b20846704e615cc03d86c502921c2c0848f1306260f4c34b81a91fad0d362338273004a09ac13b857300f201ec360814901c6152c033850d0a4619dc29d86770a46143413b86c10d8a152c06c81eb0e160424b9e8f632a7e163c4ed865d2982504c37e80890f721eec3bc8837047e09040fb83d5080a16642e6838f0afe13048769289252a202401a96e701520da41a6438fa45a436c915838f26850f56b9783d502423f5c9ca453b84ee1b7436381eb02125cf47b1953f0b1e2894a0980270f721ed404487790f1208fc120853b1b3609dc48a8471103114ee13b80d9098243b494a9293122a) (q (ReplayFast.packedGroup 6 0x8243b787cb06f10c561a8834b013209e20dfc34f037d095e02981b300a25b5c77b823329fe026473f405180a606cc29080931dee09dc12b8eb91ece023c028898d1cfe54bc0c082a72809095e04981b32ae2014c1a782570afe3d2ca9782ab1ea21f047b5425780a617040d9803d1c8506fe1628eb0836706cc0298e91006e0d441a5809904f217040fd41b380a63a4449780371df606ccaa3851d1cf906ce1a78f290f823c1a049c053069e2fdc04987c1036653fc2e08fa10f323d42049c05317ee024c04c94ff0b8206fc0fdcefb0f323c8a0dfc05317ee06fc3cc8ecb26723daa0dfd01126723bb2049ca0b00a62fdc1a7834b012635040df8eb1060a0a9c15c86491b2e4d14a9785db1e0106fe0498d411d1607ec02940939d16014c0df809303f7540c153952f125d06fe031955c8127282c029834f1d620a9c15c8d97012654bc7914093adae3b0c7228e5b01263c020d9c099037d060e04c8c4b1436060c01b809901b21fdc22f8b0707d601ea0c1c099143603648d58c4b006e1aec91a414dabb23cb202cc0591e6200049e740ed8312428205ec277166d01161b385db005a03b40fd860b049e4c6cb758783029a05443e186ed26fa01143288e1902c61eea049c5170bb600b43c1931b2dd61a7c34d87c30f9a1f143a48092815f00ec1b385db01da0dcc1bc89291de61a7c34d87c30f9207640c1937d1066194470c9509026a18cc31687ad0f5e1eac3d181b710620b6404585790ee9024e305824f03b24df470c81630ca2176c07681fb00760d9c43780af062a15fc3b080450f7614a44fb4045808a024c38640af8c5a0d1c09a80ed03f600ec1b387ad0f5e1eac3d1886d036e20c480280af017a14a42e1857904ae16aa0c3c1b3030d01a6051806900111eee4358875015d1e5e1d685728f170774ab9478788de093a03ec00100f91e0e66994cc8c1b5e1452d43738a2e18349f8837886d30da41b94769abb2507c1d74741ac121e2a399c11110551cb62d0825e8e57084411f472585ee1412391d3291c3e2614aa3470f811e2312372c2c111011b8e031827882931e5c0a446db801e322a369c63f2d3d0d0600c83408d9b00041d646c180020922357c05d10f51aa64968a648d470004700459d8db6167232ec0990109123e153848e87430e849dd44c98de213221a0c00b178505ee29e817a833f0d040cf44bb8cfe129424040e393f2038c03d92e30dae12ea2f2c3c31365004e00997648b9b0edc66b4495806a12b21d1c82d0ca90e7e0ec81db03ba28fa079cdbf094a36da03dc00101e623bc03d839f28d101ee1d1826b29fa000413b82732cca173447780f30892026406c8d770d461ed43c487bd03c60d0c04d8a1b189600dc3fb849500f64e44045808d011e1f0c0db87cf026a4d0c12c8ca88747000413b95bf184e016c1d184f71d391736000817184ee5b3a079c273004a03ca0b6d4130cb903ce00082772cca09cc6bb81e301e604dc613809900ce1aa459381ed0bca1d0435187b90e9e1e8c0ac85cd02a611b40878673097e05c49c2861102da0a8c1028dc88bcb09dcb3281e30bca03ca354c00104ee09cc6bb809900ce59940f180f3026e17743a085e58bca50643a787b90d47121c32ed4071bb917966128dd28bbb078cb9385e48b9b4eaca0c45cb8c3615a4339459189460f944924587971a29042078b8e8b0735f42078d7e8ab3156437e86f31c1d15666c686ef1b21143e5508d1315290db615792c484631a840b740438462010c8b24231a2424574b6b8239206e13848ac4043808645620adc7690e22143a021c36d22ce056c81b9121216e44ec28d823101be4e3ca8b80430e610db689d916704a2056c81b90a3216d08c60ad93a7206d010e97a8309011e056c81b802b0afe08cc1b69131054e14fc11880392bb2010c140915f06d2179a2a2cbfd1e6d14ee15383068a1f14542e492fd0d45056e890809902b6143c1f5915d0a4200f48af94b707120df461691308a1f4574ac5915f0a4200f41be87c30f9a1f1c3e7873b0e3a459c2879131071a459c8ae8521216e44ec293d325081a0392287d15d007a14841be87c325ea0e24128913b29e242da283c2372dad11a61cd846880bf346c3c9805f19c5140e3508ed686ef12ac1bb44df8e0a19c2260d69d04ea283a249cc2111e9119e77b8f071cca3ef43f04417a10a0aac834424b80025b420ffc93b23c1040e1da80019c6e0002072c0352a8d02ae85e96d721d901ee94d91f923421724287852d046a550cb1240018496026400090f521ee433c87685c9092501e62bf932f26490006081824b01ca038c03c807b0132036400084950982119a000c09b04ee0364000808901220234045808f1ea248d48ef8f4f00e648ac91b85130a5a0df405585c90836223c3e28417160e15dc2bd857900221c440ef83eb1746009c2aa80f5293e1bdc09782451a9e4d32081c24b01ca038c03c807b013203640ff84df0112009c0818e9f011e3d4226fc46709821254269d0f50b9243da260d2930b924a4224ac6e928dd119e7c4846721ea433c8768493912e42f2233d46f18964a448cf96db2455117e2e487e287ab07f408182e510c6009a1e9c1d92ca90e3e1e383e2868309dc79a424b84d6576404c83aa8087000c021824b04a24d82146c6d50d9a0a3470642998e0e0be43ed4221881e) (ReplayFast.packedGroup 6 0xacc3e1806b25ea179ca8c80e906120a04372913c903754bc391c043222a453401e83d504f654443e687c70e761c7476b86a10e4642c2361c6ab1ed90b6610888590d860b623aec5db007a50fa367c65f0cb220b2336c037006200f480c45378bb60ab4b75445388a640fa29ad3fd2831000e06f851b2a964cfc3b780032ac9121e770972d0ef5119e03881d90f721ef43a7873d036e39344dd4221a8aa1d720f7c46703de303c5e8822104ee297458d846f00e20784a0c874f0f7255cc44b422183de303c233822108de2c6a110c46717a230540f78c0f044229748858b1a8443305423381ef181e18ac3248bd11dca284c43a87bf0a6e121c58d41ef97fe119c0f78a5d182608845f98b1b08e2501c20787b9081630544368c0d0a6a2fac48d854b0cd914d61c89347039614d2336c1ef14ba304c1108bf308ce2c6c2058c0d0722501c3dc874f1f92019c1d945358c8a4c9a1b9c62d1f9204d410895f4844309d460a8c13044207be13b81ef0d9e3a0461841ef97a209dc6188e810dae119c58d8c1308e20dcc60a86f5000207bcba084a304e62fcc40d96fb0bfa1ada0f7c8290f7e501c5f981ef26f5119e60b8c13113a119c58d846d181e2ffc48685348a6f09cc5f945359c4230c2233cb1b0a6a29744538bff0002305c23386690769119e609889d114e223c5f98c3117fe4d5c60b890d0a6e303c31c972d1d2619b417e83390ad2119a29bcc13113a223c5f98c15090e1ee43a79357094614dc19648bf89da13bc70d48a7913a305460988bf081e229c52e48bf963622746098bff182e24342368c0f0b9630c4454c5812ee9119e251892508ce109c1cb868c914f229c5f58bff00022f441da826b2776384c5ef488f911e14d6609889d0a69229e4538c170c76227460a8c13121a30c42078bff14ba00045e8867704d60ed42b1965111525764b7c48a981961b1c71a85ef13c1229e6098b1b113a11b46078bff2e5a30c244ec89d181a305c2a88bfe913b09dc52e840b1825225e13a8bf29037078ca0987bd104a304c238840909ba248c2e38bff181a303c1c884271035223e1398a5c8a6b103c60a42238a6a088a404c0d9101202a243dc27702fa26d2080c43d099e0402337c66f11a618ec66f486f86ba0ae4513476d828a5c42371c1210d1a1b8a38cd69d0cb50a8627f82a089d31db42748718805f00bcb74471b897a36ca1bbc93706ee2c0c2538b0888631a3424e84310e3521ae3c487a929321cb215ec2bd0c3256a2431c32b0586306a42fc52308a215ba17fc27702fa0bfa186c25100420c3204dcb3916f611b42388da080d3026c034404581360112429c09b2b050e8e04d83a2815f026c057484381364d3241fc09b13bd20f604d96429063026c6e3475d81361d7239fc09b0e7d06de04d81b68e43026c390472f81361cba364c09b0d911ac604d88308d571ac43558120906f4aac8d482ab24c120be3ba8304905b148c26281f28e831d0442c4827866609e2404c08f012201ca3fed2db04c6085a3f1c6a112a11f7e83a96d7207d137e1c1863509bd1f6e7a38dda8f83048434586508f771cb49b494148f5b1be475d878a87ab26841ea804300730aa401c43d58556230a076d03501da4092023c04707a915160238544892f011c24b47ab808e2ca20e6c0470399071e02381c68433011c10c4783808e235a3bac04712c5029e02380a685bf011c16f4747808e217a3a2c04710790c5e02383168dc7011c79d46bb808e2f9a0cdc04703351ace0238f368d3f011c7b44659808e23ea328c04716f9155e02385568c6f011c31b460b808e1aca2e1c04713fd16ae0238a088a5b011c4ad4529808e196209dc0470275013e023804e89cf011c27344e5808e1392268c04709a1133e02384ce898b011c2624473808e11ca228c04708a1112e023844a8617011c185438b808e0e2a188c0470621085e023821683ab011c0ea41c1808e0702090c047024103d602380f48a0f263ca0280012e7513ee02387030d161142233d4ad084e5c8a22fd5d92e121b1a1bdc37b184d0e7e8659027046643621b9c1e503b2304a09cce09027235121b5d413280e381a09cc1391a050d460ee8b76869f291c5aa434b8c7252b218ac5e7117d0c0609b86ff08da58da12bd3511aad08de7be8b4a846b16c4a5b884283f71d1c63b41bf8d42010a0d9c5192aa6214a0c8c5191139047e3409432822316c40bd92d481df12a433f816503ba1ef43db87570f6620d44768191194e12149db80ef023d02562f283c32b3d01a61a4882e80a70dac04887de80a30e7cb558b16808f014402380531cf60d2c0128f9c80a7014c0348095006e044471b94ff0b8207ec4b48ef68223025402380531dee396c11a83471cfd025603480470696009472a40699e0e014447196d700a5011e029803100a23bdc1a7834b008e02543a28e911d163ad475e8e9b05565c0c74f8649139d011e03480d900a601447de8315008e095a034c05300a23ef418a80670366011e77b82370a5a011c018836703ee0d3c1a581bf1e463becaaa808f2a4a3a3427d898d0f9a1924034811106020b1476143159dee5e4c78e425780ce119a0dfc5071ded06ce1a8834b0dc5024e13b80630ad60212028c0530366148401e809300a206fc18a8d4104121dbc3e5825706f2014c3a28ebd2e8e39521a3c521007a)))) (q (q (ReplayFast.packedGroup 6 0x13ec49441d18e061ada0d9c37b133605f407984d709b213542518dbf095607bc0d98db504ea35d41ad87b90e9e0064bc09418836705cc2d889c7084e4f4424d86d50d960f3c0e8812307361a3475f844081e703cc6db84a704dd052664d83ef08622bbc6518bdb18f6113462e81b302920e5c64b444d84e629f42078275193d10c65b08c7a87df50b463d414984ee29f43fc93570816036c6368c85132e05246474397993609dc53e9357081631b464285b107860ffc1c88b30869f3fa466b41b3993e317464d8aef081e29f49ab96f3166210243608c84823702dc1348c388067209476687b30eae0764b6e816519ae052c1f781b6803306cc5ce8b9b02360e5ca5f834f16ee2e840f78b85102e50a43db88350f7a1d5c3da840f14861bbc3608b9700322dc434089792d0253d49ef86a50b8a00cc43f8631106100665cd81b3173a103c5218b8500025b445cd811b072e52fc1a78b77174207bc9ab88dd03662e742078a43102e2e143608109172e0004a1487b90f4609ac5a08b2f0b42597c5b384310da20062218cb9b02360e5ca5f834f16ee2e840f7935728521efc1a181b3173a1bbc5cc889d0cfe11343644019936e0a6c34a863b06120bc400c89e9042e16d44494397973606cc40b81b31e2e07b4065839687170e2c03e439781ce00045c242838c721fc208dc1b3173a2cbc08d8b9f0aa60d3c5bb833d03de0d445c28b9b08122e5414186c1172e0424b71411b82362e121a7c273050706cc78b411b82360cac5b841df852a275208dc33d0c32225c5cc833902360cd45bb411b96aa07bc5cd81df03662e7420794150f6a1ea408d949716cd046e08d826f867a07ba08dc33916aa501c3de87571f7e1ecc31d81b3173a237430c974f1226225c2a58217173210242cc86851e8e2584b6e885702364c2a0d9c27517360a0c13b8a4308162e542d884fd17362ddca03827714861bfc0d9840b172a4d5c3dc886d170a0d3c2fe8551173e09bca638b96869f2e140d98107035d06ce5cd8b85050609dc0d9810928a23aba137c8dd094609bca388427072e53ac218834f0c4a10f20d9cb85050623740d94283925e2e6c13b8a43170a0a0c2058b94886309bc3c294be85072ddc13b8a4317362e7ca0387b910da152c46e85610ace1c6424396b926ae10c42fe84a30505121e5cf8b9b165e152c5bb8109090e5d8c1828b671682018c03386de8e332e7c38184311d260422218cb9b16ee237438c93570c56128ca5f826f172e05cc218492f8ad62e12496c151006124a65ab84fc92472acc6a2840f1a8d246e2e49080922b11b467f490d86f61b1c4cd43df87be254a482c2110e8123ee1ad9413111d23be046808b036d19b62b08e1c81a71eccb6340198032020e3368eab208200ac85f4019803200040be802900fe16d42dc83fd09c2278203fc00102fa319403e4019805201fc04c80cb0106006402d8400810700a4041407f91de034c03f48efaea605f432e840091cb2fdc47248e9a6ce16d42dc83fc91cb3be485f8033222d238e6f093571b0516ce2d985af0b6239e4b394365936a0d9246bc09d013e03d2469c6110a160702462cdd3035d1f2e4cd92d51b65093e2f1824e8f0b1a349e846778de63b444b645f9abb25c84202440188022414202452780f62b4a169c3c505a5145628a8adc80fb01f404145159bbe378a0d7d1a7035e4a9428a923321e600d4953857f08364a320d7d28d035e170495390f3006e1e6491941af835e41f433b953325324a9c28c91a72a221f0c3e687c70f9e1cec38e85f904d20e248fd838d21e6149c91945f9835e41f404c827904a24a9c8798191246506be8d390f3251a06bc919450380ce0ed2080cba90bf10186030941f0b2e09440808417839254bc9159293271a43b2174c417207d04062cb8061283e04040e4d0bd22fe09448d694f10f0a1f2c1bc919e820314fc030822f028e507c0e581fd04c60404291826b04da07242b7866503821b3c97c80a1036a01344a941018b2e14fc030822f05ca0f5402c88c503fa070ca0f814705d2098c15382070406105cbae826904d609b4a8887c9100e140c08082a72eba043c3059675067e5d444db80511c5a0e1c038840f16422ee45e28c4308f104060808fbf16c20422080d675067e1b2c4db81008a07081ca8887c70e3a060409181a3011220dc4c6854921f2140c86d48c580c214fc11782e50b2e230eb6b8afe914f065c0ce80f48cb71be432d88750f7e5d5a44ecb77174222bc5cc4451a72e114244bc701140d223e37c86f31c8121660dc849c905b048418c84d09037383c2078e0a8f2b36dc5ff84a91b7d056e0ad96248e470afcac846e59e4e0c1a2f3cf1918450da61ff92f902f605043fd43478f2a0a22159cac9147e11c456641b38e0a3422074d76b27da1caa035c3e303dd00c68a6915700d640bc018911480d7445407485c922aa1704a97806b224e44d488a95110f8e1c743e187cf054e07d407485c922aa02640be85190b8215fc3918ed70a461a64a9993f7229e197c332854d06d245442ea865911260212035d1152a5e00f404c817d00d614fc1c48251226a06cc39191510dce0a0633286ce81d303a485841af811e06ba074d157006e390c2bf913480d7098cb924031a29a00c489a881b22ad00c68a6852100620d9c858913522ae023c1a393912a5e) (ReplayFast.packedGroup 6 0xdce50c93a281f71684a9c404986e656bc02480fa817b19fc37981e302ca12a434a87f907fe02f40c7407989561f4c35288910c0601e207dc6f306865de422b80fb0c561444ab1852b0bfe20e438887cf0ec213cc41d85a30d9111f616386ab067d10761ae8278882b122c73a8f0f1a410ffe34a96c708fa50c21f9cb7512f22dba1b1c36303e10cb62e2869b0d910b56051899284ff08a402e85f8834b1c2499b411b98064c5208bc7070c5d02d638380b4818f37e4571840f1bed01d600c809912a6266c1d494b700ce152c5398075124604d406394af0ad2046c08b8cc502b31cac3bb87890f3e0b6208dc019018e52bc09a899b12a605f45738a8503ca1cac3be875102b222a42924117881e330c05b88c6818f04d42f9862d1c0e2b9c66185a1120901d604c899b12a60ea4a5b8279071205f4a348075021213840d740758ad20be431d829905da14142f78900805b3264016814900ea11c459b4075966e32640638ca100ea045c0168149128e250cb578c4110960c7c626411780ea00b40a480c71942326462d8fb3166d00b60d28c5b005a0ccc5ec402d805a0b5408b81a518b6185464a8165018e328433f8c9909561bc453d85cd11061a942fe8299188a09fc17d8b371882046c41f427f834a316c01689dd05aa1c1c08b891905d62784ba88a2a834b045c0638ca1005a0b54a16861517b232540c2c5cd0839059e2db89e10b760ff2063c0c7005a246463c862513b9031e0638b36822f00b453940c79932052423881af06720cd4183402d805a059a05ec1171122399a016c0bd17b2326401680c72c1a3282063cc99005a02f45ec9357094e3254218802d06a60ce435840bd98f2246425f80330d4631aa019c1ed038a03140638123034900b605e8471029202f464c802d035e11b4646863929d200cc650416784e6316a081c63904fd00ce01984ab00eb31e4a168bd8806731ac9ab846d191a1b048e9942d069e0fa2016cc6b005a323464c94070f7a01d43608c8319320d4c0128343017a24644fc862502062f6465086692b9200cc64a4075923238848e9402d805a171c3dc874f06a6009405e83ff193211b41969357021e059c2518cda805b171c3dc874f0f6a02f409b8353004a078c1a180d9193211b419693572832043c01684a3009201d43948cdb0fda2f6420a818507e61c822e3d40719310ffe05e837302920bdc64c8c45280e11b4711437383c6245cab942d78c6a17ea005c00b002a08942eb409585ae2b7c13982d715be378413b8de51b7e360c23888e30b8e128c6ea87ab121e109c04a42d79bc20dcc2078de51b7e0b5c3d58c0a86e7378413a840f1bc90b5e13b8adf1bc211c437b83731bb63fc441188290e9e1efca038d8318de01c416b81af1f9233ec17a8d3e86e7378413b8adf0816372c2d89417078632ec1ff837f18de01c457983731baa51c469f409584ee02544f247ab866e19246f084710d6108d6aec82348ed709dc0be86630ed51e1601f807d0f56262a38cc4e125611c0e28d92d28db7229c4c546d584ee26fa368c68111e90fbe1f7854b2ef108de11b8e348d9718e430f870705f619c22fbc2db0bee1ff235bca2d11ed18be31786748d630c1c0d7407f807e01fa0eec5c105aa18540ee8c93081e29da0eec1dd066a077435885c105aa0cbca168bd70c2a327465e8c3f07c605941db8cd7102a1d64a538b348d630774a16840f14a62d8453f83e3076e335c40a8759065e29b42038a3683bb1ac45b081dc8d633fa4207942d0b820b5462c8bd70c2a324c34a8b6119391a56a1495ef19ad1856259945883bb50b41f183b714de294c0ee85c105aa0f0c30a8a768c4b12f44898c188c2b29bc5298a7f19ae38bc40a4613936a22321a7c4a304ee09cc1a78bd9017a316c1a184bd194250a43de935708da12cc6358c8d192a00cc309434f881212f437d8273257e036425184b30c2a184c312834f179a2c445148bd48c4b317c6489356869f09cc95f84b3094618945108c5709ba207c405834e8c4b12cc251940726ae1ef43d983e3076e335c599846d1911184e13986c1190e2f4c63f86130f7a17361f187b30b9918566378bcf18ce313c0b2944f2862501c3de87570f6623b404b8cd68c27321c4528bd28b972cec59986771655144e18281ae87a313dc1e844fd867e5c5445a83091109073e36281ce89f70eb456944f59ee22482272c8350d61136627f8a630cb1135e13b817d0c260ef224fc6930b11126e27a88be890f146c992444d8ad61972220c6fd111d10c630c8896885f218c5d8402f807a00ba1a8c1d906a1008e01186da8683005c1a0441b89f228721f7c46f199501e60fc8078879f144c20d439b82f215ca0e3c523038d0bae2e5885a851f0a3c175426f901a0b9c41641b387862a6a0b9d45915a504a619c80f3094604a41e185e5012a201436b85b9084e127ca9481b8825309dc251807b13ca12ac593812919b503ce0d984a301e609bc0b98bff04e635d45c2868b09ae135419c8ced2bfe046445d80671b6a0e5e213885884df05cc7308bfe82e706cc4e8837b019603cc251817307360f3c1cb86c70dae10bc137439789460dec07981b301960e6c4e8839687374be436b8d28872f07b40b9804f06f60f3c0918f4884df07b42728f64836703cc1bd84a3133606cc34585b128fe07441e6817d0c2a)) (q (ReplayFast.packedGroup 6 0x128c1f4801883fb25940d781cd0392002c291842f00a24f4c2fe854b03fa1bd4105865510ea1efc6f5809a841718a4176881283fb2c8c5d9829d17010736028800b065e4fda0e4c1a100a250b403a41c1836a06860d0805100161e5a0dac015001a01f20d0c051001614f437340e98c5a1eb2028c5d104ee05f42e784c5004219b4291896500c6014400583e30cb218a41e483a905a6019c2fe854b04da09d41f484a3034206d435481af038203a40cf81a90c1107063548281056623d40d48d7281d31aa407494690136232424981a91c7d03a607481490382102c5808d990cee389a0e0cd51199e36ac3c78e3e81d311c40d481fd1b2a34d40748cb0836b014435a83e883430c9c35a85aa80a300844b28063075209dc0be85d10b9e1314336800b0a46152c028826d04ea211c0d7827700ce17f408486a9036a18a418884612982189c21a82a7066e1644126405180422594136884704ea174413b817d0b9e131433686590c52018c033800b0bfa152c0d781a100a206d6084858f1ec657dc0d48e091a921b7c66341a18ba2173c262800b0a460cf419b8626827f04240d74021801625941cd400b80162594049401f8b6a4be2005c01f00162594139817d00424eec09f81a100ea00640c88a732e2a22d41dd937900e224fa0d0c6650cbe259417581738cb20f8a09fc965003e09cc19a83210cca148c32e856f03921144bc0804d896605ca00fc00b12ca09e404c801f035e06440f696d1037250b40738473018a006444f8151024600c200fc65f12ca53a4005827901320134b6880830ac6036401093bb12ca187c19f81af033600b409f921b07c63a6400f81cc827f25942918ec52e2e0dcc469404d801609e401093bb0cca148c2b7885f0cf204fc29e865f0a461f64355861f03420ca402641a1813225940e481af0cbe1aac33285fd067e4d2c3ca81a102a200c421c84611e4106865ba88f5172504fe291856f0a7a197c3ec86ab0cca217c00582790132036401093bb12ca17f4363861f039206bc026832926964afc09f88e50062054458f85cb033713f41dd413f87ce21e43ea404d92ca06bc04c81c90c3e14f432f866508a2530419f818115ca5c5445a83bb1c3e4de2010c9650cbe002c01085632ca257a42f788930c3e013413c813f2bb21b3209fc24b05e1013632f89652ca217bc02682f10376072c1908316809b197c4b283210741008630f865f12ca148c4c482f1027e17a433287d91059002e32f89650a460134010800b13120c3c1784021861a098c432400b809a158c0cd89650cbe002c0da807500420bb499086af04c64be4050402184d21994291865f04a200842b182bb033625942f782c111260c3441695f1093e003c00e96a3067e082c0d08218836b158c1f1819b84a2008432f866512ca148c367865904c60f2a026c25100422594177804d14320702026c96504d609440108523033606d4a998075296e01340e0c1670381066e291865f04a2008417785630576199413483a304c65e0c1c981c1098a005c346843303350f7e821909b2daa40820cdd7830ac65794357861f0db60cfc0cd843e87470bbc4b2865f04a200842b1826b0cca0ff40b3879312ea19640e583a317560eb21d1c65f08ca10d41ef42ef8a4619744c4856f04d614f43c984fa8577183c18681d4835306a4abc9572853b18ac3d6428194a22c242388b0e83fb05246408c37193a1c4c2d483490dda0e8a0c8d075203a40fca97803d0322420c0fe87cd0e761f0c3fa92f50f8e1464140905b021e1c742fe95472a364c942ca951903b61bbc18489d3058641a421c957d20f50a060188019023208be70f905a83fb0de480e41c98576420c2919075039241e4aa78e390f8617043e7856f131214f4827854d20ed07260c889d10cbe199432c861107fa163429e8539121906460c881c907d1064684183ad0a7a41d41f1901d03fa1a641bc87c70e3a146481f87df20b654bc0088191264a0a9c12885c127ee150414041fd86f21f1c38e85190b2a416a0e4c3e320ea407401b90830a320df43e187cf0a4640fcb6b801105761f6433281af0d9e14f429f843520ee413c4ae907a82df420c3f091fe80bb01740b7941f002e00549dd833506720cac278833d060e262c2b285691d82072468681991535072602e8339066a0c1c0b7941f067a262c00b93bb06563b043a3416f8672017419a84f109de07f40b78893060d05be0b7826b04da098c02e82e30c160fa44cd416f8672017419a82fc80bb018419c816f0392507c02e86da8393105c0e4816f09e20cac19c8e6f00c21014277853f0d5e098c1179321044a09f410385670a1a12f425a807501420ba497c83db0112069a117c6db2f05072619584f1067205bc737820704fa00dc030850d0d324f3441b82ef06fa123c3e48889106615fc0e492390fc648820b7c50d0a7e1a6401884a9053a08bc472826309e60f54173860b03920abc95890f924724aac0c4816e89e7105c254429d89520ce4112832b002e0a741ea841784a2105a254c847080b0ce419584f10a7e12a413b86af0d1e09b42e78405283e4eec00b82a308ae1c6c9e644a98ae61c0425493cd0ce112a619c857309521c04356851104d613ca288d2e51c7612ba279c3390ae6222c254c4f10e02507c9dd9023002e0cac151448b858a0c1a22bc06105dd) (q (ReplayFast.packedGroup 6 0x5962004c0e31bca00240008b8f00a635fc05e84bf03da3342029c2730013266c6ee8adb03d2038c6f284a3009a376425f8c09001235fc6d38695014650c433b857d0a2e102c99592ef077d00260718de515b612fc604804d1bb205946ee81e90de2128c1348cb900120d2405b805319ae5b1c1fc82210a1228ec28b85d901e2113c99587910845014e0f4881510161d64397881f031a3b340a58b8e8013038c6f28adb097e302406d80a501463774205804d1bb205940f48cb90692002476680530e421d4c5c78ddd009a3764ae5846d117237443658cf680a7377425f8c0901c6379456d81e90816028c05280db19720024766812f171e04dc09a95cb0296374469e8eb305f210dc0184009869201346ec84bf181205946ee80e31bca1bc425189e713d6207c410878910161c8441a8cd72d8e03c40048133171d0026029800929ea1f9443083bf0b4a0972071c4bd1b7501260f195730f7221b4400874f0f7e56bc0388048809b038c0268ddc81c72b6c1398d7f061e038c6f2437387862eb42f2430f95b62e3c05e8283928a0004094c9f903da000466840e384e635fc1418ddd128a4d5c165812901c633dc1878c0885072e3c6ee86d508da0a0c6e8430f971e1a2c25a800106020e5c6e8404d81b2013498840bd83c61bcc34c835306b61ef43ab8825181202f46d38ddd08423b3425594df1bc611b40c981ad1ba205441a581e707362b6a05ec1e30de60d6c3db88350f7a20946048ddd08423b346f1846d1ba202f46ec834b06e60c3c4cd839b80025b421b9c5272da22b4a187c30f03c61bcc34c835306b61ef43ab8c091b4e3774255943709664f6c6b1430f9bba078c379835b0f6e20d43de8825181210847668de308da374431c80bd1bb20f0ca5684271ced02f64128ecd0f661d5c0f1834302ca5b7405e814b01b606da126d01d217a433c99190f6830745b478f919e829b13c41f1824c813356542be944280f700042c596d10a090006135807b029a000471b8183013219cc187402180422c620c1c07b1c6e09ac0a683730002060c63043738ffe0004135814d278a38dc04c839b05a20e847c589b3078a0dca1d0c0010a26060cb79439b84d6053471b8001035e060c5724373813219cc000973308d20ff218bc5c919dd0c46003898c827350b44c88317066e09b413b831102710c5e2b58646827306bc09f82d1067a0ca4757813886230cf44c8833728a6154403e81af007e50b457a810907221e6cb10863d27fe0f52187c1830ae10bc620a84c285df2aac55284a515450bb652d8abf15be1a5456b42bb8f7e0cb2159c51f0e050a8ea5b827e841700740068688838f058c0db40eb9d660282048c473131501beafb82b91d45006e1a9835106aa1ef441287b910da060400d86ff26ae58347f884a300de0fbc6fe940b1be901be2518e112816385200dce071bee31dc70486fd0035007e29e83531362185c0de8013003209dc06c835306a20dac0fe80830f721ef48e9874f0eae23f41be87cd0e762024acc8b888027024400083b5001615a41d6853d06fe227c07381ed03de00640f196d104ee0fac97c801f1d8a0fc42018a9b0dba166436b89e106d61ee4400806f01d6004c6fb81371a2619f46a287250415004e9ab84a300263922075c1ef003209dc6fc8ee71c0e0c0419c8d0480df006465f809100023c6413b801903c60dac3da87890f7a1d5c3dc87790baa0ed4005854b01b203ac70384131bee215c3f987ef0fd604dc39d877110661f1403782410bba3aac0e3406f8c9201bc0a8939105463c5447f42a3831e064c0b0933481d700640f18091000209dc26d84d508da37e442b82a302a203ac7ad8193035a4e9c12e42a3ada2006406c82410e563aac6a182bb05e654bc14a8e8f1ad102466ba89d1012236e41bd82cb01960acc97c409184ee01d4b688d750032078c6dd94130f7a1d5c0488db906f603cc1658b3f1eca05443bd863903de23b4a568db6812309dc6ba801903c636eca0987bd0eae1ee43bc874f012209dc03a96d10a9600641358cb30ae60e0c630872b047e34dc1078db906f63c8431d82f30e4a3d9425c82a319da07bc195861d1b7d024613b807501210b2e07993568123002c06c909320424274844809107c251ba15dd01f2616421a159c8e90ef505be0b791ac853b3a0c670420b8032082c681428186f2215480e424d9e7e106a117d08320ea08bc80e424b97ae17b462c4245a7d6476a10cc73729ae1a0a105c11903dd07f6505800b1f11073616292f283930bf4b6882f28217259436b85cf0bf60c3420e40cd82164bc49a480cd0f05071e28d820c815f0ab405741c196d206ba0d0c45705d904362a0855681d315041d64051969e084459e402f805e0832010c3f31725002e00580990341002e0be81a100420144005852300ea590436281c707d10086028800b0a46008403a83e90ada4fdc25981cd064e1c2c228402183fa008400580510386256437340218a9617f400581c9039a2594291805127a607f4afb81af0322082c165803102a203a4010842f038201041228293075a0e6422c810c81d3230446a88f301d22332105c42f0c4e0cfc21481c313a907f64b28191035e014400581fd02a200c416593f683fb07340e4800b0a4610bc02885fd03fa2f1c5928bcb170650543db8835133e2ef44db8b730da2) (ReplayFast.packedGroup 6 0x56a417e863b009a10c430c8dd7065623b46b080f709464d447ee827b0d8e346c0e4404d800200ac139804b1eca301c5c692bf1afa504c3de87570372378445c8dd7009a36e2025c02b000209ac65b85a11eca008413992bf1afa504c3de87570f6a1bf46038b8d13c606e406c8cf506720b141938de11cbe4b5c6b0824312f220c42ef89cb01e202fc04b84a30096243a04bcd61180e278c9ee87332dc101b611982b080970dcc6dc402b80023d9401082730df6012cad4802b19c20a741398b7500023d945f88d7503725b440268d7b094e101c0aa875303a6202c75984190cf60f8a015c0011eca012c01095a9005607bc0368b61181501b60008f65280e1ef43d981b92da21a64026890f180a4d5c5b48eb308320f8c1db84ba809b12cc1b9402b804200040dc804b2b5209ac49996d1009a5834015802104e60bf431d80cb04ee0bcc46895d91536117c59f94750802005c048896507060662015c021280e1ef43ab827300023d9495f804b2b52013425596d10176045413583eb04f600ac5c286150d32501c3de87b30eae09cc06c8b8b14661a54b6e809707fd00ae25594070f7a1d5c3dc879d0e9e1bec06c8195294e187408c81ad02c200ac15882b5015207d428f87e10e621eec4ab8c3300da1c3205dd60d16a611b4678834b1d662d0c679404d8042501c3de87572b5209ac0268141017633ec1958cd882832e4c1958b6e81770c0420380bb08620cac6af40bb9aca36fc6ea86a71bb5013600081b9017633ec0268b928177058c01094070f6a1ea43de87b304e60bf416780011eca06e405d8ced16a6260c6798be1094e1a14242935108da0d1a05dd4070f7a1ecc00081b9009a2e1425e898307ca2e2c1db8898809b0084a0387bd0eae058c184827305fa529c1808407094603cc1b980f71b99012e000826b1eca5b44065802101b20a9c162832706724b5c025864905ee17e402694070f721ef43da87a30eae1e2405d8d3f197635944f78c0b172631bc6fd94e10b424d54718825b1baa02fc142834b10561f6a05dd4070f6a1e240a0890912162f745e78be917da168410893550d0221ac12d80bb017e0a1418a952321550506a0387b7106a1ed43d487890f721e8c37d80d9095605046558c471a5e1684108935526a6096c0d686bd289e2214493414181b25a044bc86810da218cc44895090e6a551a026c02100960bdc0008339064e0b1413586fb037224ccb6882731aea32bc7258d831a663554a0e85a10d02270c6bc975b073a05040208026809700840008339064e0ae413582731eca4afc0dc852f02da34044c380bd009a06cc5f88b75195e360c6bd8d811aaa0d242d084c90c56012a026c04d26ae128c1b9872682db23446e940bd84ee00842b9800110de26b2055c2770b7d01ee8d78239255d0086139800104d606e4b68802100f611cc3b4816f077602aa03dc021000201ec2c583ac80f7000405e807b02d9060e2c586cc827f467c1579294817b008400083b5004209ac1538847017904a68bf952f245502f600080d9030501ee5b08021000209dc19c807b017a04a4310821a82530cf409f801903de0464018898b06565a9ca4a8128827f02f409f4129800209ac3b4816f04f902f619e801903de0464018898b10f21a6400087010c3210c444a88bd13c219c419581af01423efcbc18f19136618d414f848f1a720f6c1748577119d01ee00c8d0300f61c0430c88bd122a06ba03dcaf5035d00860008933025209ac01088c504ee15cc000876d0ae1008603d8021017a00042c5816d81b2020c0b7819b015502f6000858b03190086380807b004209dc0048619117a2d9405e8b2d189e2b9433e8339187502f6000858b038d01ee010800104d601ec30c8701017a071c13b80d918c2598c36c40bda77619ba03dc021000224cc13581b92da209dc03d93bb045609fc27c89e5184a05b203dc07b0042385c000893304ee00240d781c103a62b9449594150dfa5c4407187bf07065c5405e832d1b9e18c469d418d81b20a9c0c1c24d02df000406c81fd02de06340c1407b80025b44bad4021800224cc13581b92da209dc31d850500f600847dd805d9312002c02e4021840a09ec282827700120084500829b2eb605b46f08b9319f6302c6c1892b1baa1becb3f416daeb6083c95f827700121bbc0b6878905020d6c3de88250506126465b80311f32024422f8dc4850709dc05e93571d9a0b2c48781b3164d02f613b8009081222b43638d111a0e02f2140cd7d17e22dd414e81d32c9905b695f8277103e1ed40b68d7d17e2074c7664021841e4afc13b800900420a0c6ba8d7d17e2360c6aa8d7703661bec14094691af6207c0e98ff08507083c13b80090dfa0d6c3da87a9061e0a041418d6117da336416483011ab90c3e13b8d6513ca4d446df81b31bb50a0e13b8009050235845f68cab08121eec6ad80b106990a063d4868129ca21ac5ee42218a320a020c1c0010fbe02ac001818282df000406c816e838f038cb8a851701b20eec0c6c8b51ab234e2078c345038d038eb88800b088a421205ec5b50b721572042c001010902961b38ee88147002c6084095a5620aac932404d9bce02545c9400980120fa402682731335014e00089f8809b01344cd800907d101366bf8b8f009a376414180bd1bca5d146048ddd0dfe0ce467b81191a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x457140e980022ae2073c00115b903660008a888197000454840c98002292a062c001149d02fe0008aba817b000455740bb80022962058c00114cd02ae0008a3481530004585409980022c3204bc001151d02460008a3e80e70004562406d80022b22029c001159901360008a608097000455e403380022b02015c00115f500860008ace803f0004576401b80022a8a009c001149100460008ac6800b05f4000c001285a0012000c001000a07b407380c90042004caec80c51eca22c4b6881b908e6048c13b835d03d659f41b587bd068600ac0208033096e02c400c8c2b0652474c08180ab132a04dc46d81b708da0042009c005000207b407380c51eca22c4b6881b908e6048c13b802106ba07acb3e836b0f7a0d0c02084eb006612dc25180b1003228940558329026e06dc51480119bfe05ac6b5400580420044162800504e6012c4b280130056006c1f4834f1d32110c64e84190495006e000800504e609dc00996d123a6032ca0d85e6802309cc009833f005600040dc80210096001413981df060e5b4417e8a1504ee286444982170b6a16141f191d2800b09cc00d801f000200440158273000a008400d82b9054e4afc025896500265b4406c8305009a14341d6826b0b1623444ce862900a654bc81d8d592031014e00080992119006e015804b004200040088273060e158c2b48005257e004c0dc96d104ee0eb419f826b0036077c48e85410a1601cc1f1806b2cfa33f41aa85dd0f7a06ac09b87570156529c6de8eb2809b008400096d104ee0c1c18282b9039d001695f802b00420004025854b04ee0eb4002826b0b164e9402695a9060a01bc04d8e2d0996285a026c02b009615a40108663000200141d6858b274a09ac95f80110a96004c13b801b0b3215041f1801902a2007c19f81c9052a09ec2858cfd2cfa0d5442b87b90f6a37bc662879d0f1201b47cc401f804209dc000826b00560eb400d854107c60064162801e803700ac0258001075a162c135801100422594009821714320cfc15c82c5003e0244221809713650016000826b0042012c4b2801100560eb4029801b009a4afc00996d100e602441c880050cc615a40e48443088e025c0a683f0800b09ac01081fd01b256a4182899d054e18a404c952f10fa00148884099800209dc47f88fd142e086404d8e2d06920d6437982ba812300041d6802112ca5b4413b881907c63a6422186b307ba025c00a8d93060901ce13580210096004c13b82b9060e0bf419f866b0ad20a5403982de809b0084000804b00265b4413b804d060e0bf433586630ad20bcc07f826b067e20b414a80738a82142c1f188188037014c015800100220084b68807301220a9c193801f060a267443786290dba00ac00083ad06fe00840fe92bf0096259406c8443088e1064251801b07c63a641db809901362e2447e952f1ab2461a04cc04b0a96004c13b844111f61ee43de8801104a1ecc04c8e330902589c33f8bee81332be426e83ed2911006e0008013037209dc78d806b1366042400d967c803f0004135804b00560eb495f80110042259400982770cc615a417b8443088e025c0a683e300d60fc422d967d01560d543dc801f0f4632fc236965f1a89025e01086630cd6259413b854502190246000807300960eb404180212da20c1c17e86630ad20bcc010804b12ca0004183866b05fa09ac95f801304ee036419f8309052a0b7c2a0850b07c601ac2ac845b19fa59f422380ab06aa007c251846d0f6a06543c488851b3501ce000826b00960eb429e802103fa020c4b2801303725b4413b80d9009a0c1c17e80910cd6198c2b482f3148a0cfc4168309052a150428583e300d603ac1d385591b7a33f4b3e8437032a247c442946f2481014e0c1802a809b0b14010404b80020ed4015401380260004026802106723ac431d826b2da2014c02595d905e60af47bf405380020134b688a1500422594343802a80270004026802106723ac431d96d10e020cac139826b04ee1ad430580530a723b0404b80730056211c1d682f30a8226c41f181bd148a1a7c0098c5119824e9204bc001010501ce19c8053000201340108eb10c76182c0fe826b06561a64b6880730056211c04b82f3021e39b204bc00106560ce40108eb104d601340298ec10c76182c29c86ad0d6a128c380827303725b4413b8847075a0bcc2a089b104f64bc41f1806b094206f40c98a450ea61a7c3d4801304ae3622039c00104ee0364b73809900e603a4015408782a24062029c6b5009a008419c8eb10c763dfa026c021067256a2025c001075e00ae13b80090056012c204837b04ee01345b089e4809b09dc1398d7712aa0dec00080531802583446588ad2da23acc1a58419115e370a025c02104ee09cc0158d772cca078ca0987b50f521e243de87570f721e746e2859f02e209ac7018cb718ea097c69d820f009627940268dcf010e0bdc05e408784ee599409b820f00020decb688171004209cc6bb895519ea56a431d82f300a609ec593849900da1772026c02100020decb68827712aa01bcad4805304ee33d4b328b2711720d2c6eb404b80020dec1358cb70372371413b9665067a0cac5938d6107a604dc6e7806f1d4609ec9789351010e375a015c0011eca00ac0108273257e35f4a0987b50f521ef43ab8c07171a09ac02582a70232) (ReplayFast.packedGroup 6 0x43b40059295014e4a3c1f484470d4201d414282a102720a9c4c540a78cba002c87683a925124a4c09f80a7027250b419b83a0827f467c01a800b062a4a540d587670ede4bd43e78739014e064491594f12a8e09442068389071a47da053c2a7027e029c01841ab909a4f9401882a7131d064601a87dd2455056e030808502b64a4c87681912455056e9489293233e312c0ad90ec8323467c94885c9090e210497a94f104a23c42052cc112ede02920b1c2af0061029603f838080c3420c0529085032241d481f8061140a5b5a052c1ab20b641d480e8ecf011e15fc0fc851906f21f5c994822f1eaa1f0c3e381db02c64bd438e818f29e216543a980b70b421bbca5087891062176c3968533014906ae83a9339207d018683a901d0356170448d800b00c214fc84286af267200c482d831d04a20814a0f832f0db50c764d394f083c30a9c73782e88357407483a878120b5054e038831d0356054c09a83351a95054e0388119063a06ac0f081530e961e243cf83351a960b641348cc88357060401985dd04fe06ac09a87b90f7a1d3c3ab8157294e13546a2431d83c201c418e803306aa17743dc87bd026a1d3c3ab861d1a890c760f0807108ba0a9c08c8699030200c4283846120fe0c742558641210a12242174461854e10ec190949505d111761538eb0885f04646a294a31ad5108611c9206806735d40198d8b129a01fc1f043fd850230620f6cce719c207b4205840f19ca01fc67443f381762fe4205840f17e22fd403f8bfa879329c40cd411180fe04420c8c96503210aee27782ba85e31c6485341878a3a061a057c517015d0b4e27883f2855b11bcaa64045855a011200fc81b003d07660ec95ea85a3137ca7c42bb89fe0b4a151c52308410a8628d93e509d2260214ac84506ed09be131826e844f089c102425d91b2094a0c1c5830305070697282a2834b34ac4be897f17ca212c66e419f8b9a220a0a2c5eb0d26070204dc5ad0529014631e86b88053018c04d800b088617441d485670b9e0a84217807f04da06d406b809b143e0b4413a800b027207c42898315028a106423582f107c6067c32c83c90052117415280f5200e59c40d2830907aa33e402883fc833f026c09c800b00fe09b4168827503e211ac17883e3076e128c20c838b02ba123412e819f1cba501c3de87b50f661e242418ba500262ccc5b5976b1689097604d83150ba20ea42b385cf054209b450f82d104ea002c09c81f108d60e2c24684190a260a940d2c63d07aa06c42388a5e8137018c1428315036a0ea409c803f04ea015c4c581f111560e2c193817e80ff01fc13684610b62174c375879b034a15441a085c100c60eac03e868f005206bc04d82bb1662285c6258a1b0fee02dc3cc87d70af209743c487b506ad118603f81a5183901fe232846100fe11ae005844688c301fc2a885b100c60c540da83a90272174400592d50b860664230946905e209d419c851313ea0f5457a44698b82428482287dd20c501fe03f85d107c901fe03f85b108ca174a03fc5b100fe018a232c00b020d118621783c507c5117e1f188d70921116613182048003000451742ef80020bba176c00105d9115e00085868527000428a4005800a0a4a085c0010215059e0028166822f001408b40b5800a02d2063c001018d1076000841c86c700041b14451800a13d2227c0050c491116002861283bb00040ee443180021f2a1b2c00506c910be002866c85a700141694423800a23a2210c00511a50da6002836886ef00041bb42a1800a0a820fdc00103f5107e00286e2883700044134237800a08da20bc0010c191056000850e882700044e04407800a248206bc00101ad10160028876814f0004053440180021aa21ffc00108d50ff60008c3c87f3000455b43f3800a106a1f8c00113910fbe000893c85d7001417543e7800a2f8a1f2c001175d0f860008bb487bb000452b43db80021b821e5c00113350efe0028afc875f00144d743a3800a1fea1d0c001153904060008100824b0014092439b800a3df21cbc00111410e1e002891c82eb00040ba438180020e021b9c0012f010dae00093c8820b000408243598002254a1a7c001153d0d360008ae8869700047a04347800214921a2c00513450cb60028636862b000476e430f80023b7a185c0011d5d0c060008a72859300046c242bd800a107a15dc001070d0a7e0028a18853b0004518429b800214b214ac00512f50a1600093ce850700144494281800a244a13fc0010ec509e6002875e84ef00141fe427380021a420b4c00102d105de002817684d7001438b425f800a163212dc0012a15095e002858084a70004569424d800a131a125c00115e1086e002830a83ab00140ea4219800a094a102c00104f107c600081f083fb000452641f580022a5a0f9c001155507b60008a9883d7000454a41e380022a820efc0011549074e0008a38804f001401341cf800229aa0e4c0011559071e0008a3c838300140f941bd80022a2a0dcc00114a906de0008a808367000454941ad80022a120cdc001151906560008ab483270004543418d800229420c1c001157d05f60008ade82e30004520416f80022ac20b0c00115a105560008a82829b000457b414180022c12091c001159504560008ae0821b0004559410380022b9a07bc00115d503c60008aa681d7)) (q (ReplayFast.packedGroup 6 0x9d4042830700c5003613a800d002a0ef200ec8f714461ada00ac5ad0b5e003413b959c801b173c0068093002a024c4b28934802b002c00680010ed60cb4554833e801b1c14267825f089a0004031866302e50006006801d000200540768108802b00740008015007a01fc07c8f20807b0dec00e800d05ee237c17d8705002a342c1d985d309ce026a00ec275001a0c1c382801505fa3d7c30d861105fe0ef2000c275003a07bc00c8015001a0004019803d06e607ec03f935704b6128c0388d0b1a520fbc19d95cd03a100f600a800d007a012c183403d80020034012806a803b00740068049054e09d401280010079012e38285d3266e21ec1bd401d803a1c1400a838906e501260248373003a09d400682fd002a0d92024c2750066060400e827f0f721d3c3828019002a3f2c09b85d302ae16bc2d6827919fd0076006801d04ea0c1c1538033060a00940c080190002170401e826d014a07e415c8327067209fc46887bd009601c40a4893918fa012463940a587d6029407b819126d21e2a052c071029230d43c5936911cd01ae153803c803b09b413a800d004a0c1c153801c807b170484d90212126410c2be8494803b000400e83732136408484987152085007600a807f076638146384015802a0034000803d003a10c41bd87d10eca271c0e580cf024a32d41ae82a0807b00344b280010222041c1bd4015802a173c006800100820074218837b02f61d940ed81c506d210ac13a830505220c1a00ec4650019005600689650745003613a800d00fe0004019834300c6019c09c806b257e005400c815b0dd2007450f83810df255cc01e8ded020627f405c84cd03ce04cc09882d4807b0c2c0d7401d8032018c09c92bf00ce00cc00e8347020614d4075401d8032018c09c92bf00ce00cc006807f003a501c20587b91bd21d3c2369418803b006400a806302724afc000806b001a01fc12d806700660d0c6f68df7026e17744e68d032ae6135c1c04015801a018c033807f027e096c2a5803302724afc2b583812ae61ee43bc82412a221f2441987c30f9e00f437c877f035e562c000806b0b820064084830b2a7e002c014946902064d0c34c8153253e061c94e400d810a0052000c00d000201fc0bc401586e60182006c0010b6200341de800104ea01fc6dc80f30ef603f2006c275000209b411a80330ba225940068337058a0ce478780a4801b00042d8807f060e0bf4165855f0cc6159498b841f001a005400e950f077d0296000807f04da08d42e8840112ca16c415c80a50cb20484053825f0bea10f2053c52f170e26741d29770814b09b42a586290cc614bc0b681aa8003000413a8337257e0dec08a80a7014a152c2b3856b0ac2207422586290592228cae98380814b038408a80a7018609d40008337014a009419c825b20aa07bc6f984ab1bd90386136811f07b20054a0f80e0823f09b4052828d0a8a038208ac37b014a0004163901301db21bc297868f28d1029e061827500020cdc0528025058a0b1c1368339064e0a9c1db80a681c30dec0528275004a1032053d2d7257e00cc0f78019068609fc3de87b50e7a1e24053804b0172119c03880e1026e11a40768dfd031206fa025c1ad009603ac09b83d281870dec13a8001066e4afc0528e570256152c2b5844b0a5e18a432280c3029200cc77195d2818704ac2e785d11cae0dec2b380a50ad614bc1a285770896191413686290002152c25182c504ea009496b833706720c9c2e092bf006607bc00c827f0f7a1ed43db87570f5220d409681150186047c07b830f2ba5047e3dc877906860a9c0388467048204dc2568dfd023e35a208ac115045a196c6f8412b89460dec0528001058a09d401292d704da0ce41938337054e0edc2e0803303de00641a1827f0f7a1ed43db87570fd21e243d48835014e04b409589f3022a37cc6b380b708ce25e431986d104863a1a096ccad19921a043198a111e8a1bcc143412b876e584c98640a78fd2312461a8c7107a63e642ad930c814b09d40318139257e0dec05380a481b7170409f80371c8635b2053c00102f2018c2b5854b054e019c12d838104ea0ce4b4e82c906ae04fc3dc952f0f6100060968179025a018c000821d025a09d495f80a584ea0b24136817504b6019c0ad80a507561be41aa87bd0fd200dc1db85c106fe1a3c9868a1b0fee045406d87990256390a000c21d025a152c2b3856b0ac220742178067014e096c1c0826d06ce00dc0f781750b9e002c2e8844b04ea282c314803306a20df437c8deb03521f0c3bf87b903ee085410887790002090415e952f0aee1802217c12d00c50876096813900c504b613a830705fa1c1431d86510cb20f64006801d043a04b4b1c837b04be0d966858364843b09d4183870505fa18ec32c83d9003a1944230842f095e1f049a5882d1cae087419f442f84ea0c1c38282fd0c7619642d782770b9e10ba230c27504da0a3423086590e0a0c1a230c26d07b20054a0f85b3077a4bca217c275060e0bf43828f5e881b1a3c1d9438b83e20e2a1d1c10701090e362e0813f0062390c8d6933925610e2643d85d285970c1c17e85650ed6592c17f42a18b9e198c4b282fd05e629143a2422f95aa2b620edc3a30ec9011e0f8804683570b2cae98e08832306b4ae28114806f00dc631413f80c2056c053d293233e) (q (ReplayFast.packedGroup 6 0x3e02d817f00fa06c4011815b00d2078c30a834b03a6113c0f981df05de0794280882310021d3ca0181af2832043c03385c3076a0eb42b18569050625943a3837f046e0e6c1e886b9001e1054357845080fb06c40ad86d7084616f42b482a3006a06aa034d7751d26126c12b405b80b605fc0ad81df00d20e44b9683ab075a07ac2a580670be6074a034c05b0046056c30a801b03be01a42538077a85a061a034c02300d24e2c1db805b0c920ffc0ad86150036077c03b881f10164c7c0fa832526ae07b203bc36f067a061a034c05b0046056c30a801b03e619fc17781e30c5619241ff81df0dea50b49ab818703da17340348269036d016e0ad817f0c92016c1c8972d075a0c0c003405b881e345c0e9840f221630fa01dc793006900de36e9646801b51a41524007800e003401b90f70062019c09f95110f9a1dc43e192f5109a54bc91b82f1054e23e4047805b06120c8410c8246800f019c09f800d2a221f343b880370062001c426952f054e00ec87a92af1e8648d4994830900b70c54440403b801a019c09f952f006e00c4a8887cd0ee221343e3871d0f92201c39d8521007606bc03a800b07d243e425192391dae4c949948e1f2a8e1bbc2e2840f107a046423a862b08f1001e033813f001a54443e3871d0b92121c2a5803700621f143888521035e436c0948f4f1f260c4c00384e30af215ec0c48555276e193432984e4801b42f4033813f006e00c48d6803b0a320df43e381af001a016c00591ab00ee45fa003c03b0a320df43e287eb0e221f3439d87492a4e2634003808d011604740a7814b0e7e1f9c2e483cf0756138c2bc837f0aaa0fdc238841080ef1c741fa405b806200ec8d6851906fa1f1c38e87c9100e1f3439d91af22fe4c9470f9547137a103c08c860508f1003601b91ad00fa019c09f81b5062a06640d780310a3200ec1be87c30fea1f2441991af045a469497b92f50f9a3c1402d8427001a093c03b918e801b06bc018851900760df43e192f500ee0b340068b5a80ef01dc8bf80afa9e20cbc10c4077844e5a6a006c0310296053c8d7803b0a320df43e6874900ee1f2441987c326fa4bd47828367059a463c4bb8049003614dc2ed8e19015e41942cd864f0c961a04006884280b746948d78f050062016c4eb842d059a463c68a85e316b106660d780310a3200ec1be87c30fea1f2441991af045a469497b844900b617544eb96eb0f0e463a02dc19900b610ca116d3f907ae11bca9d407d80ce04fc18a8037006200ec8d6851906fa1f0c3fa937d035e002c8d5807d086a46949fc822d231e5434144846f059e22cc18b916c845b0b04440822786124ca48bf407d806246b428c91a90e860c444b9405b88f60f048d14037835e019c09f803f044e146402c807d00b608bc8b691a106ea1f0c3e7895d045a469421c91af006e1e1415f8437231e226c8d4422f845a019ca97813e845b0a9c3c2422780ce04fc8d697950f0900060ab800083bb0774016421d86da456a07cc07101f1086e25f843e83a72d740e9840f01d9000600080dc84330944091417d9bc205f410ac40f00110696a0b8122800300040d2421380020a52102c00108b1060e000818283fb000411341fb8002097202ec00100b90026000800883f3000422b41f780020a4a063c001018d01d60008074805b000401641e7800223ea0edc0010881007e000801e83a3000420d41bf8002104a0d5c0011b0d06a600083f0832300041f0418780020f720bfc00107b505ee000835e820300040804179800227120bac00104250416000810482e700041c1416d80020d620adc001069d055e0008d1882a7000423b414d80020c020a0c0010d8904ee00089fa8273000471641338002094a098c001049504b6000856c825700042b9412380020812090c0010e15047e00081fc822b00045f2411180023372084c0011691041e0008bc6820700045e040fd8002053207cc001028103de000812281e3000407840b1800202c2079c00117f503b60008b5e81c300046d740dd8002348a06dc0011b51035e0008bb2819f00045b640c380022c8a05cc0011b4902a600080a88133000404c40978002025a059c0011a55029e0008bba814b000447840a38002354a04dc00112f9024e000897e80ff00045c0406b8002367a032c0011989018e0008bc8809700046d840498002347a01ec3790f8e1c743e6873b0f864bd428b8ecf1ab25464a8d859501ba528201ac001083900a600083ca804700041d0401580020d32006c0b70166534a000c00116c209d4000800d00fe111400a83b507ca019c01281b51d3a23942bb84ef09fe0e3406d82a70c4d005613a800d08ca09b400083e31d3200540f88063000200345b080290ad6158400a807f036a0c54a12800b0ba23a7406b897109b2110c01f821b02760864147817e802b50b4000400d82f2005400689aa802b005415c8035002a0bd40068001004651a41f483e316c23a6425f83b713320bb403880df1465008e00a800d045e008c45b800107d20f8c25f83c707f60d8c0e68ea300020104203863f0146125a011c015116e000417187d11a3601941e38023024a01046984035802a22dc01e82a70b824084821909b006a1f74830403d802a22dc00680012cf6374c322802307c600f453c85b1078e0e741d78125008100f615c8015801a) (ReplayFast.packedGroup 6 0x5c4433787a700ee08aa007c06101be134a002c02d000a003c084840f168d003e091800500e20d7400d4005800a048c065819b066a06cc02a8047001e055202ac4ab066606e2023c013000a032c0cd8051008e025c37d807502aa015426e88230e9e5144a0c80d880ab025c0aa807508da01a406c404782aa048c00280cb0a06003e1ae800c800b01f41e4807d00fe01f400780570c92019402380590aa6019c0098409032650b430a838f00aa0ddc02d83ed000218a4315971f000a0362007c07d00ca011c02c86f50aa60cf402a809d002611c420481930aea06f42538ff102ca0fb440f86bd0c56202c42780d9090a0edc007409d80fa01fe207805880fb019401a800680eb1024207819280cb32dc10a815480b700b403880cb2d5e0f2202cc09700e2042202bc1b300e22d3202ac1b900e22c4a028c1e903ca004a023c1ad00ca103c661402d986e00b40e7403f85ea06ba011c00b1416074413588a7025e003400580010302054c19e8329066639bc008807d0802081c13e834306ae263447787bc801b002c01f8023066e27840008329033a068c0cb81d1141600341358127087a099c29492f101120ba413e81a7040d008e006800b13c2008c01f856900a2048c19783350e0e02d445e8589008e262c0504051801a0eb400589e1007e158c02888bd2ec60e64380805509fe015c98a843707d205b202bc26900460e4c391826700fe0714092967480ab002c02889e10ac615a4141811b0726099c0e5842880a3003413483ad00162784011803f0ac615a49b68bab080623641a0863b12d6011c141805107d20f1c21b812503e20b5c7ac83b880a3014478d82d30da65ad2028c43d2c5e0682023c4ff14560f34675403f80a200fc006800b0672016c197833700820eb422d800d075a048c00589e10ac64db45d592f904ce23641a0804680a3002c01f800d065e048c020833713c2016c2b18569075a0f8c0288639073200140f8809d013e01fc1dc978280a34db45d58237052e0f9a01fc03f001600340008453035e24b400c403f801a002c1d6805b0002114c0d7892d02020e4435c400d80160ea403a800d007e014402d403fa85a141a006c00d007e15a400583a900ea02ac02c828500ae01540c5832f024607c41c5897508bd02ae15d94b7016a048a006c3150016016c03a83a90d72275c006409183f6048a03fc20b024501f626081db02f236aa03dc55306d501ce8c091b5237208c485f406d974e229a035c36b0291014e0309295235e01ecb6b404b865e0002019c2f1206a0abc8244027802611b407e40218012103ca1681608023009c010803300da0044010802708da103c035403380a606a40348182804300440138053030606a4034807308da004a008c02700a600440c1844f03210046013813b01564afc019891109ba207c40581a907e6012c207802100fa0042025c1a901560fcc013813b257e00cc48884dd103e202c02580b900fb335c1db807c80db103c03f4033804e06a40d28190804f060c0d480b300da0244013800116fe01c400382fd017636b4019972d1b3a04dc0ec874d0eaa22e430a8da28177014cb6083fc804f01b4048802700e22dfa013c007016606040f880250066014c30f971f071e0eb41ca8123004e035435d40b397f202aea16803280fb100c09140538352014c06d80e1032202ac07980b301b6185405c84a700fa2d8402540b380a6038406d819101ee07a40d481830122000403f847100e2001c182972d0c2a0ce4035817504e102ae02980db285a0642029c0ab081e014c059819103521854a1680110176129c03e8b61004102ce04880ab081e014c2a981a903060004009833706720e5c1f686290c5618b403980bd028e4c9a055c06d1b5602440d4818316fe442c6ce97630245026e091820503fa1dd40a2847c81274e34921409183ba3142047c337000100b6207802c809f013c1d3408da35a058c958407789da13dc29f85430a8e045c361405b859a0f5400040138032012405580770122016c009808d030a0632046c08d089e07e2046c11f00ee024437e80490156016c00980c52cb203bc5b0818c80ef01dc02d8013009202ac25380c880ef0c8403b408b863e000203ec67f033e4eda03bc1c7065e000402480ab066a063402d80130d0a047c2e687af11064d449cf93b702d217f414c80c480b7040430a8018809350b400c400f88320e44b2284630dba0dc2000c00f0001008e9d1800b2ea100060008b6100450006000815b0046016c07881e9016601dc03e87bd0c2a50b408a85cd009101f60f381ec80ef02cc0118077285a045203bc05b000207b40ad817f095601a40ab93568003056c0bf8321066a0ccc08880b3022a01dc0d88069000101de04d809300b6190c076405b801e0372003c00700c1006e0308015800e0212007c00f07c6008a007c05b0362006c383815b02fe008c007840f078a01dc40788110f461e3403e82eb05f22d746a68cd5002a0b6446c8ca480fb003c207815b00ee20443c6817f2ec65cb4652801501f6335203bc00f081e056c01183c31a3a0edc02d81b102fe006c1a9807d1a4e335c03b407d87fa153c251931e8037008ca16800f081e008c0bf815b0c2a347402d81b1089e349c03e81ec801f016c0d8817f0046056c227861503e6006c007870703da50b403ec185030d)))) (q (q (ReplayFast.packedGroup 6 0x3fb40119057063a188a018c00d002a451c11c902c8007000400e80152dae0ed4006801512ca2b0c02d800300c5007600e82a700be0054197812304a2015c018800b1d56282c106876725ea54bc01f4031802a00f4030401d802a000402f800d001200c400e864900ca002c174809504fa081c4d282210f9a1f2439d880700d60394207807108f101ae006923905564882032c06904060054755803910ba00b41be81230f86094497a8064803b0004034805904060054755812b00722174692837d0f864bd4035826906660072035c12b02460944032c065255900c602f80012dae00c40068871040d01a600a823900c1017e1ae806b0256017c17b809080bf0d74035812b0c92259401a8251000201d402f806880eb0034015871f04aa2384021831d0eba42ba02fc05f10ce58b2035c03504a2005403582a7058a0b1c96b82b3041a1d9c97a952f003e015a035c03500d2017c979835d00220024add87bd0f6600341f183b7285a259c0be8009067e26dc176840f180e335c6eb4069806a019ea5b813280cb53c491a40318062003492c4063801a181a02dc00d0eb5016600683d500163d0a029d22b29e24a4a028c00d118500c61548030807b005442e8239255a4e3491a403b84c614fcbc18393002f005c3a3401f802a012411c801e8047008c1198420804700544a4401d802a262c02b8a0507625764b3d8228801f5e5401c400d803a0afc0068eb1001a0b741ae8123003a003c006801d039a008c006801d057e0d7409182db0f2603fc2ce80150cd612bc4c585b7007615a476380a0807700341ae8123003a03fc2ce80230cd612bc13282db057e0b740b981f12ba1008e00a83b5001a0d7409182db004d003e13588a6801b007415f80ff002a00341b0832104d20ccc1618e6f09a213e427881ab00ae262c9b08a04801b007415f802325be1c8ca4a84f909e20cac007803b001a04b201dc015135200ea007c001002a0b44339800902fa014c302800f01cd008e0918011003a0afc00080ff021e09ec0288059001a008c0a98e6f04fe0cac3dc879d056a00cc090826e806700540308eab00ae00cc1dd9715007a22d202cc0510246007415f8173025639bcaf881670652212413081f10771014600a83b5003a0afc0288439262a17bcaf882c3063210ec24e80150652218c2fe80011f12048c12880111d56043c13d805f001205f437e805904c2098c1dc81d72c760d6a02cc0152e220824b6b8bcf18ce1d9c10f869480a300541da8015003a0afc000867300a60184091805104c2098c17282e7114e0164195817d0c0a01aa02cd2f1067e182c21e4051802a00eeb888056803b00740288965002a0ed4028835d003a0b041838051003a0b047588051003a0d7416d803b0cce048c4b288630582241c16f92f1067e086c1bd4051803a002c00a8057009b217401c801500c208e4956870f246900ce00a8d38803b014402682b900020d7400e812304a200ccb6b82330bee0164855912f063a448a02cc2af21b2487c38791e6803b01341ae80510572000401996d7047208cc02d8015003a4ce489640338246094400a803316f20de43e192f529e240ac157906680a3013402b835d0572000402882390466048c10e85f700b1016e145844280b3482c157912880a3005481882af211d0136028952f002a114c0468031055e0132028c0510002282c1c280558ece4bd401f405182c64a52026d0f90e1e48e2024d01f211a53c482e403fa1da4a4c057922a807300542c9402b855e00e2013c7930265007e961809321fd005603384e10035004e091804b004e048c00a8107003e001402b8013001200340164013866a018c3788013016e035c05282f9019e084409e86312cbe1d043d087a50d7e169c41a878d04b2012403c80c2804f048c00f8015005602a40138335013206bc02a803e805700ac02b401f803e00540028057009a04c405481f700e25cb4a2880a30a9604d40ac404d801200d431c800d0cea1c1c091401f802a041c0fc810128a200d40064015809a006408081f9003e1924002801500a2016402d942d0186587c5b0806280b7000417a812280b3015c06783030382084415391752a5e4812028c00500ae04e41c8972d1db65144a168615075a033c18184190a96030c053806704220ce411f806301a61df200ac04d020207e400f8649035e00541248138809b11c401a81ae807f0ccc058402b80e200d400d401f800a0d2402880570b4200fc20780131206048c2078553064a013405f8105003e05f4a3c972d005618ac1f68323042501361928471081e154c0328059009a5d04411886d0be21814045404d8956013419486a7042501660b0805b02190136194804c807f048c207801308e2001402b8903081201442d0834900b200fc0b781c9021a065430a833101d202fc252816b09925d0431483f92c8a207c20c8530807f103c009805908e200fa032c4710dee18ac42888530d3a0fb202cc40f002611c432480590002103c009847100ae154c00285a10dee0d2402880650c560ab4bbc885110a60fb408c811310e61a74401845508fe1784258842480cb103c009847100ae01440329741104621b42f88ec1066a0a72032cec109460fa4063405b81d65cb40b64059860606ba02bc1dd0299015617d964f0001011e1348004805b0054197870704d2) (q (ReplayFast.packedGroup 5 0x1f0c19f92f52b49005638f88e12d420952007c003010e42a2006c4e100020ae416282c7003a094400680032032412c1ef9049208e40f481489f1207500360068015001e428c0019187231a444c9f5917c802b000c8eb90a32311003e00191cf2336091488f400d800642a486590bb218e4fac8614003801e005c001800d002a007c005820714160ba4028827d00d635640388018803f015c00b80150099003e007800b0002007412880151d56282c106876725ea54bc00b805321d9003e02b8001002e003a00ec32f0245005e00b8001058a005496b82c7141608343b392f506ba048c1288057003a54bc00a80490466010a00ec01d003e005c00082f7058a0d7401d8122803f005c02d8000803b005c02b8001058a0b1c00a92d7056608343b392f506ba048c128952f003d005e153800d06ba048c00b801d039a0bf4331802300da0b840104023803a005c0e6866b0cc60a9c1ae82fd02460d8c010859704c208143ba831b05020172010c00300550076153801706ba048c12880570402080c006802113b20bf4330801d00da0b84011401d93b21984333861900390086153801706ba004402b81cd05fa30bc9b3863b08021b941aa87bd0eae043c1ae812304a2000c006803d05c201b419f967503de26dc0ae8925031d005e0108965002d008602b802f002a000c1da80211b7100be01889d90cc2199c30c82a7003b0d7417e861b003900ae3c9816c803b0d74091800d067e026cb2393930289005e1ae812304a200aa001c0151d56000c02b8017054e54bc01c800b1416015410640178006015c034801d001a00540008059021e005c0178251007e002c04a827d040e01ac0608220805f01a40008059002a07441d8898b283d005e00a80e3055600ca001c00300be06fc128805705ee0074153952f002a0b141638a0b005e1d9c97a8049003e08cc2b18043110e0e4c131801680bf000c153805baa5e005416282c7066e0c9c19c803525ae01041288a0b041a1d9c97a804900ae14bc00f8233008608940a9814104c20d740bd829b105e05dc34b4043802a07fc90494f121a1000e9798001003a0d7401a825100b62594331866b0ad2158c0158eb10006165c13082630eea229c0ea829f067d000e7588001006a094402d896500560034979801d0ac615a4331835d0c92000c100820300860bcc1be81c30376072c0a187cd0f920e1c133873b10660c342ea805f03460604100800d002a093404480ad0a92431478a839e80bf113c19f4023802a3fb401190570cae188a021c00d002a253c15588fe80570034015871f04aa238402182ab063a42ba02dc01d007f00541da403d802a) (ReplayFast.packedGroup 4 0x401a801500825504007c2db08862914032962e800714ec000c011000200fc4b280570a96017c13f87b900d21de401c804d041e01b4007810100e2000a007c0490086009c01780450055000e007815100b23bf40014001807e0c1402b82190022152c02f827f0f721de401c820f00da000410c801900ba028200cc06102860282009c05700260072002c0190009019e033800480270944009406f854e4c5a001c003222500d61288034800301bc000406d8f260012035c25103a101a612881bf000101960af800480c7000c04040619722001202fc2b900010176068800480b70b1400040598006445a02ac003233d014e00191aa80a3000c85e404d80060902024c0032235010e00191b2807b000c8d6403b800645fa01cc003047900ce00182b08063000c15b402f8006465a015c003230d00a600191c0804f000c8e840238006460a010c0032385007607c8102801b0d74006801d00420fa40144021897e00a200fc40f1719003600f801d001a23ac014400d801a0074001800902fa1bbc153833f06c60044091805705fa0d5c01387b90f7a083c13082db05c21de43ab823b01ea26dc20b815d121e529c0fc401f8a76003200ec35d1839006615388e50886033400a4017800601cc8dd401580060a9c040871f11c2095400a83790d32))) (q (ReplayFast.packedGroup 3 0x402b835d043200442a5808f04fe1ee43bc8039041e01b409940018002001c01e805500761c3c028400186ba0094000805b007e2594505810f0a9608640088083000606040cb81a30652067422e8c2b00ae0b3c2b18401002e0d541be87b90f861f1c3bc879d0ee61c7401c80310446083c036806f009e008401488690045000e01f80110002016c087896504fe1ee43ce803304f6000c33185630ad2003c36b82050216117421b8037080a35c2007c5690ac6198c0ea8217053e35c2001c48b000300fc0008041011e06044b2845d185601ac2b18569001e238438f80631c3e0952000c03f12ca000c96b85690ac6) (q (ReplayFast.packedGroup 2 0x4ac02b801b00f6014a003c04b000b0864001801b007a0144851803a80070034000835d0006550402b82190022152c002810f04e60d543dc87790f3a00e4019820f04f601b47518ad900cd0016001800d00ae00041ae802504320044005854b008209cc1aa87b90ef201341b98447097e0d8c0024003801a) (ReplayFast.packedGroup 1 0x180010012001402380030002001c02b8085005a0c84005817314160034009800f00e2014401d8d5900a9003e00f8170801b078422940098012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35215 : (runProg 6 (evenMask 217) (s35215,get4 s35215 0) p35215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h40 h76 h84 h86 h88 h94 h98 h104 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35215 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z6687 u108 108),(R u1 Z4 1)⟩,⟨Z878,(R (R Z4608 u38 38) u112 112),(R Z7342 u28 28),Z878⟩,⟨(R Z2025 u104 104),(R Z5149 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2969,(R Z5808 u38 38),Z2969,Z2969⟩⟩,⟨⟨(R Z190 u84 84),Z3876,(R Z6826 u28 28),(R Z190 u84 84)⟩,⟨Z1241,Z4799,(R (R Z7625 u108 108) u118 118),Z1241⟩,⟨Z2316,(R (R Z5288 u84 84) u112 112),Z2316,Z2316⟩,⟨(R u63 Z3128 63),(R Z6023 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4123 u84 84),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u65 Z441 65)⟩,⟨(R Z1443 u76 76),Z4896,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2535 113),(R Z5554 u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z6182 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z4414,(R (R (R Z7192 u82 82) u85 85) u98 98),Z671⟩,⟨Z1782,(R Z5009 u76 76),Z1782,Z1782⟩,⟨(R u49 Z2718 49),(R Z5715 u36 36),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3517,Z6440,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z6726 u70 70) u108 108),(R u65 Z30 65)⟩,⟨Z941,(R Z4694 u112 112),(R (R Z7411 u28 28) u85 85),Z941⟩,⟨(R Z2105 u42 42),Z5171,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3008 106),(R Z5834 u112 112),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z3959 u112 112),(R Z6879 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1285,Z4820,(R Z7661 u28 28),Z1285⟩,⟨Z2347,(R Z5311 u84 84),Z2347,Z2347⟩,⟨Z3194,(R (R Z6056 u28 28) u70 70),Z3194,Z3194⟩⟩,⟨⟨(R Z484 u42 42),Z4184,(R Z7052 u82 82),(R Z484 u42 42)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z4917 u76 76) u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2551 49),Z5579,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3342,(R (R Z6225 u82 82) u118 118),Z3342,Z3342⟩⟩,⟨⟨(R u94 Z713 94),Z4466,(R (R Z7229 u28 28) u82 82),(R u94 Z713 94)⟩,⟨Z1813,(R (R Z5028 u38 38) u76 76),Z1813,Z1813⟩,⟨(R u63 Z2815 63),Z5741,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3574,(R (R Z6486 u28 28) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z3810,(R (R Z6754 u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z4741 u36 36) u76 76),(R (R Z7449 u85 85) u98 98),(R (R Z996 u24 24) u28 28)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5232 u84 84),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3061 127),Z5872,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4050 u76 76),(R (R Z6908 u70 70) u82 82),(R u15 Z318 15)⟩,⟨(R u94 Z1321 94),(R Z4850 u38 38),(R Z7765 u98 98),(R u94 Z1321 94)⟩,⟨(R u106 Z2393 106),(R Z5476 u38 38),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3239 63),(R Z6100 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4238 u84 84) u112 112),Z7098,(R u79 Z551 79)⟩,⟨Z1553,(R (R Z4957 u38 38) u76 76),Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R Z5617 u38 38),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z6276 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z746 79),Z4530,(R Z7261 u82 82),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),(R (R Z5051 u76 76) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R Z5762 u36 36),Z2859,Z2859⟩,⟨Z3620,(R Z6560 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R (R Z6788 u85 85) u108 108),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),Z4762,(R Z7574 u28 28),(R u88 Z1161 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3101,Z5968,Z3101,Z3101⟩⟩,⟨⟨(R Z374 u24 24),(R Z4090 u76 76),(R (R Z6959 u28 28) u70 70),(R Z374 u24 24)⟩,⟨Z1375,(R Z4868 u38 38),Z1375,Z1375⟩,⟨(R u49 Z2510 49),(R Z5532 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6140,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4354 u112 112),(R (R Z7165 u108 108) u118 118),(R u15 Z620 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z4977 u76 76),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2679,(R (R Z5668 u36 36) u112 112),Z2679,Z2679⟩,⟨Z3464,(R (R Z6332 u85 85) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4574 u36 36) u112 112),(R (R Z7297 u85 85) u98 98),(R u15 Z763 15)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R Z5105 u36 36),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u49 Z2929 49),(R (R Z5785 u36 36) u112 112),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3666,Z6600,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,Z6700,(R u1 Z18 1)⟩,⟨(R Z887 u22 22),Z4626,(R (R Z7360 u98 98) u118 118),(R Z887 u22 22)⟩,⟨(R u40 Z2038 40),(R Z5154 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2986 u42 42),(R (R Z5812 u38 38) u112 112),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z194,Z3881,(R (R Z6843 u98 98) u108 108),Z194⟩,⟨Z1259,Z4807,(R (R Z7643 u28 28) u98 98),Z1259⟩,⟨Z2326,(R Z5298 u84 84),Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6028,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4149 u36 36),(R (R Z7028 u70 70) u108 108),(R u65 Z450 65)⟩,⟨Z1447,(R Z4900 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2539 113),(R Z5558 u38 38),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3299 127),(R (R Z6187 u28 28) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z689,Z4426,(R (R Z7199 u82 82) u85 85),Z689⟩,⟨(R Z1786 u36 36),(R (R Z5015 u36 36) u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z5720 u38 38),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3536,(R (R Z6454 u28 28) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z6731 u82 82),Z35⟩,⟨(R Z964 u84 84),(R Z4714 u112 112),(R Z7422 u85 85),(R Z964 u84 84)⟩,⟨(R u106 Z2112 106),(R Z5183 u112 112),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R Z5853 u112 112),Z3018,Z3018⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3990,(R (R Z6884 u70 70) u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1296,Z4824,(R (R Z7681 u28 28) u108 108),Z1296⟩,⟨Z2358,(R Z5433 u36 36),Z2358,Z2358⟩,⟨Z3209,(R Z6068 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z504 106),(R Z4198 u84 84),(R Z7058 u98 98),(R u106 Z504 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z4923 u76 76) u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2595 49),Z5584,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,(R Z6230 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),Z4490,(R (R Z7234 u28 28) u82 82),(R u15 Z727 15)⟩,⟨Z1854,(R Z5033 u76 76),Z1854,Z1854⟩,⟨(R u63 Z2826 63),(R Z5747 u112 112),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,(R Z6535 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R (R Z6762 u82 82) u118 118),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R Z4746 u76 76),(R Z7464 u85 85),(R Z1045 u22 22)⟩,⟨Z2189,(R (R Z5249 u38 38) u84 84),Z2189,Z2189⟩,⟨Z3071,Z5902,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),(R Z4066 u76 76),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u79 Z334 79)⟩,⟨Z1330,(R Z4855 u112 112),Z7775,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5480 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z6108,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4250 u84 84),(R Z7105 u118 118),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4963 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z5623 u38 38),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z6292,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),Z4542,(R (R Z7278 u82 82) u108 108),(R u79 Z750 79)⟩,⟨Z1905,(R Z5055 u76 76),Z1905,Z1905⟩,⟨(R u40 Z2871 40),(R Z5766 u36 36),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3637,(R Z6566 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z146,Z3855,(R Z6806 u28 28),Z146⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4767,(R Z7588 u98 98),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2241,(R (R (R Z5273 u36 36) u84 84) u112 112),Z2241,Z2241⟩,⟨Z3112,(R Z5991 u98 98),Z3112,Z3112⟩⟩,⟨⟨Z406,(R Z4104 u76 76),(R (R Z6969 u70 70) u118 118),Z406⟩,⟨Z1387,(R Z4873 u38 38),Z1387,Z1387⟩,⟨(R u49 Z2518 49),Z5539,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z6156,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4370,(R (R Z7173 u82 82) u85 85),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4985 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2687,(R Z5674 u38 38),Z2687,Z2687⟩,⟨Z3489,(R (R Z6344 u85 85) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z767 15),(R Z4578 u36 36),(R Z7320 u28 28),(R u15 Z767 15)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R Z5117 u36 36),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z5790 u38 38),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3686,Z6620,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R Z6710 u118 118),(R u65 Z22 65)⟩,⟨Z922,Z4676,(R Z7388 u108 108),Z922⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5160 u38 38),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u106 Z2994 106),(R Z5816 u38 38),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R Z6851 u108 108),(R u1 Z201 1)⟩,⟨Z1264,Z4811,(R (R Z7649 u28 28) u98 98),Z1264⟩,⟨Z2330,(R Z5302 u84 84),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z6034 u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z460,Z4166,(R Z7037 u82 82),Z460⟩,⟨(R Z1469 u30 30),(R (R Z4904 u76 76) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2543 49),Z5563,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z6196 u82 82) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z695 u30 30),Z4438,(R (R Z7217 u82 82) u98 98),(R Z695 u30 30)⟩,⟨Z1796,(R (R Z5019 u36 36) u76 76),Z1796,Z1796⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5724 u38 38),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3553,(R Z6460 u28 28),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z6738 u98 98),(R u1 Z39 1)⟩,⟨Z969,Z4726,(R (R Z7428 u28 28) u85 85),Z969⟩,⟨Z2121,Z5191,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z5860,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,Z4008,(R (R Z6889 u28 28) u70 70),Z300⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z4828 u36 36),(R (R Z7687 u28 28) u118 118),(R (R Z1309 u28 28) u30 30)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5460 u112 112),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u94 Z3216 94),(R Z6087 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4211 u84 84),Z7067,(R u15 Z513 15)⟩,⟨(R u94 Z1539 94),(R (R Z4931 u76 76) u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2608 49),(R Z5589 u38 38),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3372,(R Z6246 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),Z4506,(R (R Z7248 u82 82) u98 98),(R u15 Z735 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5043 u76 76) u112 112),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z2840 127),Z5751,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3596,(R Z6546 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R Z6769 u98 98),(R u1 Z104 1)⟩,⟨Z1129,(R Z4750 u76 76),(R Z7478 u85 85),Z1129⟩,⟨Z2198,(R (R Z5259 u38 38) u84 84),Z2198,Z2198⟩,⟨Z3085,Z5930,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z343 79),(R Z4074 u76 76),(R (R Z6922 u70 70) u98 98),(R u79 Z343 79)⟩,⟨Z1356,(R (R Z4859 u36 36) u38 38),(R (R Z7848 u108 108) u118 118),Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5505 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z6119,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z580,Z4322,(R Z7110 u28 28),Z580⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4968 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2660,(R Z5648 u112 112),Z2660,Z2660⟩,⟨Z3437,(R (R Z6302 u28 28) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4554 u36 36) u38 38),(R (R Z7286 u82 82) u108 108),(R u79 Z754 79)⟩,⟨Z1913,(R (R Z5064 u38 38) u84 84),Z1913,Z1913⟩,⟨(R u88 Z2903 88),(R Z5776 u36 36),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3644,Z6579,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z158,Z3862,(R Z6813 u108 108),Z158⟩,⟨(R u88 Z1218 88),(R (R Z4774 u36 36) u84 84),(R Z7594 u98 98),(R u88 Z1218 88)⟩,⟨Z2261,(R (R Z5277 u38 38) u84 84),Z2261,Z2261⟩,⟨(R Z3120 u108 108),Z6007,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4111 u76 76),(R (R Z6976 u28 28) u70 70),(R u1 Z421 1)⟩,⟨Z1392,Z4881,Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z5545 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z6164 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4390,(R Z7179 u82 82),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4993 u38 38) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2697 u84 84),Z5699,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3496,(R Z6404 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4590 u38 38),Z7329,(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1983 40),(R Z5138 u36 36),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2952 113),(R Z5794 u38 38),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3694,Z6660,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R (R Z6714 u70 70) u82 82),(R u65 Z26 65)⟩,⟨Z934,Z4686,Z7392,Z934⟩,⟨Z2083,(R Z5164 u38 38),Z2083,Z2083⟩,⟨(R u106 Z3003 106),Z5829,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z213 1),Z3923,(R Z6875 u108 108),(R u1 Z213 1)⟩,⟨Z1273,Z4815,(R (R Z7655 u28 28) u108 108),Z1273⟩,⟨Z2342,(R (R Z5307 u84 84) u112 112),Z2342,Z2342⟩,⟨Z3177,(R (R Z6042 u70 70) u85 85),Z3177,Z3177⟩⟩,⟨⟨Z471,(R Z4175 u112 112),(R Z7044 u82 82),Z471⟩,⟨(R u94 Z1480 94),(R (R Z4911 u36 36) u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2547 49),Z5574,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R (R Z6216 u82 82) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z704,(R Z4454 u112 112),(R Z7224 u82 82),Z704⟩,⟨Z1800,(R (R Z5024 u38 38) u76 76),Z1800,Z1800⟩,⟨Z2806,Z5730,Z2806,Z2806⟩,⟨Z3563,(R (R Z6476 u28 28) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R Z6748 u82 82),(R u1 Z43 1)⟩,⟨Z986,(R Z4737 u76 76),(R (R Z7433 u28 28) u85 85),Z986⟩,⟨(R u106 Z2172 106),(R Z5219 u84 84),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3050 127),Z5867,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4034 u112 112),(R (R Z6901 u70 70) u82 82),(R u15 Z309 15)⟩,⟨(R u94 Z1315 94),Z4833,(R Z7758 u98 98),(R u94 Z1315 94)⟩,⟨Z2382,(R Z5470 u36 36),Z2382,Z2382⟩,⟨(R u63 Z3233 63),(R (R Z6094 u70 70) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4219 u38 38) u84 84),(R (R Z7080 u85 85) u118 118),(R u15 Z524 15)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z4935 u76 76) u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2621 113),(R Z5611 u36 36),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R Z6256 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4518 u38 38),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u79 Z742 79)⟩,⟨Z1885,(R (R Z5047 u76 76) u112 112),Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R (R (R Z5757 u36 36) u38 38) u112 112),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,(R Z6555 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,Z6778,(R u65 Z117 65)⟩,⟨(R Z1150 u24 24),Z4757,(R (R Z7568 u28 28) u98 98),(R Z1150 u24 24)⟩,⟨Z2229,(R (R Z5264 u84 84) u112 112),Z2229,Z2229⟩,⟨(R Z3095 u28 28),Z5960,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z353,(R (R Z4082 u36 36) u76 76),(R Z6931 u70 70),Z353⟩,⟨(R Z1366 u28 28),(R (R Z4864 u36 36) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u40 Z2469 40),(R Z5522 u36 36),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3255 127),(R Z6130 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z590 u28 28),(R Z4334 u38 38),(R Z7117 u28 28),(R Z590 u28 28)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z4973 u76 76),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2671 u36 36),Z5660,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3458,(R (R Z6312 u85 85) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),(R Z4565 u36 36),(R Z7291 u82 82),(R u15 Z759 15)⟩,⟨Z1920,(R Z5070 u84 84),Z1920,Z1920⟩,⟨(R u49 Z2920 49),(R Z5780 u36 36),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3651,Z6592,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z174,Z3868,(R Z6821 u28 28),Z174⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4780 u84 84) u112 112),Z7604,(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z5282 u38 38) u84 84),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3124,Z6016,Z3124,Z3124⟩⟩,⟨⟨Z429,(R Z4118 u76 76),(R (R Z6981 u28 28) u70 70),Z429⟩,⟨Z1427,Z4892,Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R Z5549 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6172 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4404,(R (R Z7186 u82 82) u118 118),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5004 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R Z5711 u36 36),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3510,Z6420,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4602 u38 38),(R Z7334 u28 28),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,(R Z5144 u112 112),Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z5804 u38 38),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3703,(R Z6676 u108 108),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R Z6688 u108 108),(R u1 Z8 1)⟩,⟨Z879,(R Z4610 u38 38),(R Z7356 u98 98),Z879⟩,⟨(R Z2027 u104 104),(R Z5151 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2972,(R Z5809 u38 38),Z2972,Z2972⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R (R Z6827 u28 28) u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1242,(R Z4803 u36 36),(R Z7626 u108 108),Z1242⟩,⟨Z2317,(R Z5289 u84 84),Z2317,Z2317⟩,⟨(R u63 Z3136 63),(R Z6024 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4130,(R (R Z7000 u70 70) u98 98),(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z4897,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),(R (R Z5555 u38 38) u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z6184 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,Z4416,(R (R Z7193 u82 82) u85 85),Z676⟩,⟨Z1783,(R Z5010 u76 76),Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z5716 u36 36),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,(R Z6444 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z6728 u70 70),(R u65 Z31 65)⟩,⟨Z943,(R Z4696 u112 112),(R (R Z7413 u85 85) u98 98),Z943⟩,⟨(R Z2107 u42 42),(R Z5179 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),Z5835,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z249,(R Z3974 u76 76),(R Z6881 u118 118),Z249⟩,⟨Z1286,Z4821,(R (R Z7662 u28 28) u108 108),Z1286⟩,⟨Z2348,(R Z5312 u84 84),Z2348,Z2348⟩,⟨(R Z3199 u30 30),(R (R Z6062 u70 70) u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u106 Z492 106),Z4186,(R Z7053 u85 85),(R u106 Z492 106)⟩,⟨(R u94 Z1529 94),(R Z4918 u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2569 113),(R Z5581 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3345,(R (R Z6226 u82 82) u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u94 Z716 94),Z4470,(R (R Z7230 u28 28) u82 82),(R u94 Z716 94)⟩,⟨Z1814,(R Z5030 u76 76),Z1814,Z1814⟩,⟨(R u63 Z2820 63),(R Z5743 u112 112),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3575,(R (R Z6488 u28 28) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R (R Z6759 u82 82) u108 108),Z88⟩,⟨Z1037,(R (R Z4742 u38 38) u76 76),(R (R Z7450 u85 85) u98 98),Z1037⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5233 u84 84),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z5879 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u76 76),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u15 Z320 15)⟩,⟨Z1324,Z4851,(R (R Z7766 u98 98) u118 118),Z1324⟩,⟨(R Z2398 u112 112),(R (R Z5477 u38 38) u112 112),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3241 63),(R Z6102 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4241 u84 84),Z7101,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4960 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z5619 u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,Z6280,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z747 79),Z4534,(R (R Z7263 u82 82) u118 118),(R u79 Z747 79)⟩,⟨Z1899,(R (R Z5052 u76 76) u112 112),Z1899,Z1899⟩,⟨Z2860,(R Z5763 u36 36),Z2860,Z2860⟩,⟨Z3632,(R (R Z6562 u98 98) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R Z6789 u85 85),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),Z4763,(R Z7575 u28 28),(R u88 Z1162 88)⟩,⟨(R Z2237 u108 108),(R (R Z5269 u36 36) u84 84),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3106,Z5980,Z3106,Z3106⟩⟩,⟨⟨(R u88 Z385 88),(R Z4098 u76 76),(R (R Z6961 u70 70) u98 98),(R u88 Z385 88)⟩,⟨Z1376,(R Z4870 u38 38),Z1376,Z1376⟩,⟨(R u49 Z2514 49),(R Z5533 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z6147,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4358,(R Z7166 u108 108),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),(R Z4978 u76 76),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2681,(R Z5669 u36 36),Z2681,Z2681⟩,⟨Z3465,(R Z6336 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4575 u36 36) u112 112),(R Z7299 u85 85),(R u15 Z764 15)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z5111 u112 112),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R Z5786 u36 36),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3668,Z6608,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z6704 u118 118),(R u65 Z19 65)⟩,⟨Z888,(R Z4634 u112 112),(R Z7361 u98 98),Z888⟩,⟨(R u40 Z2039 40),(R Z5156 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2989 u42 42),(R (R Z5813 u38 38) u112 112),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R Z6845 u98 98),(R u1 Z195 1)⟩,⟨Z1260,Z4808,(R (R Z7646 u28 28) u98 98),Z1260⟩,⟨Z2327,(R (R Z5299 u84 84) u112 112),Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z6030 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4151 u36 36),(R Z7033 u70 70),(R u65 Z452 65)⟩,⟨Z1464,Z4901,Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z5560,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u112 112),(R (R Z6188 u28 28) u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4430 u36 36),(R (R (R Z7200 u82 82) u85 85) u118 118),(R Z692 u30 30)⟩,⟨(R Z1787 u36 36),(R (R Z5016 u36 36) u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,(R (R Z5721 u38 38) u112 112),Z2755,Z2755⟩,⟨Z3539,(R (R Z6455 u28 28) u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z6733 u85 85),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z4718 u112 112),(R (R (R Z7424 u28 28) u85 85) u98 98),(R Z965 u84 84)⟩,⟨(R u106 Z2113 106),Z5184,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),Z5855,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3994,(R Z6885 u70 70),(R (R Z271 u22 22) u38 38)⟩,⟨Z1297,Z4825,(R Z7684 u28 28),Z1297⟩,⟨Z2364,(R Z5444 u36 36),Z2364,Z2364⟩,⟨(R u94 Z3210 94),(R Z6078 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4202 u84 84),Z7062,(R u106 Z505 106)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z4926 u76 76) u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2597 49),Z5585,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z6231 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R (R Z7235 u28 28) u82 82),(R u15 Z731 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5034 u76 76),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2829,(R Z5748 u112 112),Z2829,Z2829⟩,⟨Z3591,(R Z6536 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R Z6763 u82 82),(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R (R Z4747 u76 76) u112 112),(R Z7465 u85 85),(R Z1046 u22 22)⟩,⟨Z2191,(R (R Z5254 u84 84) u112 112),Z2191,Z2191⟩,⟨Z3074,(R Z5914 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z335 79),(R Z4068 u76 76),(R (R Z6916 u70 70) u82 82),(R u79 Z335 79)⟩,⟨(R u94 Z1333 94),Z4856,(R Z7787 u108 108),(R u94 Z1333 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5495 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6110 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z569,(R Z4251 u84 84),Z7106,Z569⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4964 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z5624 u38 38),Z2647,Z2647⟩,⟨Z3432,(R Z6298 u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),Z4544,(R Z7282 u82 82),(R u79 Z751 79)⟩,⟨Z1907,(R Z5056 u76 76),Z1907,Z1907⟩,⟨(R u40 Z2873 40),(R Z5767 u36 36),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3639,(R Z6567 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z147,Z3858,(R Z6808 u98 98),Z147⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4769 u84 84),(R Z7591 u98 98),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2248,(R (R Z5274 u36 36) u84 84),Z2248,Z2248⟩,⟨Z3115,(R Z5992 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4106 u76 76) u112 112),(R Z6970 u70 70),(R u1 Z411 1)⟩,⟨Z1388,(R Z4874 u38 38),Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z5540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6160,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4378,(R Z7175 u82 82),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4986 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2690,(R (R Z5676 u38 38) u112 112),Z2690,Z2690⟩,⟨Z3491,(R Z6346 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z768 15),(R Z4579 u36 36),(R Z7322 u98 98),(R u15 Z768 15)⟩,⟨Z1977,(R Z5118 u38 38),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z5791 u38 38),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3690,(R Z6624 u118 118),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z6711 u118 118),(R u65 Z23 65)⟩,⟨Z923,(R Z4678 u112 112),(R Z7389 u108 108),Z923⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5161 u38 38) u112 112),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z2995,(R Z5824 u112 112),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z206 1),(R Z3899 u76 76),(R Z6858 u108 108),(R u1 Z206 1)⟩,⟨Z1265,Z4812,(R (R (R Z7650 u28 28) u98 98) u118 118),Z1265⟩,⟨Z2338,(R (R Z5303 u84 84) u112 112),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z6035 u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z462,Z4168,(R (R Z7038 u82 82) u85 85),Z462⟩,⟨(R Z1470 u30 30),(R Z4906 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2544 49),Z5564,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R Z6200 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z696 u30 30),Z4446,(R Z7218 u82 82),(R Z696 u30 30)⟩,⟨Z1797,(R (R Z5020 u36 36) u76 76),Z1797,Z1797⟩,⟨(R (R Z2777 u22 22) u38 38),Z5726,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3559,(R Z6464 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R Z6743 u108 108),(R u1 Z40 1)⟩,⟨Z973,Z4730,(R (R (R Z7429 u28 28) u85 85) u108 108),Z973⟩,⟨Z2135,(R (R Z5212 u36 36) u84 84),Z2135,Z2135⟩,⟨Z3042,Z5862,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z302 15),(R Z4012 u36 36),(R (R Z6891 u70 70) u98 98),(R u15 Z302 15)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4829 u38 38),(R (R Z7736 u98 98) u108 108),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2379 106),(R (R Z5464 u36 36) u38 38),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u94 Z3219 94),(R Z6088 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4214 u36 36) u84 84),(R Z7069 u85 85),(R u15 Z517 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z4932 u76 76) u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2609 49),(R Z5598 u36 36),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,(R Z6248 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z737 15),Z4508,(R (R (R Z7252 u82 82) u98 98) u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5044 u76 76),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2841 127),(R (R Z5753 u36 36) u38 38),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,(R Z6547 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z113,Z3829,(R Z6774 u108 108),Z113⟩,⟨Z1141,(R Z4751 u84 84),(R (R Z7479 u85 85) u108 108),Z1141⟩,⟨Z2211,(R Z5260 u84 84),Z2211,Z2211⟩,⟨Z3088,Z5942,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z344 79),(R Z4076 u76 76),(R (R Z6927 u70 70) u108 108),(R u79 Z344 79)⟩,⟨(R Z1362 u28 28),(R Z4860 u36 36),(R Z7852 u118 118),(R Z1362 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5507,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z6120,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4326,(R (R Z7113 u28 28) u108 108),(R Z586 u28 28)⟩,⟨Z1606,(R (R Z4969 u36 36) u76 76),Z1606,Z1606⟩,⟨Z2665,Z5650,Z2665,Z2665⟩,⟨Z3451,(R (R Z6304 u28 28) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4556 u36 36) u38 38),(R Z7287 u82 82),(R u79 Z755 79)⟩,⟨Z1917,(R Z5065 u84 84),Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z5777 u36 36),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3645,Z6580,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3863,Z6817,(R Z163 u36 36)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4775 u38 38) u84 84),(R (R Z7595 u98 98) u118 118),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5279 u38 38) u84 84),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3121 u108 108),Z6008,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4114 u76 76),(R (R (R Z6977 u28 28) u70 70) u108 108),(R u1 Z423 1)⟩,⟨Z1393,Z4882,Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R Z5546 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6167,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4398,(R Z7182 u82 82),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5000 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2698 u84 84),Z5700,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3498,(R Z6410 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z811,(R Z4591 u38 38),(R Z7330 u118 118),Z811⟩,⟨(R u40 Z1984 40),(R Z5139 u38 38),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2953 113),(R Z5795 u38 38),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3696,Z6664,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3747,(R Z6715 u70 70),(R u65 Z27 65)⟩,⟨Z936,Z4688,(R Z7395 u118 118),Z936⟩,⟨Z2095,Z5166,Z2095,Z2095⟩,⟨(R u106 Z3005 106),Z5830,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z218,Z3931,(R (R Z6876 u108 108) u118 118),Z218⟩,⟨Z1274,(R Z4816 u36 36),(R Z7657 u28 28),Z1274⟩,⟨Z2343,(R (R Z5308 u84 84) u112 112),Z2343,Z2343⟩,⟨Z3182,(R Z6050 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z476,(R Z4176 u112 112),(R (R Z7048 u82 82) u108 108),Z476⟩,⟨(R u94 Z1483 94),(R (R Z4912 u38 38) u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2548 49),Z5575,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,(R Z6220 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z707 94),Z4458,(R (R Z7225 u82 82) u118 118),(R u94 Z707 94)⟩,⟨Z1808,(R (R (R Z5025 u38 38) u76 76) u112 112),Z1808,Z1808⟩,⟨(R u63 Z2808 63),Z5731,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3564,(R Z6480 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R (R Z6749 u82 82) u85 85),(R u1 Z44 1)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z4738 u76 76),(R (R Z7444 u85 85) u98 98),(R (R Z991 u24 24) u28 28)⟩,⟨(R u106 Z2181 106),(R (R Z5225 u36 36) u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3051 127),(R Z5869 u112 112),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4038,(R (R Z6904 u70 70) u82 82),(R u15 Z314 15)⟩,⟨Z1317,Z4837,(R (R Z7760 u98 98) u108 108),Z1317⟩,⟨Z2383,(R Z5472 u36 36),Z2383,Z2383⟩,⟨(R u63 Z3235 63),(R (R Z6095 u70 70) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4222 u84 84),(R Z7081 u85 85),(R u15 Z530 15)⟩,⟨(R u94 Z1545 94),(R (R Z4936 u76 76) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2622 113),(R (R Z5613 u36 36) u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,Z6260,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4520 u38 38),(R (R Z7256 u82 82) u98 98),(R u79 Z743 79)⟩,⟨Z1886,(R Z5048 u76 76),Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R (R Z5758 u36 36) u38 38),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,(R Z6556 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R (R Z6781 u28 28) u85 85),(R u65 Z118 65)⟩,⟨(R Z1151 u24 24),(R Z4758 u36 36),(R Z7569 u28 28),(R Z1151 u24 24)⟩,⟨Z2230,(R Z5265 u84 84),Z2230,Z2230⟩,⟨(R Z3096 u28 28),(R Z5962 u82 82),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4084 u36 36) u76 76),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u40 Z357 40)⟩,⟨Z1369,(R Z4865 u36 36),Z1369,Z1369⟩,⟨(R u40 Z2471 40),(R Z5528 u112 112),(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u127 Z3256 127),(R Z6131 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z591 u28 28),Z4338,(R Z7134 u98 98),(R Z591 u28 28)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z4974 u76 76),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2672 u36 36),(R Z5664 u36 36),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3460,(R Z6316 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),(R Z4566 u36 36),(R (R Z7292 u82 82) u118 118),(R u15 Z760 15)⟩,⟨Z1922,(R Z5071 u84 84),Z1922,Z1922⟩,⟨(R u49 Z2921 49),(R Z5782 u36 36),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3661,(R Z6595 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z180,Z3873,(R Z6823 u28 28),Z180⟩,⟨Z1235,(R Z4781 u84 84),Z7611,Z1235⟩,⟨Z2295,(R (R Z5283 u38 38) u84 84),Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6018,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4119 u76 76),(R (R Z6995 u70 70) u98 98),(R u65 Z434 65)⟩,⟨Z1433,Z4893,Z1433,Z1433⟩,⟨(R u113 Z2532 113),(R Z5550 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z6174 u82 82) u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4406 u112 112),(R Z7187 u82 82),(R u79 Z659 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5006 u76 76),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2705 49),(R Z5712 u36 36),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3512,Z6428,Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4604 u38 38),(R (R Z7338 u28 28) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,Z5145,Z2016,Z2016⟩,⟨Z2961,(R Z5805 u38 38),Z2961,Z2961⟩,⟨Z3704,(R Z6680 u108 108),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,Z6692,(R u1 Z9 1)⟩,⟨(R Z885 u22 22),(R Z4616 u38 38),(R (R Z7357 u98 98) u108 108),(R Z885 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5152 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,(R Z5810 u38 38),Z2978,Z2978⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3879,(R Z6828 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1247,(R Z4804 u38 38),Z7631,Z1247⟩,⟨Z2318,(R Z5290 u84 84),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6026,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R Z7008 u70 70),(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4898 u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R Z5556 u38 38),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z6185 u28 28) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z678,Z4420,(R (R Z7194 u82 82) u85 85),Z678⟩,⟨Z1784,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1784,Z1784⟩,⟨(R u113 Z2738 113),(R Z5717 u38 38),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,Z6446,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z6729 u70 70) u118 118),(R u65 Z32 65)⟩,⟨Z960,(R Z4710 u112 112),(R Z7415 u85 85),Z960⟩,⟨(R Z2108 u42 42),Z5180,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3011 106),Z5836,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z258,Z3978,Z6882,Z258⟩,⟨Z1287,(R Z4822 u112 112),(R (R Z7679 u28 28) u108 108),Z1287⟩,⟨Z2351,(R Z5427 u112 112),Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R (R Z6063 u70 70) u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u106 Z495 106),Z4188,Z7055,(R u106 Z495 106)⟩,⟨(R u94 Z1530 94),(R Z4919 u76 76),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z5582 u112 112),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3351,(R (R Z6227 u82 82) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z719 u70 70),(R Z4476 u36 36),(R (R Z7232 u28 28) u82 82),(R Z719 u70 70)⟩,⟨Z1815,(R Z5031 u76 76),Z1815,Z1815⟩,⟨(R u63 Z2821 63),Z5744,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3577,(R Z6490 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R Z6760 u82 82),(R u1 Z89 1)⟩,⟨Z1038,(R Z4743 u76 76),(R (R Z7452 u85 85) u98 98),Z1038⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5244 u84 84),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3063 127),(R Z5887 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4054 u76 76) u84 84),(R (R Z6913 u70 70) u82 82),(R u79 Z328 79)⟩,⟨(R u94 Z1326 94),Z4853,(R Z7767 u98 98),(R u94 Z1326 94)⟩,⟨Z2401,(R Z5478 u38 38),Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R Z6103 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4242 u84 84),(R Z7102 u108 108),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4961 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z5621 u38 38) u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z6284,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u112 112),(R Z7264 u82 82),(R u79 Z748 79)⟩,⟨Z1900,(R (R Z5053 u76 76) u112 112),Z1900,Z1900⟩,⟨(R u40 Z2862 40),(R (R Z5764 u36 36) u112 112),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3633,(R (R Z6563 u98 98) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R Z6790 u85 85),(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),(R Z4764 u112 112),(R (R Z7576 u28 28) u118 118),(R u88 Z1165 88)⟩,⟨(R Z2238 u108 108),(R (R Z5271 u36 36) u84 84),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3108,(R Z5982 u28 28),Z3108,Z3108⟩⟩,⟨⟨(R u88 Z396 88),(R Z4100 u76 76),(R Z6967 u70 70),(R u88 Z396 88)⟩,⟨Z1381,(R Z4871 u38 38),Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z5534,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6148,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4362,Z7171,(R u15 Z622 15)⟩,⟨Z1659,(R (R Z4981 u36 36) u76 76),Z1659,Z1659⟩,⟨Z2684,(R Z5671 u36 36),Z2684,Z2684⟩,⟨Z3467,(R Z6340 u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4576 u36 36) u112 112),(R Z7304 u85 85),(R u15 Z765 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5112,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z5787 u36 36),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3670,(R Z6612 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z6707,(R u65 Z20 65)⟩,⟨(R Z889 u22 22),Z4638,Z7376,(R Z889 u22 22)⟩,⟨(R u40 Z2040 40),(R Z5157 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2990 u42 42),(R Z5814 u38 38),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z199 1),Z3883,(R (R Z6846 u98 98) u118 118),(R u1 Z199 1)⟩,⟨Z1261,(R Z4809 u112 112),(R (R (R Z7647 u28 28) u98 98) u108 108),Z1261⟩,⟨Z2328,(R Z5300 u84 84),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z6031 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R Z4154 u38 38),(R Z7035 u70 70),Z455⟩,⟨Z1465,Z4902,Z1465,Z1465⟩,⟨Z2541,Z5561,Z2541,Z2541⟩,⟨Z3317,(R (R Z6194 u82 82) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z693,(R Z4432 u36 36),(R (R Z7201 u82 82) u85 85),Z693⟩,⟨(R Z1788 u36 36),(R (R (R Z5017 u36 36) u76 76) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,(R Z5722 u38 38),Z2764,Z2764⟩,⟨Z3540,(R (R Z6456 u28 28) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z6735,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4720 u112 112),(R (R Z7425 u28 28) u85 85),(R Z966 u84 84)⟩,⟨(R u106 Z2115 106),(R Z5187 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R Z5857 u112 112),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3998,(R (R Z6886 u70 70) u85 85),(R (R Z272 u22 22) u38 38)⟩,⟨Z1298,Z4826,(R (R Z7685 u28 28) u118 118),Z1298⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5445 u38 38),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u94 Z3213 94),(R Z6080 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4206 u84 84),Z7065,(R Z506 u76 76)⟩,⟨(R u94 Z1536 94),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2598 49),Z5586,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R Z6232 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R (R (R Z7236 u28 28) u82 82) u118 118),(R u15 Z732 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5035 u76 76),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R Z5749 u112 112),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3593,(R Z6539 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R Z6764 u85 85),(R u1 Z101 1)⟩,⟨(R Z1048 u22 22),(R Z4748 u76 76),(R (R Z7466 u85 85) u118 118),(R Z1048 u22 22)⟩,⟨Z2192,(R Z5255 u84 84),Z2192,Z2192⟩,⟨Z3079,(R Z5915 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z340 79),(R Z4070 u76 76),(R Z6919 u70 70),(R u79 Z340 79)⟩,⟨(R Z1338 u82 82),Z4857,Z7807,(R Z1338 u82 82)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5497,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6111 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z576,Z4314,(R (R Z7108 u28 28) u98 98),Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4965 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,(R Z5639 u112 112),Z2654,Z2654⟩,⟨Z3433,(R Z6300 u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z752 79),Z4546,(R (R Z7284 u82 82) u108 108),(R u79 Z752 79)⟩,⟨Z1911,(R Z5062 u84 84),Z1911,Z1911⟩,⟨(R Z2881 u24 24),(R Z5774 u36 36),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3641,(R Z6568 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z149,Z3860,Z6809,Z149⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4770 u84 84),(R (R Z7592 u98 98) u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2249,(R (R Z5275 u36 36) u84 84),Z2249,Z2249⟩,⟨(R Z3118 u108 108),Z5996,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4108 u76 76) u112 112),(R (R (R Z6972 u28 28) u70 70) u98 98),(R u1 Z414 1)⟩,⟨Z1389,(R Z4875 u38 38),Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R (R Z5542 u36 36) u38 38),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6162 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4384 u36 36),(R (R Z7176 u28 28) u82 82),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u84 84),(R Z5679 u38 38),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3493,(R Z6348 u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z786 79),(R Z4584 u36 36),(R Z7327 u108 108),(R u79 Z786 79)⟩,⟨(R u40 Z1978 40),(R Z5128 u36 36),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),(R (R Z5792 u38 38) u112 112),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3691,Z6628,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z6712 u118 118),(R u65 Z24 65)⟩,⟨Z924,(R Z4680 u112 112),(R (R Z7390 u108 108) u118 118),Z924⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5162 u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u106 Z2997 106),Z5826,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z207 1),Z3915,(R Z6869 u108 108),(R u1 Z207 1)⟩,⟨Z1268,Z4813,(R (R Z7651 u28 28) u98 98),Z1268⟩,⟨Z2339,(R Z5304 u84 84),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R (R Z6036 u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z465,Z4172,(R (R Z7041 u28 28) u82 82),Z465⟩,⟨(R Z1471 u30 30),(R Z4907 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2545 49),Z5572,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3322,(R Z6204 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z697 u30 30),Z4450,(R Z7221 u82 82),(R Z697 u30 30)⟩,⟨Z1798,(R (R Z5021 u38 38) u76 76),Z1798,Z1798⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5728 u112 112),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3560,(R Z6472 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R Z6746 u118 118),(R u1 Z41 1)⟩,⟨Z974,(R Z4733 u76 76),(R (R Z7431 u28 28) u85 85),Z974⟩,⟨(R u106 Z2168 106),(R (R Z5213 u38 38) u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3045 127),(R Z5863 u112 112),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R (R Z6899 u70 70) u118 118),(R u15 Z305 15)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4830,(R Z7740 u98 98),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2380 106),(R Z5467 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3222 94),(R Z6090 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4216 u36 36) u84 84),(R (R Z7070 u28 28) u85 85),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z4933 u76 76) u84 84) u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2610 49),(R Z5604 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z6254 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z739 15),Z4510,(R (R Z7253 u82 82) u98 98),(R u15 Z739 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5045 u76 76),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R (R Z5755 u36 36) u38 38),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R Z6548 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,Z6775,(R u65 Z115 65)⟩,⟨Z1142,Z4753,(R (R Z7480 u85 85) u108 108),Z1142⟩,⟨Z2212,(R Z5262 u84 84),Z2212,Z2212⟩,⟨(R Z3093 u28 28),(R Z5954 u70 70),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4078 u76 76),(R Z6929 u70 70),(R u79 Z346 79)⟩,⟨(R Z1363 u28 28),(R Z4862 u36 36),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u40 Z2465 40),(R Z5517 u112 112),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3253 127),(R Z6122 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4330 u36 36),(R Z7115 u28 28),(R Z588 u28 28)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z4970 u38 38) u76 76),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R Z2668 u36 36),(R Z5653 u36 36),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,(R (R Z6310 u85 85) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R Z4558 u36 36),(R Z7289 u82 82),(R u79 Z757 79)⟩,⟨Z1918,(R Z5067 u84 84),Z1918,Z1918⟩,⟨Z2912,(R Z5778 u36 36),Z2912,Z2912⟩,⟨Z3647,(R Z6584 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3864,(R (R Z6819 u28 28) u98 98),(R Z164 u36 36)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4776 u84 84),(R Z7596 u98 98),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5280 u38 38) u84 84),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3122 u108 108),(R Z6012 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4116 u76 76),(R (R Z6979 u28 28) u70 70),(R u1 Z424 1)⟩,⟨Z1421,(R Z4890 u112 112),Z1421,Z1421⟩,⟨(R u113 Z2529 113),(R (R Z5547 u36 36) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6168,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4400,(R (R Z7183 u82 82) u108 108),(R u79 Z656 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5002 u36 36) u76 76),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2699 u84 84),(R (R Z5708 u36 36) u38 38),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3505,(R Z6412 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4598 u38 38),Z7331,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1993,Z5140,Z1993,Z1993⟩,⟨(R u113 Z2955 113),(R Z5802 u38 38),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3697,(R Z6668 u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z6719 u28 28) u70 70),(R u65 Z28 65)⟩,⟨Z937,Z4690,Z7396,Z937⟩,⟨Z2096,(R Z5168 u112 112),Z2096,Z2096⟩,⟨Z3006,(R Z5832 u112 112),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z233 65),(R Z3934 u36 36),(R Z6877 u108 108),(R u65 Z233 65)⟩,⟨Z1282,(R Z4817 u38 38),(R (R Z7658 u28 28) u118 118),Z1282⟩,⟨Z2344,(R (R Z5309 u84 84) u112 112),Z2344,Z2344⟩,⟨Z3185,(R Z6052 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R Z481 u42 42),Z4178,(R Z7050 u82 82),(R Z481 u42 42)⟩,⟨(R Z1499 u85 85),(R Z4915 u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2549 49),(R Z5577 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R Z6222 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z709 94),Z4462,(R Z7226 u82 82),(R u94 Z709 94)⟩,⟨Z1809,(R (R Z5026 u38 38) u76 76),Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z5739 u112 112),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3566,(R Z6482 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R Z6751 u82 82),(R u1 Z45 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4739 u76 76),(R (R Z7445 u85 85) u98 98),(R (R Z992 u24 24) u28 28)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5227 u84 84),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3056 127),(R Z5870 u112 112),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4042,(R (R (R Z6905 u28 28) u70 70) u82 82),(R u15 Z315 15)⟩,⟨Z1318,(R Z4840 u38 38),(R (R (R Z7761 u98 98) u108 108) u118 118),Z1318⟩,⟨(R u106 Z2391 106),(R Z5473 u38 38),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3237 63),(R Z6098 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4230 u84 84),(R Z7095 u28 28),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z4952 u76 76),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2623 113),(R Z5614 u36 36),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,Z6264,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),Z4522,(R Z7257 u82 82),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z5049 u76 76),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z5759 u36 36) u38 38),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,(R Z6558 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R (R Z6783 u85 85) u98 98),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z4759 u38 38),(R Z7572 u28 28),(R Z1153 u24 24)⟩,⟨Z2231,(R Z5266 u84 84),Z2231,Z2231⟩,⟨(R Z3097 u28 28),(R Z5963 u82 82),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z364,(R (R Z4086 u38 38) u76 76),(R (R Z6938 u70 70) u85 85),Z364⟩,⟨Z1370,(R Z4866 u36 36),Z1370,Z1370⟩,⟨Z2477,Z5529,Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R Z6132 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4346,(R Z7136 u98 98),Z618⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z4975 u76 76) u112 112),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2673 u36 36),(R Z5666 u36 36),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3462,(R Z6320 u85 85),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z761 15),(R Z4568 u36 36),(R Z7294 u85 85),(R u15 Z761 15)⟩,⟨Z1923,(R Z5092 u36 36),Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R (R Z5783 u36 36) u112 112),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3663,(R Z6596 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3874,(R (R Z6824 u28 28) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z1236,(R Z4782 u84 84),Z7620,Z1236⟩,⟨Z2300,(R (R Z5284 u38 38) u84 84),Z2300,Z2300⟩,⟨(R u63 Z3126 63),Z6020,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4120 u76 76),(R (R (R Z6996 u70 70) u98 98) u108 108),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4894 u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),(R Z5551 u38 38),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z6175 u82 82) u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4409,(R (R Z7189 u82 82) u85 85),(R u79 Z660 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5007 u76 76),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z5713 u36 36) u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3514,(R Z6432 u108 108),Z3514,Z3514⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4605 u38 38) u112 112),(R Z7340 u28 28),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,Z5147,Z2019,Z2019⟩,⟨Z2965,(R Z5806 u38 38),Z2965,Z2965⟩,⟨Z3706,(R (R Z6683 u108 108) u118 118),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z6696 u118 118),(R u1 Z12 1)⟩,⟨(R Z886 u22 22),(R Z4620 u38 38),(R Z7359 u98 98),(R Z886 u22 22)⟩,⟨Z2029,(R (R Z5153 u36 36) u112 112),Z2029,Z2029⟩,⟨Z2983,(R (R Z5811 u38 38) u112 112),Z2983,Z2983⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3880,(R Z6840 u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨Z1248,Z4805,(R Z7632 u118 118),Z1248⟩,⟨Z2319,(R Z5291 u84 84),Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6027,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R Z7026 u70 70),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z4899 u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2538 113),(R Z5557 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R (R Z6186 u28 28) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z682,Z4422,(R (R (R Z7197 u82 82) u85 85) u108 108),Z682⟩,⟨Z1785,(R (R Z5013 u36 36) u76 76),Z1785,Z1785⟩,⟨(R u113 Z2743 113),(R Z5719 u38 38),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z6448,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z6730 u70 70),(R u65 Z34 65)⟩,⟨Z961,(R Z4712 u112 112),(R (R Z7421 u85 85) u118 118),Z961⟩,⟨(R u106 Z2110 106),Z5181,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3013,Z5837,Z3013,Z3013⟩⟩,⟨⟨(R Z269 u38 38),(R Z3982 u84 84),(R Z6883 u118 118),(R Z269 u38 38)⟩,⟨Z1288,Z4823,(R (R (R Z7680 u28 28) u108 108) u118 118),Z1288⟩,⟨Z2352,Z5429,Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R (R Z6064 u70 70) u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4194 u84 84),(R Z7056 u28 28),(R u106 Z503 106)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z4920 u76 76),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2594,(R Z5583 u112 112),Z2594,Z2594⟩,⟨Z3352,(R (R Z6228 u82 82) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z4480 u38 38),(R (R (R Z7233 u28 28) u82 82) u108 108),(R u15 Z726 15)⟩,⟨Z1817,(R (R Z5032 u76 76) u112 112),Z1817,Z1817⟩,⟨(R u63 Z2824 63),Z5746,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3579,(R Z6492 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R Z6761 u82 82),(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),(R Z4745 u76 76),(R Z7460 u85 85),(R Z1044 u22 22)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z5248 u36 36) u84 84),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3068,Z5890,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),(R Z4062 u76 76),(R (R Z6914 u70 70) u82 82),(R u79 Z331 79)⟩,⟨(R u94 Z1327 94),Z4854,(R (R Z7768 u98 98) u118 118),(R u94 Z1327 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5479 u38 38),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6104 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4243 u84 84),Z7104,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4962 u76 76) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z5622 u38 38),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z6288 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),(R Z4539 u112 112),(R (R Z7267 u82 82) u108 108),(R u79 Z749 79)⟩,⟨Z1901,(R Z5054 u76 76),Z1901,Z1901⟩,⟨(R u40 Z2865 40),(R Z5765 u36 36),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3635,(R (R Z6564 u98 98) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z6792 u85 85),Z141⟩,⟨(R Z1181 u85 85),Z4765,(R Z7577 u28 28),(R Z1181 u85 85)⟩,⟨(R Z2240 u108 108),(R (R Z5272 u36 36) u84 84),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3110,(R Z5984 u28 28),Z3110,Z3110⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4102 u76 76),(R Z6968 u70 70),(R (R Z401 u70 70) u104 104)⟩,⟨Z1382,(R (R Z4872 u38 38) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2516 49),(R Z5538 u112 112),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3262 127),(R Z6152 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4366,(R Z7172 u118 118),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4982 u38 38) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2685,(R Z5672 u38 38),Z2685,Z2685⟩,⟨Z3488,(R (R Z6342 u85 85) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),(R Z4577 u36 36),(R Z7306 u85 85),(R u15 Z766 15)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z5113,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨Z2935,(R Z5788 u36 36),Z2935,Z2935⟩,⟨Z3684,Z6616,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z6708,(R u65 Z21 65)⟩,⟨Z917,Z4674,Z7387,Z917⟩,⟨(R u40 Z2050 40),(R Z5159 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2992,(R Z5815 u38 38),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R Z6847 u98 98),(R u1 Z200 1)⟩,⟨Z1262,Z4810,(R (R Z7648 u28 28) u98 98),Z1262⟩,⟨Z2329,(R Z5301 u84 84),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z6032 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R Z4156 u38 38),(R (R Z7036 u70 70) u118 118),Z459⟩,⟨(R Z1468 u30 30),Z4903,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2542 49),(R Z5562 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R Z6195 u82 82) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u30 30),(R Z4434 u38 38),(R (R Z7215 u28 28) u82 82),(R Z694 u30 30)⟩,⟨(R Z1789 u36 36),(R (R Z5018 u36 36) u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),(R Z5723 u38 38),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3543,(R Z6458 u28 28),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z6736 u28 28),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4722,(R (R Z7426 u28 28) u85 85),(R Z967 u84 84)⟩,⟨(R u106 Z2116 106),(R Z5188 u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3036 63),(R Z5859 u112 112),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4006,(R Z6888 u70 70),(R (R Z273 u22 22) u38 38)⟩,⟨Z1308,Z4827,(R Z7686 u28 28),Z1308⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5454 u36 36),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3215,(R (R Z6084 u70 70) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z512,(R Z4210 u84 84),(R Z7066 u118 118),Z512⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2606 49),(R Z5588 u36 36),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3365,Z6244,Z3365,Z3365⟩⟩,⟨⟨(R u15 Z734 15),(R Z4498 u112 112),(R (R Z7237 u28 28) u82 82),(R u15 Z734 15)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5042 u76 76),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z2837 127),Z5750,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3595,(R Z6540 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R Z6767 u28 28),(R u1 Z103 1)⟩,⟨Z1049,(R Z4749 u76 76),(R Z7467 u85 85),Z1049⟩,⟨Z2193,(R (R Z5258 u36 36) u84 84),Z2193,Z2193⟩,⟨Z3083,Z5918,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z341 79),(R Z4072 u76 76),(R (R Z6920 u28 28) u70 70),(R u79 Z341 79)⟩,⟨Z1341,Z4858,(R Z7808 u108 108),Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5504 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6112 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z578,Z4318,(R Z7109 u28 28),Z578⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4966 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,Z5640,Z2656,Z2656⟩,⟨Z3434,(R (R Z6301 u28 28) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z753 79),Z4550,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u79 Z753 79)⟩,⟨Z1912,(R (R Z5063 u36 36) u84 84),Z1912,Z1912⟩,⟨(R u88 Z2892 88),(R (R Z5775 u36 36) u112 112),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3642,Z6572,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z155,Z3861,Z6812,Z155⟩,⟨(R u88 Z1216 88),(R Z4773 u84 84),(R Z7593 u98 98),(R u88 Z1216 88)⟩,⟨Z2252,(R (R Z5276 u36 36) u84 84),Z2252,Z2252⟩,⟨Z3119,Z6000,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u76 76),(R (R Z6973 u28 28) u70 70),(R u1 Z415 1)⟩,⟨Z1390,Z4878,Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z5543 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6163 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4386 u38 38),(R (R Z7178 u82 82) u98 98),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4992 u36 36) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u84 84),(R Z5698 u112 112),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3495,(R Z6402 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z792 79),(R Z4587 u36 36),Z7328,(R u79 Z792 79)⟩,⟨(R u40 Z1981 40),Z5137,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2947 113),(R Z5793 u38 38),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3692,(R Z6656 u108 108),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R Z6713 u70 70),(R u65 Z25 65)⟩,⟨Z926,Z4682,(R Z7391 u108 108),Z926⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5163 u38 38),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z3002,(R Z5828 u112 112),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z211 1),Z3919,(R Z6874 u108 108),(R u1 Z211 1)⟩,⟨Z1271,Z4814,(R Z7652 u28 28),Z1271⟩,⟨Z2341,(R Z5305 u84 84),Z2341,Z2341⟩,⟨Z3175,(R Z6040 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z470,(R Z4174 u112 112),(R (R Z7043 u82 82) u98 98),Z470⟩,⟨(R u94 Z1479 94),(R Z4910 u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2546 49),(R Z5573 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z6212 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z703 94),Z4452,(R (R Z7222 u82 82) u108 108),(R u94 Z703 94)⟩,⟨Z1799,(R (R Z5023 u38 38) u76 76),Z1799,Z1799⟩,⟨(R (R Z2779 u22 22) u38 38),Z5729,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3561,(R (R Z6474 u28 28) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3791,Z6747,(R u1 Z42 1)⟩,⟨Z980,(R (R Z4734 u76 76) u84 84),(R (R (R Z7432 u28 28) u85 85) u118 118),Z980⟩,⟨(R u106 Z2169 106),(R (R Z5218 u84 84) u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3049 127),(R Z5864 u112 112),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4026,(R Z6900 u70 70),(R u15 Z308 15)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4832,(R (R Z7743 u98 98) u108 108),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 Z2381 106),(R (R Z5469 u36 36) u112 112),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3224 u118 118),(R Z6092 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4218 u38 38) u84 84),(R Z7074 u85 85),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z4934 u76 76) u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2619,(R (R Z5608 u36 36) u38 38),Z2619,Z2619⟩,⟨Z3376,(R Z6255 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),(R Z4514 u36 36),(R (R Z7254 u82 82) u98 98),(R u15 Z741 15)⟩,⟨Z1871,(R Z5046 u76 76),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R Z5756 u36 36) u38 38),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R (R Z6552 u98 98) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R Z6777 u118 118),(R u65 Z116 65)⟩,⟨Z1148,Z4754,(R (R Z7488 u85 85) u118 118),Z1148⟩,⟨Z2214,(R Z5263 u84 84),Z2214,Z2214⟩,⟨(R Z3094 u28 28),Z5959,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z349,(R (R Z4081 u36 36) u76 76),(R (R Z6930 u70 70) u118 118),Z349⟩,⟨(R Z1364 u28 28),(R Z4863 u36 36),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u40 Z2468 40),Z5519,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3254 127),(R Z6124 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4331 u36 36),(R (R Z7116 u28 28) u118 118),(R Z589 u28 28)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z4971 u76 76),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R Z2670 u36 36),(R Z5654 u38 38),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3456,(R (R Z6311 u85 85) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4560 u36 36),(R (R Z7290 u82 82) u118 118),Z758⟩,⟨Z1919,(R (R Z5069 u84 84) u112 112),Z1919,Z1919⟩,⟨(R u49 Z2914 49),(R (R Z5779 u36 36) u112 112),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3649,Z6587,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3866,(R Z6820 u28 28),(R Z165 u36 36)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4779 u84 84),Z7602,(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R (R Z5281 u38 38) u84 84) u112 112),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3123 u108 108),Z6015,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4117 u76 76),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u1 Z426 1)⟩,⟨Z1424,Z4891,Z1424,Z1424⟩,⟨(R u113 Z2530 113),(R Z5548 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6170 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4401,(R Z7184 u82 82),(R u79 Z657 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5003 u38 38) u76 76),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2700,(R Z5709 u36 36),Z2700,Z2700⟩,⟨Z3508,Z6416,Z3508,Z3508⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4600 u38 38),(R (R Z7333 u28 28) u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2003,Z5143,Z2003,Z2003⟩,⟨(R u113 Z2956 113),(R (R Z5803 u38 38) u112 112),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3701,Z6672,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z6721 u70 70) u98 98),(R u65 Z29 65)⟩,⟨Z940,Z4692,(R Z7397 u118 118),Z940⟩,⟨(R Z2104 u42 42),Z5169,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3007 106),(R Z5833 u112 112),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z238 65),Z3951,Z6878,(R u65 Z238 65)⟩,⟨Z1283,Z4818,(R Z7659 u28 28),Z1283⟩,⟨Z2345,(R Z5310 u84 84),Z2345,Z2345⟩,⟨Z3188,(R (R Z6054 u28 28) u70 70),Z3188,Z3188⟩⟩,⟨⟨(R Z483 u42 42),Z4182,(R (R Z7051 u82 82) u118 118),(R Z483 u42 42)⟩,⟨(R u94 Z1527 94),(R Z4916 u76 76),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2550 49),Z5578,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z6224 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z710,Z4464,(R (R (R Z7228 u28 28) u82 82) u98 98),Z710⟩,⟨Z1812,(R (R Z5027 u38 38) u76 76),Z1812,Z1812⟩,⟨(R u63 Z2814 63),Z5740,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3572,(R Z6484 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R (R Z6752 u28 28) u82 82),(R u65 Z63 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4740 u76 76),(R (R (R Z7448 u85 85) u98 98) u108 108),(R (R Z995 u24 24) u28 28)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z5231 u84 84) u112 112),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z5871 u112 112),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4046,(R (R (R Z6907 u70 70) u82 82) u98 98),(R u15 Z317 15)⟩,⟨(R u94 Z1320 94),(R Z4849 u36 36),(R (R Z7762 u98 98) u108 108),(R u94 Z1320 94)⟩,⟨(R u106 Z2392 106),(R Z5475 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3238 63),(R Z6099 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4234 u84 84),(R Z7097 u98 98),(R u79 Z550 79)⟩,⟨(R u94 Z1549 94),(R (R Z4956 u36 36) u76 76),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2624 113),(R Z5616 u36 36),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3408,Z6272,Z3408,Z3408⟩⟩,⟨⟨(R u79 Z745 79),Z4524,(R (R Z7260 u82 82) u108 108),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),(R Z5050 u76 76),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R (R Z5760 u36 36) u38 38),Z2855,Z2855⟩,⟨Z3619,(R Z6559 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R Z6785 u85 85),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z4760,(R (R Z7573 u28 28) u108 108),(R Z1154 u24 24)⟩,⟨Z2235,(R Z5267 u84 84),Z2235,Z2235⟩,⟨Z3099,(R Z5964 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4088 u38 38) u76 76),(R (R Z6945 u70 70) u85 85),(R u40 Z366 40)⟩,⟨Z1371,(R Z4867 u36 36),Z1371,Z1371⟩,⟨(R u49 Z2509 49),Z5530,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6136,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4350,Z7144,(R u15 Z619 15)⟩,⟨(R u94 Z1645 94),(R Z4976 u76 76),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2678,(R Z5667 u36 36),Z2678,Z2678⟩,⟨Z3463,(R Z6328 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),(R Z4572 u36 36),(R (R Z7295 u28 28) u85 85),(R u15 Z762 15)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5093 u38 38),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2927 49),(R (R Z5784 u36 36) u112 112),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3665,Z6599,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3875,(R Z6825 u28 28),(R Z189 u76 76)⟩,⟨Z1239,(R Z4783 u84 84),Z7622,Z1239⟩,⟨Z2301,(R Z5287 u84 84),Z2301,Z2301⟩,⟨(R u63 Z3127 63),(R Z6022 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4122 u84 84),(R (R Z6998 u70 70) u98 98),(R u65 Z440 65)⟩,⟨(R Z1442 u84 84),Z4895,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),(R Z5553 u38 38),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z6176 u82 82) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,Z4411,(R (R (R Z7190 u28 28) u82 82) u85 85),Z669⟩,⟨Z1765,(R (R Z5008 u76 76) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z5714 u36 36),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3515,Z6436,Z3515,Z3515⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4606 u38 38) u112 112),(R (R Z7341 u28 28) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),(R (R Z5148 u36 36) u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2966,(R (R Z5807 u38 38) u112 112),Z2966,Z2966⟩,⟨Z3716,(R (R Z6684 u108 108) u118 118),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35215 ok35215)
