import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s36432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 7305739396888977145876) (lf 57349)) (node (lf 1466531) (lf 981894679593959440) (lf 8117477228414757322822) (lf 1466531)) (node (lf 761869) (lf 1080969471202066496) (lf 761869) (lf 761869)) (node (lf 16846332147) (lf 108864469794886) (lf 16846332147) (lf 16846332147))) (node (node (lf 1188959098322862084) (lf 89619862028304) (lf 7748461263454904713252) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 136352864600088) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 860277697908342792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 6789068426640514777096) (lf 2056315) (lf 2056315))) (node (node (lf 10805715081) (lf 14631067738) (lf 6936804527508742930474) (lf 10805715081)) (node (lf 32439015923739) (lf 13825065004) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 882810540257738772) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 6051198665889813790732) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 981902379597906006) (lf 9002920936257845018680) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311524) (lf 105014769811498) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162411) (lf 7453331359479384997900) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3211625) (lf 7453367392674450538516) (lf 1597575)) (node (lf 12282290311) (lf 9150666003643397701648) (lf 8117540281008563880010) (lf 12282290311)) (node (lf 130855776862350) (lf 138551887888468) (lf 130855776862350) (lf 130855776862350)) (node (lf 139104933028083) (lf 972892981051457618) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 136352529055768) (lf 8117450188125295378468) (lf 10403029131)) (node (lf 63225878437907) (lf 109961632120860) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526426882133) (lf 972852292678778888) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926889558125) (lf 8707601867903835865096) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 7748542331546732412970) (lf 1220629)) (node (lf 1548349) (lf 105558753935404) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1098959680724262932) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 6567779557548658819084) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572181645) (lf 109960826650640) (lf 7748515319844572790844) (lf 121506572181645)) (node (lf 118211393167559) (lf 13825114190) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 860290895269298232) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 891789699013197836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 8117513229723985657876) (lf 4630683653)) (node (lf 58827831894059) (lf 113254932512792) (lf 1098993765584797778) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 8855401038958056620110) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1098997064119607384) (lf 16712130775) (lf 16712130775))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 9002983975657512042532) (lf 702640716170477700)) (node (lf 30239992635415) (lf 900825489059872796) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 765688908842614796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 8707691939896383438856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 963877535526600768) (lf 9002857882564526833714) (lf 12282159251)) (node (lf 105565801365660) (lf 1117010363385823276) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315726437) (lf 990882084351082532) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 7748380185467472363532) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 864770297587662864) (lf 972880880585080892) (lf 778255)) (node (lf 118760746303684) (lf 138555109113976) (lf 118760746303684) (lf 118760746303684)) (node (lf 138554371817700) (lf 972882535489667132) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260741) (lf 8707836057283482812428) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 8707610890496253411364) (lf 4764803079)) (node (lf 59927477723173) (lf 16912449560) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672078421) (lf 9298140915524447191126) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643491687329514818043960) (lf 6272523563778688778248) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11745222795) (lf 131952334995500) (lf 7231970444888118886438) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 9298086840443081441308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 990896930777956364) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 7748542312855034740744) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 113260637093966) (lf 9002857885863061717048) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 981880382318870574) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820014244) (lf 990896932522786854) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473693) (lf 6936777489418304241676) (lf 3473693) (lf 3473693))) (node (node (lf 4362346525) (lf 119856431841296) (lf 9002920942854914785348) (lf 4362346525)) (node (lf 1053962173196812426) (lf 9298086856935755857978) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 990899682979577924) (lf 16040714415) (lf 16040714415)) (node (lf 3342673) (lf 8707601874500905631764) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3440987) (lf 8117396136133673811988) (lf 90119)) (node (lf 10773348923200854310916) (lf 7896134284241535614992) (lf 8707809067571555745862) (lf 10773348923200854310916)) (node (lf 7315431437) (lf 9150666030031676768320) (lf 7315431437) (lf 7315431437)) (node (lf 16577880243) (lf 1098987173548294214) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731907719) (lf 1080971122617221136) (lf 8707691955289546227748) (lf 9731907719)) (node (lf 1581231) (lf 1080977167783411736) (lf 1581231) (lf 1581231)) (node (lf 135804250415303) (lf 860285394489851912) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 7453151213295266594824) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 16644595832) (lf 8707691958588081111082) (lf 5570207763)) (node (lf 103916399648923) (lf 16107044908) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248788641) (lf 909832138022010900) (lf 17248788641) (lf 17248788641)) (node (lf 1153058960071049406) (lf 6936642381429482881036) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 85837127663781805736230924) (lf 1135024766928781398) (lf 9002956965054864048184) (lf 85837127663781805736230924)) (node (lf 125907571875973) (lf 117660629778496) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 860290894866645042) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 8707709956493916209164) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3178861) (lf 882786897804951572) (lf 1335443)) (node (lf 1515687) (lf 819740897712504856) (lf 990902975675990090) (lf 1515687)) (node (lf 7583948817) (lf 1080983770759037018) (lf 7583948817) (lf 7583948817)) (node (lf 138555110105330) (lf 115455701016658) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13624270987) (lf 878297595318222876) (lf 8117459195324550135844) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 102265050841116) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549304248486510676) (lf 105012488110088) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792889672658419804) (lf 7453250292487068925960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981046450943836164) (lf 927848738104918074) (lf 8707809052178392956970) (lf 10182981046450943836164)) (node (lf 33539064438813) (lf 1135012667535654956) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 860288694903832612) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 7305649320498383061004) (lf 2105537) (lf 2105537))) (node (node (lf 8117288054694580748428) (lf 1080943082922508304) (lf 8707746011679214305340) (lf 8117288054694580748428)) (node (lf 118210990497927) (lf 14630469716) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389501035) (lf 909832140437930040) (lf 8389501035) (lf 8389501035)) (node (lf 3506491) (lf 7969903243938975268876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 8117540251321749930004) (lf 13221568645)) (node (lf 837765199679471754) (lf 819750793317302296) (lf 1098997064119681112) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 9150566958536455831630) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1062970465587028060) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771370446980) (lf 107214061027372) (lf 1062939679261524004) (lf 85771370446980)) (node (lf 101717107957927) (lf 927851484870721564) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 860290892316508172) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653501) (lf 7748479262460251439112) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 1116999922857476160) (lf 9002920932959310135346) (lf 14429905047)) (node (lf 138551351550108) (lf 105564793733166) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852630117) (lf 1062939679261450276) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 6567806579146423091212) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 963849490866208784) (lf 8707854098070271393852) (lf 1319055)) (node (lf 118760746303624) (lf 900825490804703286) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584210991) (lf 105015977771068) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 9003001976861882023948) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 7305676355290286866468) (lf 10134560903)) (node (lf 11068532865973856010252) (lf 100061195714584) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327403610133) (lf 9298276037806919712880) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554745) (lf 7305541231908302716936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892968591) (lf 927848737299611694) (lf 846767996390572070) (lf 13892968591)) (node (lf 66524816023607) (lf 8043744272225569259548) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 1062954524816015372) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 8117513223126915891208) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 1080977173353726030) (lf 8117450199120411656248) (lf 14698127515)) (node (lf 12953559225) (lf 102266795671606) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 6936804511016068513804) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 7084369458605781860368) (lf 8707809066472044118084) (lf 10805813393)) (node (lf 893003) (lf 109964048367680) (lf 893003) (lf 893003)) (node (lf 7584194665) (lf 1062957277017636932) (lf 7584194665) (lf 7584194665)) (node (lf 3293523) (lf 7748380189865518874644) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 7231970434992514236436) (lf 1106053)) (node (lf 125355399856260) (lf 963849490866536464) (lf 1062958370959196230) (lf 125355399856260)) (node (lf 7449731143) (lf 981897981886939214) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 972888576562495562) (lf 2007157) (lf 2007157))) (node (node (lf 13490069641) (lf 1335320) (lf 7453331372673524531236) (lf 13490069641)) (node (lf 1581201) (lf 131948912214040) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 882810539452432392) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 666607518621007880) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 837769590745808950) (lf 8117414162626811232298) (lf 12013707411)) (node (lf 102816351084699) (lf 864791188308672556) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181671584) (lf 972882532805312532) (lf 17181671584) (lf 17181671584)) (node (lf 8658067521) (lf 7748299120674179547148) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 1117024662070427760) (lf 9002983986652628320312) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 138551351017536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 909832140035276850) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 7748515293456293724172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3211631) (lf 8707754996888236507156) (lf 872488965)) (node (lf 1351817) (lf 963856087935844376) (lf 1098989367538286666) (lf 1351817)) (node (lf 50033618231379) (lf 1135039060915486832) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 1098993765584724050) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 837759151358033948) (lf 909817291662245924) (lf 1155085)) (node (lf 837769598262853778) (lf 117658213859356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885015) (lf 1098983321566609416) (lf 16711885015) (lf 16711885015)) (node (lf 114852565098911132447113276) (lf 6936777487219280986120) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10000416900) (lf 1116999922454822970) (lf 8707854088174666743850) (lf 10000416900)) (node (lf 68723839311917) (lf 119860189937708) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 891817740586237988) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 8117306059743079727116) (lf 3252619) (lf 3252619))) (node (node (lf 8117414157133615890572) (lf 7084252365015470014480) (lf 7748542341442337062972) (lf 8117414157133615890572)) (node (lf 7896134315035445444742) (lf 119861129461846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 105015709335608) (lf 8389500973) (lf 8389500973)) (node (lf 3408193) (lf 9002920912068589207564) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 990873288862040084) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 12482723864) (lf 9003074078436385194076) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 9298276019115222040654) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 129749620686943) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 100066497314860) (lf 7453250308979743342630) (lf 5301723147)) (node (lf 135802102669463) (lf 1080973872201596956) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 891817738975625228) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 8707709954294892953608) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48929945329673) (lf 13423108180) (lf 9003074055346641010738) (lf 48929945329673)) (node (lf 516151) (lf 138550143057966) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 860285396503117862) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 7305676342096147333132) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 900815592649768976) (lf 9003074060844199149628) (lf 1564827)) (node (lf 7181295691) (lf 1135017069474971702) (lf 7181295691) (lf 7181295691)) (node (lf 16175194347) (lf 891820491177246788) (lf 16175194347) (lf 16175194347)) (node (lf 3342663) (lf 6272631656766815633428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 8117333094534983532580) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 963875879145439256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 111063492976714) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641107641) (lf 8117197971152999383048) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140957193) (lf 1135014320159031342) (lf 8707745999584586399782) (lf 1140957193)) (node (lf 1405189058262908952) (lf 11677319212) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8389369885) (lf 860277698713649172) (lf 8389369885) (lf 8389369885)) (node (lf 909407) (lf 8707836055084459556872) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 1135020368882270286) (lf 7748524324844804292664) (lf 14698111115)) (node (lf 565315) (lf 117659958689846) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 7748461250260765179916) (lf 3227941) (lf 3227941))) (node (node (lf 1581217) (lf 900825488254566416) (lf 8707836088069808390212) (lf 1581217)) (node (lf 5033730061) (lf 1117002671636545600) (lf 5033730061) (lf 5033730061)) (node (lf 16175194349) (lf 909835989198389318) (lf 16175194349) (lf 16175194349)) (node (lf 3359063) (lf 6936741465019331723284) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 8117414150532183326740) (lf 1597573)) (node (lf 10847144912193109418018) (lf 1134986279256752144) (lf 8117513259410799607882) (lf 10847144912193109418018)) (node (lf 131405532684431) (lf 117661166649428) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681444) (lf 1062960575552520266) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033271307) (lf 113260637044760) (lf 8707709969688055742500) (lf 5033271307)) (node (lf 131954281660560) (lf 1117024657037197336) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108004270019068054) (lf 909832137216704520) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846119099) (lf 6936714436824497684488) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 107214598209590) (lf 8707746001783609655338) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 109963645501484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 105013293416468) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 8707529812508821061644) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638221) (lf 79167790186512) (lf 1062950674377801784) (lf 103914654638221)) (node (lf 12027736550504854511682) (lf 14631370842) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 990896933328093234) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 8707745985290935238668) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 909808495569223700) (lf 1409392645)) (node (lf 32438747504683) (lf 360472) (lf 990907373722501202) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 1080977167783460942) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 118754235899992) (lf 8121147447) (lf 8121147447))) (node (node (lf 3020136461) (lf 927831143905607708) (lf 8707809048879858073636) (lf 3020136461)) (node (lf 8929061901273685835922) (lf 138548935098396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 860277698176778252) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 7453313342881852227592) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691192343) (lf 927847087293972544) (lf 9003074050948594499626) (lf 3691192343)) (node (lf 106115557187741) (lf 113255335444524) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 945860936114782244) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 7895909104260166680592) (lf 9002920938456868274236) (lf 221207)) (node (lf 119310502125765) (lf 131956025983066) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135039063399416036) (lf 882808887433527356) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 8707809035685718540300) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1098959680724336660) (lf 1105927)) (node (lf 33538124898317) (lf 688152) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158341) (lf 1135024762163740756) (lf 64327135158341) (lf 64327135158341)) (node (lf 66527500640313) (lf 1099008059235991647) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956875) (lf 105557613084716) (lf 7231952430489609371686) (lf 9731956875)) (node (lf 135801968320663) (lf 7896134290838605381660) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820175514) (lf 945860934504169484) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345000124) (lf 8707745983091911983112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252200188107210760) (lf 131954818703472) (lf 7748479288848530505784) (lf 84628054252200188107210760)) (node (lf 1564855) (lf 864786791604420654) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 882796792805621798) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 765688909446594572) (lf 3490073) (lf 3490073))) (node (node (lf 855771900466610318) (lf 13422952464) (lf 7969903274725300846660) (lf 855771900466610318)) (node (lf 129207314768011) (lf 900825491073138746) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 945863686705791044) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 7453223277486374420500) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 9002812838871671652388) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 13422460952) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587207) (lf 630578720997998600) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 6051198663690790535176) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731956873) (lf 1638595) (lf 9003001991155533185062) (lf 9731956873)) (node (lf 16711688377) (lf 12214255660) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 860285395295158292) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 9003001974662858768392) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 131954482479188) (lf 7969903268128231079992) (lf 15944730714125)) (node (lf 1614019) (lf 13423296570) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 909820589593149482) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 8707691942095406694412) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 9298023783451228373008) (lf 1062957271447568452) (lf 417827)) (node (lf 761925) (lf 8043708263219759530048) (lf 761925) (lf 761925)) (node (lf 7852679251) (lf 972886383981690950) (lf 7852679251) (lf 7852679251)) (node (lf 3178841) (lf 9002776801278559600660) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 7453313349478921994260) (lf 90117)) (node (lf 1351717) (lf 1117002668415320080) (lf 909835983359918150) (lf 1351717)) (node (lf 892941) (lf 1116998268757901376) (lf 892941) (lf 892941)) (node (lf 16443662547) (lf 108858631249990) (lf 16443662547) (lf 16443662547))) (node (node (lf 1188963496369373188) (lf 107212048072720) (lf 7969822192339821985828) (lf 1188963496369373188)) (node (lf 131403384971407) (lf 138551887888408) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 738665112055087112) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 6936642379230459625480) (lf 8389615707) (lf 8389615707))) (node (node (lf 720655664502898824) (lf 14631329882) (lf 7231952432688632627242) (lf 720655664502898824)) (node (lf 67623924949035) (lf 688172) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 6124985642184786214924) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 1080981571400237142) (lf 7969939296925250109496) (lf 85837127663781805736280084)) (node (lf 6778691653) (lf 13423345728) (lf 6778691653) (lf 6778691653)) (node (lf 1621361844068098150) (lf 1062954526829281322) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244331) (lf 7748479264659274694668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3260777) (lf 7748515297854340235284) (lf 1204363)) (node (lf 15503646887) (lf 9298275985030361579536) (lf 972888577166475338) (lf 15503646887)) (node (lf 1071970524325265550) (lf 981902379933450326) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104933028069) (lf 972892974609006674) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476770955) (lf 138551552344088) (lf 882795693897973796) (lf 11476770955)) (node (lf 11289668611578869858322) (lf 85767544471580) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 48934106603545) (lf 990866690986729480) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329366109) (lf 9002749773083725561864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 7969903260431649685546) (lf 46731190542357)) (node (lf 35738222026797) (lf 963875879145439276) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 860278799299035172) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 6789140486433576091660) (lf 2105593) (lf 2105593))) (node (node (lf 121508719730837) (lf 927820693310210064) (lf 7969876248729490063420) (lf 121508719730837)) (node (lf 127007486189767) (lf 131955220676686) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 882810542673657912) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 8707754992490189996044) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 945837292588253204) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 131948911886360) (lf 9003074072938827055186) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 9150548944137946316878) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 120959097700444) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 1080971123422527516) (lf 990882084955062308) (lf 702640716170477700)) (node (lf 65424633258023) (lf 864776895999770652) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 860285394758287372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 7231970428395444469768) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 981890282822516800) (lf 9002893911361545863218) (lf 14429642899)) (node (lf 138551351550138) (lf 1135039055815114796) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852597349) (lf 105014367158308) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 747674510937079820) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 109960826814480) (lf 8707836083671761879100) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 7084387493895012302902) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 138554573168868) (lf 972880879981101116) (lf 138554573168868) (lf 138554573168868)) (node (lf 3293509) (lf 9002983962463372509196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 6789167521225479897124) (lf 4764852231)) (node (lf 59926403915789) (lf 837769590141796376) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133264076821) (lf 9150666042126304673878) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445145505848) (lf 6789032397843495747592) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 11678277678) (lf 7305757421183091310630) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 963856087936303132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 990868890211549196) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 909801898499457032) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 113262784577614) (lf 7453367412465659838520) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 1080959575597416494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 105014501376038) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 801717706465624076) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 131951059927056) (lf 7969939303522319876164) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 963872580610719802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 990899676537126980) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 9002749779680795328532) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 828743702276407316) (lf 155655)) (node (lf 1315106069256880132) (lf 8043708236831480463376) (lf 9002983994349209714758) (lf 1315106069256880132)) (node (lf 7315628045) (lf 9298276011418640646208) (lf 7315628045) (lf 7315628045)) (node (lf 16846315731) (lf 1098987168514957382) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490004103) (lf 1116999919636250640) (lf 9002839860469435924516) (lf 13490004103)) (node (lf 1433745) (lf 1117005965339246616) (lf 1433745) (lf 1433745)) (node (lf 119311441649815) (lf 860288693024784392) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 7748299118475156291592) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 16912769148) (lf 7231970447087142141994) (lf 5570453523)) (node (lf 138001394393267) (lf 16643981356) (lf 138001394393267) (lf 138001394393267)) (node (lf 17181671640) (lf 909808494965243924) (lf 17181671640) (lf 17181671640)) (node (lf 2105473) (lf 7231790286609372577804) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 1080983770423492698) (lf 8117540271112959230008) (lf 86322065875085)) (node (lf 125357748953282) (lf 119859653066816) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3506477) (lf 9002857861673805905932) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3195245) (lf 8707745989688981749780) (lf 1597587)) (node (lf 1368201) (lf 864776894657298456) (lf 8707854105766852788298) (lf 1368201)) (node (lf 925713) (lf 1117012567778066522) (lf 925713) (lf 925713)) (node (lf 136355885498596) (lf 1062964973599031378) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11476885643) (lf 10940022812) (lf 8707755005684329529380) (lf 11476885643)) (node (lf 102816619585683) (lf 105563585773596) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549287205854937112) (lf 74773770788872) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 114852675792889672658419772) (lf 8117333079141820743688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85771907383428) (lf 107214866645050) (lf 9002956957358282653738) (lf 85771907383428)) (node (lf 68723570860077) (lf 113263120072748) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 860290893927120932) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 1116971880478343184) (lf 9002893916859104002108) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 16107044948) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 945860937456959544) (lf 8389533805) (lf 8389533805)) (node (lf 3277117) (lf 8117477196528920117260) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 972858890352525332) (lf 10000375941)) (node (lf 1053944579064422562) (lf 837765192095219736) (lf 9003074076237361938520) (lf 1053944579064422562)) (node (lf 51133264076883) (lf 9298140911126400680014) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 1098999268176199772) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771571798148) (lf 1335340) (lf 1098968476817358884) (lf 85771571798148)) (node (lf 101717107957911) (lf 109961632448540) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 846753702135431180) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 7969840191345168711688) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 963870385950048390) (lf 1135012670153392192) (lf 9002983983354093436978) (lf 963870385950048390)) (node (lf 1564735) (lf 13423198254) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1098983323445657636) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 6789167508031340363788) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 981863889644126224) (lf 9003002003250161090620) (lf 1564833)) (node (lf 118760746287240) (lf 7600923349557583544374) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449927727) (lf 103361073111100) (lf 7449927727) (lf 7449927727)) (node (lf 3227975) (lf 1062926485121990668) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 7453250307880231714852) (lf 11208302727)) (node (lf 1433647) (lf 109964048203800) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 105012756471820) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775325369) (lf 7453115184498247565320) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7600842263877932630150) (lf 107214061338670) (lf 8707709970787567370278) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 8855401011470265925660) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 1062926485121916940) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 8707809033486695284744) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1117005968225271886) (lf 882806689014251576) (lf 12550627475)) (node (lf 12953559201) (lf 105565330604086) (lf 12953559201) (lf 12953559201)) (node (lf 7449927719) (lf 860285396771553322) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 7231952416195958210572) (lf 3522847) (lf 3522847))) (node (node (lf 1319069) (lf 9150404794865009737744) (lf 9002956971651933814852) (lf 1319069)) (node (lf 614413) (lf 963880284305670208) (lf 614413) (lf 614413)) (node (lf 8657969261) (lf 1062957271447494724) (lf 8657969261) (lf 8657969261)) (node (lf 3342675) (lf 8707610881700160389140) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7453331363877431509012) (lf 1138821)) (node (lf 1368103) (lf 981863889644453904) (lf 1098987168515031110) (lf 1368103)) (node (lf 131405532717255) (lf 1080977173689270350) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306159701) (lf 990902975072010314) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 900799099506311300) (lf 107214597963800) (lf 7969840206738331500580) (lf 900799099506311300)) (node (lf 1974465) (lf 136347495596056) (lf 1974465) (lf 1974465)) (node (lf 135804116066455) (lf 882780300131205128) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 8707529810309797806088) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 864791194952532022) (lf 846770195413827626) (lf 14161191059)) (node (lf 138001260109995) (lf 109963377033260) (lf 138001260109995) (lf 138001260109995)) (node (lf 17181638816) (lf 972858889748545556) (lf 17181638816) (lf 17181638816)) (node (lf 8658034801) (lf 7969660049559096819724) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730843) (lf 1135039060579942512) (lf 990893080071340088) (lf 121508719730843)) (node (lf 125357547602052) (lf 13826064462) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846266603) (lf 909824987639660594) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 7969876222341210996748) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 1515657) (lf 1116978477548142616) (lf 9003074068540780544074) (lf 1515657)) (node (lf 102158438020456222141603906) (lf 1135043458961997944) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 990910678095855704) (lf 8121147507) (lf 8121147507))) (node (node (lf 24740957921293) (lf 864780749122306076) (lf 8707773020082839044132) (lf 24740957921293)) (node (lf 1089973376620322978) (lf 119857237147676) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136903762043081) (lf 1098953083654496264) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792886373586534460) (lf 9002812823478508863496) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85771907383428) (lf 1135014320964337722) (lf 9003001993354556440618) (lf 85771907383428)) (node (lf 68723839311901) (lf 131954818023468) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 891802892548751396) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 738667311682322444) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 900805697044971536) (lf 8117477222917199183932) (lf 270363)) (node (lf 8486430125394151096454) (lf 131955757547606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630956) (lf 1062954527768805432) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440961) (lf 7969939272735994298380) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8707854076080038838292) (lf 13221666949)) (node (lf 33538124898341) (lf 12885426200) (lf 1099008059235991656) (lf 33538124898341)) (node (lf 51132995625029) (lf 981902372551442516) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077785) (lf 134153237332072) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154239495) (lf 100060054863916) (lf 8707628905994274553894) (lf 3154239495)) (node (lf 100617327796375) (lf 1117002669220626460) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820241098) (lf 891789698409218060) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104127525053) (lf 9002857859474782650376) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 48932092846101) (lf 13423370324) (lf 7231970454783723536440) (lf 48932092846101)) (node (lf 516143) (lf 6863008546213539004462) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 860288695038050342) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 7453250294686092181516) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 100065222246416) (lf 8707755023276515573828) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 8043708257722201391158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 6789140490831622602772) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 765702103586127908) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 1080969471201902616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632900) (lf 12818645087) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956054201) (lf 630578721601978376) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10035172900632860393480) (lf 12215148598) (lf 9002893904764476096550) (lf 10035172900632860393480)) (node (lf 12953526455) (lf 819750793317302316) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043740) (lf 738671709124853780) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138689183988937637950) (lf 9002983960264349253640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 117658683621460) (lf 7969885253729721565240) (lf 14698373275)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 882798991828877354) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 7969822179145682452492) (lf 3260709) (lf 3260709))) (node (node (lf 303139) (lf 7600923328666862616592) (lf 9002983993249698086980) (lf 303139)) (node (lf 7315628107) (lf 1135017070146060352) (lf 7315628107) (lf 7315628107)) (node (lf 17248952557) (lf 909835982755938374) (lf 17248952557) (lf 17248952557)) (node (lf 3408215) (lf 7453250299084138692628) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 846758100785922068) (lf 1138823)) (node (lf 10847144907794593103878) (lf 8043744265628499492880) (lf 945866979402203210) (lf 10847144907794593103878)) (node (lf 130855776895174) (lf 119860189937748) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724918087124272316500) (lf 1062960569982378058) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2885804043) (lf 113262784528408) (lf 9002857874867945439268) (lf 2885804043)) (node (lf 1466419) (lf 783712100156801052) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 909801897895477256) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9298289549712696230074) (lf 7231862342004387381256) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 963877534855512118) (lf 9002893906963499352106) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 927843783054671916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 81370840555540) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 9002677717688710758412) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682637) (lf 9663873040) (lf 1098979471933636664) (lf 121506840682637)) (node (lf 12027664488512300269574) (lf 16107765872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 105015306682418) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 9002893890470824935436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 8707773011286746021908) (lf 2483134469)) (node (lf 25841543503883) (lf 100059182366744) (lf 8707854110164899299410) (lf 25841543503883)) (node (lf 102158438020456222074355730) (lf 1117005965339295822) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 1062968272133914712) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 927848736091652124) (lf 9002956954059747770404) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 738667311078342668) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 7969822176946659196936) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 927848738507571264) (lf 7969822200036403380274) (lf 5838675991)) (node (lf 139101174472891) (lf 1135020364117164076) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 945846088077295652) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 6936723446222775697420) (lf 3178761) (lf 3178761))) (node (node (lf 516123) (lf 9150287701274697891856) (lf 945859282820808764) (lf 516123)) (node (lf 110514274869385) (lf 136354072559706) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399416036) (lf 891817742196850748) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 9002956940865608237068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 59927477723179) (lf 14362001432) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734814781461) (lf 1135039055815114836) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943320) (lf 5460866824533992112136) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956871) (lf 13423108140) (lf 7305739406784581795878) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 8043708243428550230044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 945832893937762316) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513899808129212) (lf 9002893888271801679880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 136352865214584) (lf 7969840217733447778360) (lf 1269787)) (node (lf 1564847) (lf 109962840408110) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 891817740720455718) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 8707628891700623392780) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 113259361976336) (lf 8117477227315245695044) (lf 1318945)) (node (lf 1053962173398212802) (lf 7600923351756606799930) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791)) (node (lf 3244369) (lf 7748371182666264117268) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 864780748316999696) (lf 6936804524210208047140) (lf 1122313)) (node (lf 16040452267) (lf 117661166649368) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 666607515869544456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 6124985639985762959368) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88520417976457) (lf 13825761358) (lf 1098969576328986662) (lf 88520417976457)) (node (lf 136352328261814) (lf 12482723884) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 860288693830090772) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 1062924286098735112) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 136352529055828) (lf 8117477220718175928376) (lf 18143888187405)) (node (lf 1630403) (lf 12482936890) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 945860936517435434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 9002839847275296391180) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 927851484065415184) (lf 1098986069003403332) (lf 1351843)) (node (lf 892997) (lf 9150512907644345892928) (lf 892997) (lf 892997)) (node (lf 7852679219) (lf 972886377539240006) (lf 7852679219) (lf 7852679219)) (node (lf 3211609) (lf 9002812830075578630164) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7748461254658811691028) (lf 155653)) (node (lf 1315075282931302404) (lf 1135017066924834832) (lf 8707773038774536716358) (lf 1315075282931302404)) (node (lf 7315628101) (lf 1135012667535818816) (lf 7315628101) (lf 7315628101)) (node (lf 16443662515) (lf 1062958376529264710) (lf 16443662515) (lf 16443662515))) (node (node (lf 1188963496839159814) (lf 981874338628845584) (lf 8117396144929766834212) (lf 1188963496839159814)) (node (lf 131403384938639) (lf 963883575726948376) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415315) (lf 860278797419986952) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 7231790284410349322248) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 16107462768) (lf 7453313361573549899818) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 14362001452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248788697) (lf 891817739512496148) (lf 17248788697) (lf 17248788697)) (node (lf 2023615) (lf 6272559594774731063308) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 8117513249515194957880) (lf 85837127663781805736280076)) (node (lf 5704818693) (lf 113262583201856) (lf 5704818693) (lf 5704818693)) (node (lf 1621361844068098148) (lf 1098983323848310826) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375405) (lf 7969840193544191967244) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3309929) (lf 7969876226739257507860) (lf 1335435)) (node (lf 8486322024707295297670) (lf 85764859985944) (lf 8707836091368343273546) (lf 8486322024707295297670)) (node (lf 925775) (lf 1117010368754810966) (lf 925775) (lf 925775)) (node (lf 1135043461982863588) (lf 990907373118521426) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624254603) (lf 89620667007004) (lf 8707745998485074772004) (lf 13624254603)) (node (lf 11289920815357227327522) (lf 1116978477548273692) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526426882073) (lf 990896930509520904) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366077) (lf 6936723444023752441864) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182728842672787832836) (lf 864793393975787578) (lf 909820590197129258) (lf 10182728842672787832836)) (node (lf 35738222026781) (lf 1080969471201902636) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 860280998322323492) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 6936714439023520940044) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719730829) (lf 79170474541072) (lf 8117450201319434911804) (lf 121508719730829)) (node (lf 113812943986823) (lf 136353267253326) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 882806688410271800) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 9002902897670079692812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 8707809040083765051412) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 136347495268376) (lf 8707854113463434182744) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 9298122896727891165262) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 120953259155548) (lf 16577880279) (lf 16577880279))) (node (node (lf 79174300680324) (lf 1116999920441557020) (lf 8707854084876131860516) (lf 79174300680324)) (node (lf 93696104730989123407855638) (lf 7896071240443822080028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 801717705861644300) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 7305757404690416893960) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 9002902918560800620594) (lf 12282159239)) (node (lf 1135012671898730652) (lf 1135043453861691436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 90166933577764) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 8707610877302113878028) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 927820693310373904) (lf 9002983988851651575868) (lf 1319067)) (node (lf 110514207752328) (lf 9150422830154240180278) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 990896933999181884) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 990868890815528972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 6936741473815424745508) (lf 4765048839)) (node (lf 59927477723149) (lf 109963377033240) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610181) (lf 9298239994716249522262) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955257345633878072) (lf 6936606350433440595976) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745222791) (lf 11677491246) (lf 7453331373773036159014) (lf 11745222791)) (node (lf 1515577) (lf 1080949679992766492) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 105012756545548) (lf 8389369947) (lf 8389369947)) (node (lf 1056879) (lf 8707773004689676255240) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 963883583041880142) (lf 7748515317645549535288) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 1116988373153251374) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 1062954526560845862) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 8707664920497642422284) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 136349106503696) (lf 8117513256112264724548) (lf 4362346521)) (node (lf 614469) (lf 981886979388637242) (lf 614469) (lf 614469)) (node (lf 1974385) (lf 107764958167108) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 6936723450620822208532) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 8707691946493453205524) (lf 155659)) (node (lf 10773348923200854310916) (lf 9150512881256066826256) (lf 8707854103567829532742) (lf 10773348923200854310916)) (node (lf 1695823) (lf 113263120121934) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 945866978798223434) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731907717) (lf 1134996725959720976) (lf 7231970443788607258660) (lf 9731907717)) (node (lf 1974447) (lf 1135020364117164056) (lf 1974447) (lf 1974447)) (node (lf 135804250415255) (lf 860290892048072712) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 7969660047360073564168) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 16912449603) (lf 7453331375972059414570) (lf 10134659219)) (node (lf 103916399583387) (lf 16912449580) (lf 103916399583387) (lf 103916399583387)) (node (lf 14765719712) (lf 945860935041040404) (lf 14765719712) (lf 14765719712)) (node (lf 8658067577) (lf 7305577262904345001996) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 1117012567442522202) (lf 972878681561825336) (lf 121506572230805)) (node (lf 109964384813188) (lf 131954281152576) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742763) (lf 882803389875388466) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 7305793435686459179020) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 9002893894868871446548) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 109961631989784) (lf 9003002010946742485066) (lf 12416508041)) (node (lf 184725470298128) (lf 1135026966287581274) (lf 184725470298128) (lf 184725470298128)) (node (lf 138554908754148) (lf 1062964968028889170) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 7748542328248197529636) (lf 13624369291)) (node (lf 133603213631667) (lf 13423050780) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510616) (lf 1062954524547579912) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 114852675792889672658288700) (lf 8707628889501600137224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85771907383428) (lf 981891933633462330) (lf 8707836073776157229098) (lf 85771907383428)) (node (lf 68723570860061) (lf 13422460972) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 882810541331480612) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 7748371178268217606156) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 702640709660016656) (lf 8117459208518689669180) (lf 8117414157133615939724)) (node (lf 118211393151111) (lf 16643981396) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 972882535221231672) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 909804097522712588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 8707836061681529323540) (lf 11074117765)) (node (lf 1053937981793255562) (lf 95663149137944) (lf 1062970465587101788) (lf 1053937981793255562)) (node (lf 48933972369477) (lf 9150666037728258162766) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 1098999263142862940) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 548908) (lf 9003074047650059616292) (lf 1171471)) (node (lf 135802102669491) (lf 963880281889751068) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 882810539720867852) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 8117414143935113560072) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759301653) (lf 1135014321366990912) (lf 9003001997752602951730) (lf 31337759301653)) (node (lf 532543) (lf 11677630510) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1098968476817285156) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 6936741460621285212172) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 1116971880478507024) (lf 1062952873401057340) (lf 1269911)) (node (lf 1663051) (lf 864791189650931766) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1062954528037240892) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 1098955282677825548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 7748398213060121411620) (lf 13355786375)) (node (lf 61026049777679) (lf 927847081589604376) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995510293) (lf 105014367084580) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283609) (lf 7748263089678137262088) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187857) (lf 1080971124630487086) (lf 9002857875967457067046) (lf 1187857)) (node (lf 66524816023577) (lf 9150548916650155622428) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 1098983321835044876) (lf 6241820701) (lf 6241820701)) (node (lf 1007711) (lf 9002956938666584981512) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 1117005970372755534) (lf 8707746009480191049784) (lf 14698111123)) (node (lf 9445602264933595545760) (lf 13423263798) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 860288695306485802) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 7305739392490930634764) (lf 3178789) (lf 3178789))) (node (node (lf 12953329809) (lf 7084387473004291375120) (lf 8117540277710028996676) (lf 12953329809)) (node (lf 6241738821) (lf 981894682815184960) (lf 6241738821) (lf 6241738821)) (node (lf 8657969257) (lf 1098986074036666436) (lf 8657969257) (lf 8657969257)) (node (lf 3375445) (lf 9002758786880050085908) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7748479269057321205780) (lf 1204357)) (node (lf 30239724199943) (lf 1080943082922999824) (lf 9003074066341757288518) (lf 30239724199943)) (node (lf 113813078204559) (lf 1117005970708299854) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415253) (lf 111063493050442) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1138699) (lf 107215269134360) (lf 8117414159328276348964) (lf 1138699)) (node (lf 1974417) (lf 981902372551442456) (lf 1974417) (lf 1974417)) (node (lf 1108004270019068102) (lf 891817738707189768) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846250203) (lf 9002677715489687502856) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 878307492667850806) (lf 8707709972986590625834) (lf 12013723795)) (node (lf 138001260109979) (lf 1080963973643681836) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 990896931314827284) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 8117234002149041668108) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 1135043458626453624) (lf 8707854095871248138296) (lf 88521223348365)) (node (lf 1630279) (lf 1638484) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 945860937054306354) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 8117450174931155845132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7748542319452104507412) (lf 2483101701)) (node (lf 101166211170440) (lf 1134992876326060056) (lf 8707836095766389784658) (lf 101166211170440)) (node (lf 102157552558725185994768402) (lf 963883575726997582) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 990910671653404760) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946296333) (lf 878307490923020316) (lf 9002920925262728740900) (lf 1946296333)) (node (lf 1089971177395601554) (lf 131951865233436) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885001) (lf 860268902083624972) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245805) (lf 6936804508817045258248) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10470203524) (lf 109964049014848) (lf 1062942977796407338) (lf 10470203524)) (node (lf 68723570745373) (lf 136352864600108) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 909832139095752740) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 8707601870102859120652) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 7600761199080276983824) (lf 909830485801779260) (lf 270351)) (node (lf 8486466154191170060422) (lf 136353804124246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 1098983324787834936) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 8117513225325939146764) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 9003001981259928535060) (lf 13221798021)) (node (lf 24741897609229) (lf 1638424) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 1080981565829988436) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 134148204068959) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723143) (lf 102265520603180) (lf 6936777503711955402790) (lf 5301723143)) (node (lf 135801968418983) (lf 1135017067730141212) (lf 135801968418983) (lf 135801968418983)) (node (lf 990912328639266970) (lf 909832137485139980) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9445872513900345131228) (lf 7748515291257270468616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846089) (lf 117661167542358) (lf 7305757431078695960632) (lf 48932092846089)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 860290894061338662) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 7748398199865981878284) (lf 3375385) (lf 3375385))) (node (node (lf 1564823) (lf 102264245534736) (lf 9002902928456405270596) (lf 1564823)) (node (lf 129207314800843) (lf 9150512902146787754038) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 909834889686761540) (lf 16175194319) (lf 16175194319)) (node (lf 3195211) (lf 6936714443421567451156) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 89619861700624) (lf 8707628904894762926116) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 1135012667535654936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762089264516544363790356) (lf 129755190755423) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153058410315284696) (lf 8707493781512778776584) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 79724190736521) (lf 12483584058) (lf 9002902911963730853926) (lf 79724190736521)) (node (lf 136902151184567) (lf 864786790262095916) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 860278798225293332) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 990866691792273416) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 117660831105108) (lf 8707755016679445807160) (lf 8043618171440365453450)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 891817740988891178) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 8117396131735627300876) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 7896071233846752313360) (lf 8707854102468317904964) (lf 319523)) (node (lf 6241738765) (lf 927847081992372288) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541484) (lf 945864786217418822) (lf 140753663541484) (lf 140753663541484)) (node (lf 3424599) (lf 8117333085738890510356) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 8707709960891962720276) (lf 1204359)) (node (lf 10847144912192639614982) (lf 9150548910053085855760) (lf 8707809069770579001418) (lf 10847144912192639614982)) (node (lf 113813011087502) (lf 131954818023508) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936101522781798484) (lf 1098989372571549770) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033517067) (lf 117658683621400) (lf 7453367401470543560740) (lf 5033517067)) (node (lf 32439284424723) (lf 10469343260) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108003719927611542) (lf 945860934235734024) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 7453223270889304653832) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 7453376411968333201450) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 109964048203820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 1062930883168428052) (lf 942115) (lf 942115)) (node (lf 2105597) (lf 6125057699778824273932) (lf 2105597) (lf 2105597))) (node (node (lf 121508719763613) (lf 819734300642705424) (lf 9003074058645175894072) (lf 121508719763613)) (node (lf 12027736546106338197510) (lf 16644636792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1062954527366152242) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 7453376395475658784780) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 9002920916466635718676) (lf 4630618117)) (node (lf 58827026571307) (lf 105557411594264) (lf 9003002015344788996178) (lf 58827026571307)) (node (lf 133605361377491) (lf 1135020364117213262) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 1062968266563772504) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720907) (lf 107212853379100) (lf 972867686445547556) (lf 86321394720907)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 860278797688422412) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180221) (lf 8117396129536604045320) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838659591) (lf 107215269298240) (lf 828760194950823986) (lf 5838659591)) (node (lf 139100906021021) (lf 119852807913516) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 972882533879054372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 7231871351402665394188) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 9664036880) (lf 8707809062073997606972) (lf 778267)) (node (lf 119310502125705) (lf 136355548954736) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957302051044) (lf 909830485197799484) (lf 131957302051044) (lf 131957302051044)) (node (lf 3178821) (lf 8117540246923703418892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 6272640672762163413028) (lf 1543577607)) (node (lf 59926403964941) (lf 16107044888) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 8855419057754612645974) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 6051162634893771505672) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745239183) (lf 13086916652) (lf 7969822193439333613606) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 8855364982673246896156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 972882532268441612) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8117459179931387346952) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 138551888207996) (lf 846777891995222072) (lf 3959660571)) (node (lf 1581121) (lf 927837186387722286) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 945860936248999974) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 9002776796880513089548) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 9664364560) (lf 909834883848290372) (lf 2214830105)) (node (lf 981897982089117834) (lf 9298023806540972556346) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 972885284470063172) (lf 16040911055) (lf 16040911055)) (node (lf 3260753) (lf 7969732111551181389844) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13745036271623) (lf 878307490117713936) (lf 7231952429390097743908) (lf 13745036271623)) (node (lf 11745419407) (lf 119860189937688) (lf 11745419407) (lf 11745419407)) (node (lf 103366625961301253300994070) (lf 860268901815189512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315055288) (lf 6272559592575707807752) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9731940489) (lf 1597524) (lf 9003074048749571244070) (lf 9731940489)) (node (lf 1531963) (lf 12885426220) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 860290892853379092) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 1098953083654569992) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 138551552344148) (lf 909828286778523704) (lf 33537050976269)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 972882534281707562) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260711) (lf 7231970430594467725324) (lf 3260711) (lf 3260711))) (node (node (lf 1368227) (lf 109960827142160) (lf 9003074065242245660740) (lf 1368227)) (node (lf 565261) (lf 9298086860234290741312) (lf 565261) (lf 565261)) (node (lf 7718199347) (lf 990900782491205702) (lf 7718199347) (lf 7718199347)) (node (lf 3227993) (lf 6936804515414115024916) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 7969822183543728963604) (lf 286725)) (node (lf 1315106069726666786) (lf 927820693713305616) (lf 9002920943954426413126) (lf 1315106069726666786)) (node (lf 6241689613) (lf 8043744292016778559552) (lf 6241689613) (lf 6241689613)) (node (lf 16577880275) (lf 1062958370959122502) (lf 16577880275) (lf 16577880275))) (node (node (lf 1188963496839159812) (lf 1080953530431176720) (lf 828752498369429540) (lf 1188963496839159812)) (node (lf 8781505959233624260750) (lf 981897974504865816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 860280996443275272) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 7305577260705321746440) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 16644333688) (lf 7969822195638356869162) (lf 3422724115)) (node (lf 103916399648939) (lf 14630469676) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832836769) (lf 891794096455729172) (lf 14832836769) (lf 14832836769)) (node (lf 1958079) (lf 6789068428839538032652) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 1135024764781297750) (lf 8707809059874974351416) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 12885590080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 860288695843356722) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 846753702739410956) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3342697) (lf 8117450179329202356244) (lf 1597579)) (node (lf 1368229) (lf 10469212184) (lf 9002983996548232970314) (lf 1368229)) (node (lf 647185) (lf 1135024767264325718) (lf 647185) (lf 647185)) (node (lf 1135043461982863588) (lf 115461539561554) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476787339) (lf 85766403620892) (lf 9002893903664964468772) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 100066027552796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426865689) (lf 990866691188293640) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727329235005) (lf 6936741458422261956616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981044251920580612) (lf 878307492936286266) (lf 9002920928561263624234) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 1116998268757737516) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 860285396368900132) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 7231862344203410636812) (lf 2105585) (lf 2105585))) (node (node (lf 6936696433977169445004) (lf 963849490866044944) (lf 882808888037507132) (lf 6936696433977169445004)) (node (lf 127008023060679) (lf 14362001492) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194667) (lf 891817741928415288) (lf 7584194667) (lf 7584194667)) (node (lf 3440955) (lf 7748542315054057996300) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 9002956945263654748180) (lf 10000343173)) (node (lf 129204361715851) (lf 138546786959384) (lf 1062968266563846232) (lf 129204361715851)) (node (lf 1089990970752647314) (lf 8855419053356566134862) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 1062970471157170268) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771571798154) (lf 1135014318951071772) (lf 9003001990056021557284) (lf 85771571798154)) (node (lf 93696104730989123407757334) (lf 9150449837458353291292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 860288693293219852) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 7453331357280361742344) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 1080971125838446656) (lf 909824988243640370) (lf 14429642887)) (node (lf 138551150198940) (lf 102266258800686) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 1062954526426628132) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 9002758782482003574796) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 79170474704912) (lf 990895279094595644) (lf 1319063)) (node (lf 972888033719779464) (lf 9297996782744185028662) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211023) (lf 990895278490615868) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 8707854071681992327180) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 7231889378995314442276) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 927841584031383576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933972254741) (lf 9298276023513268551766) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554777) (lf 7231754255613330292744) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706439) (lf 878307492130979886) (lf 7969840207837843128358) (lf 13892706439)) (node (lf 35737953558553) (lf 1134992876326518812) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 76972794044428) (lf 6241869853) (lf 6241869853)) (node (lf 1056863) (lf 9002920909869565952008) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 981897979403911246) (lf 7969876246530466807864) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9150666020136072118318) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 1062940778773078054) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 9002812825677532119052) (lf 3408159) (lf 3408159))) (node (node (lf 4362346513) (lf 138548129792016) (lf 945863680867319876) (lf 4362346513)) (node (lf 761931) (lf 927851487286640704) (lf 761931) (lf 761931)) (node (lf 62129856946281) (lf 107759119622212) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 7231871355800711905300) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 9002839851673342902292) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 9298086833846011674640) (lf 9003002008747719229510) (lf 15369281669)) (node (lf 5302214727) (lf 963883583377424462) (lf 5302214727) (lf 5302214727)) (node (lf 16309182643) (lf 972888583004946506) (lf 16309182643) (lf 16309182643))) (node (node (lf 13490004101) (lf 107212852920344) (lf 7305757420083579682852) (lf 13490004101)) (node (lf 16174669969) (lf 117653516222488) (lf 16174669969) (lf 16174669969)) (node (lf 135804116164807) (lf 846751503112175624) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 8117233999950018412552) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 7969840210036866383914) (lf 10403094675)) (node (lf 138001394393259) (lf 837769590141796396) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752254075040) (lf 945837291984273428) (lf 140752254075040) (lf 140752254075040)) (node (lf 8658067569) (lf 7453151215494289850380) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 1135026965952036954) (lf 8707836081472738623544) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 136352327729216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 891817741525762098) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 7453367388276404027404) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3260781) (lf 7453376399873705295892) (lf 1089541)) (node (lf 1515685) (lf 927827290380009496) (lf 1062960569982451786) (lf 1515685)) (node (lf 1728595) (lf 1117024662405972080) (lf 1728595) (lf 1728595)) (node (lf 138555110105316) (lf 1098993770618060882) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13624500363) (lf 878301993364799516) (lf 8117477209723059650596) (lf 13624500363)) (node (lf 133603213598867) (lf 10469670940) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384969) (lf 1062924286098661384) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 9002776794681489833992) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10470203538) (lf 1080971125435793466) (lf 990885383489945642) (lf 10470203538)) (node (lf 35738221912093) (lf 117661166649388) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 882795693293994020) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 85771570872336) (lf 8707755018878469062716) (lf 8117414155484147122316)) (node (lf 8486466157489772093634) (lf 16912449620) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194605) (lf 990896933730746424) (lf 7584194605) (lf 7584194605)) (node (lf 3375425) (lf 8707773006888699510796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 9002983966861419020308) (lf 13221601413)) (node (lf 1053944578863022218) (lf 12214255640) (lf 1098999263142936668) (lf 1053944578863022218)) (node (lf 64327403610195) (lf 9298239990318203011150) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 129755190755432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 1597484) (lf 6936741474914936373286) (lf 3154255887)) (node (lf 101717107859607) (lf 981894680399265820) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 882782499154460684) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 846751503716155400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31337759285257) (lf 113263120769102) (lf 1098976173398753330) (lf 31337759285257)) (node (lf 516155) (lf 131953073193006) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 860280998456541222) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 7231889365801174908940) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 1134986279256424464) (lf 1098981670956892220) (lf 1269903)) (node (lf 6107553867) (lf 1117002670965456950) (lf 6107553867) (lf 6107553867)) (node (lf 110620845065368920025317422) (lf 1098983325056270396) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293511) (lf 9003074034455920082956) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 89619861536784) (lf 7969759141945038684196) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 105558753935384) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045589) (lf 107764958093380) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283577) (lf 7969624018563054534664) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973577) (lf 1116999921649516590) (lf 7748515307749944885286) (lf 1140973577)) (node (lf 1405158271937331224) (lf 9298275991627431346204) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725718556701) (lf 1098955282677751820) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 8117540244724680163336) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 1135020366734786638) (lf 9002893914660080746552) (lf 12550627467)) (node (lf 1597507) (lf 12214501430) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 860290894329774122) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 7453313345080875483148) (lf 3195173) (lf 3195173))) (node (node (lf 1319057) (lf 9297996761853464100880) (lf 972885278631592004) (lf 1319057)) (node (lf 7315480645) (lf 1080973874617516096) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 1098986069003329604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424597) (lf 6789167512429386874900) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 7969840197942238478356) (lf 1335429)) (node (lf 56628540203047) (lf 1116971880478834704) (lf 7969939306820854759498) (lf 56628540203047)) (node (lf 131405532717199) (lf 1135020369217814606) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 111057654505546) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 13423370264) (lf 846766896878944292) (lf 2885787659)) (node (lf 16174817425) (lf 1117010363385823256) (lf 16174817425) (lf 16174817425)) (node (lf 972895731106496662) (lf 891787499385962504) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846250171) (lf 6272631650169745866760) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 927848737836482614) (lf 7453367404769078444074) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 1116992771199516716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 666609717644263436) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 702640708586242064) (lf 9003002001051137835064) (lf 121506840682645)) (node (lf 56630687948871) (lf 14362935382) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 972882534818578482) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 882782499758440460) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 8117477200926966628372) (lf 4630585349)) (node (lf 1400875) (lf 95660598984728) (lf 9002984000946279481426) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 981897974504915022) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 118760074444888) (lf 8121147479) (lf 8121147479))) (node (node (lf 3020038157) (lf 109964250284060) (lf 8117513238520078680100) (lf 3020038157)) (node (lf 1089973376418857106) (lf 136349911810076) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354006221000) (lf 666609717040283660) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 7231952413996934955016) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237015) (lf 109964250579008) (lf 1098971775352242218) (lf 1237015)) (node (lf 11658900734477227884572) (lf 138551887888428) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925283) (lf 909817291058266148) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 9002749775282748817420) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 702640712344371216) (lf 8707773033276978577468) (lf 778273)) (node (lf 8486466157489704943750) (lf 138552827412566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 882810542942093372) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506497) (lf 945832894541742092) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 1062930883168501780) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 13825064984) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 1117010363385823316) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305946681) (lf 1099008064269221996) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 105564055535660) (lf 9002812839971183280166) (lf 5301985295)) (node (lf 135801968418967) (lf 927827290783072284) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126020867820241050) (lf 909804096918732812) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131196) (lf 8117450172732132589576) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210772) (lf 119860190535770) (lf 7453331383668640809016) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 7084387489496965791790) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 882810541465698342) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 7969759128750899150860) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 105562780467216) (lf 7748542345840383574084) (lf 1564815)) (node (lf 120410416439435) (lf 1116992771199762486) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 909834883244310596) (lf 16175194287) (lf 16175194287)) (node (lf 3178833) (lf 7231862348601457147924) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 9002776810074652622884) (lf 13356032135)) (node (lf 11745452199) (lf 113263120072728) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 860264503768612872) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 9002641686692668473352) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956877) (lf 12886237248) (lf 9002956955159259398182) (lf 9731956877)) (node (lf 16711622839) (lf 109962840096812) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 860280997248581652) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 8707854069482969071624) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 119859854393428) (lf 9002902921859335503928) (lf 1286173)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 909832139498405930) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 828739304229896204) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 9150449830861283524624) (lf 9003002007648207601732) (lf 352291)) (node (lf 7315480589) (lf 7896134310629814681664) (lf 7315480589) (lf 7315480589)) (node (lf 1990771) (lf 945864779774967878) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 8707628896098669903892) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 9002857866071852417044) (lf 1335431)) (node (lf 12282355879) (lf 9298122862643030704144) (lf 9002956974950468698186) (lf 12282355879)) (node (lf 130855776895118) (lf 136352864600148) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724936103172250566740) (lf 1098989367538212938) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9597722763) (lf 117660831105048) (lf 7748515306650433257508) (lf 9597722763)) (node (lf 63225878470707) (lf 864776894657429532) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777753) (lf 945830694914506760) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 8117306057544056471560) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7748434236364146507923) (lf 1080963977066709046) (lf 8707755008982864412714) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 927847081589604396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1098983322371915796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 6272631652368769122316) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914386137229) (lf 864770297587499024) (lf 7453367414664683094076) (lf 103914386137229)) (node (lf 12027736550504384708614) (lf 16913072252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 1098983324385181746) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 8117459182130410602508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 7969939277134040809492) (lf 2483200005)) (node (lf 32438747488267) (lf 13422133272) (lf 1062964968028962898) (lf 32438747488267)) (node (lf 120410953375891) (lf 8043744299713359953998) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1098997069152944216) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 963877533110681628) (lf 8707836070477622345764) (lf 86321394720901)) (node (lf 31339772796951) (lf 900822190524940316) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961290) (lf 860280996711710732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067049149) (lf 828737105206640648) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838921751) (lf 963875884313002048) (lf 9002839868166017318962) (lf 5838921751)) (node (lf 139101174472861) (lf 138546787287084) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 990896932388569124) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 7453232280287582666764) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 819734300642869264) (lf 9002956967253887303740) (lf 778263)) (node (lf 119310502109321) (lf 138554572243056) (lf 119310502109321) (lf 119310502109321)) (node (lf 138554573168874) (lf 945860937725395004) (lf 138554573168874) (lf 138554573168874)) (node (lf 3195205) (lf 972854492306014220) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 6936723459416915230756) (lf 2617319431)) (node (lf 33538124849165) (lf 16643981336) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133264076869) (lf 9150566962934502342742) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950812216) (lf 6124949611188743929864) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892722831) (lf 119857706909740) (lf 8707691956389057855526) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 9150512887853136592924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 972854491702034444) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 9002902895471056437256) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 138551888470140) (lf 8707709980683172020280) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 963865983540953134) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369543845) (lf 972882534013272102) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 6789203536828359393292) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 117657408552976) (lf 8707773037675025088580) (lf 2214830097)) (node (lf 1053955576127045770) (lf 109963645714490) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 972885278027612228) (lf 16040911023) (lf 16040911023)) (node (lf 3293521) (lf 8117306064141126238228) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9739988966106397196292) (lf 927831143100301328) (lf 7453313358275015016484) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 131954818023448) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 666607518017028104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410180837560) (lf 6567707497755597504520) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10805715085) (lf 14362894422) (lf 9002812842170206535722) (lf 10805715085)) (node (lf 33539064487979) (lf 1638444) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 846758100181942292) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 9003074032256896827400) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 981902377450422358) (lf 8707773031077955321912) (lf 51129237020685)) (node (lf 1728707) (lf 136351925076026) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800420) (lf 990896932791222314) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309863) (lf 7305757406889440149516) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 963880281084444688) (lf 7748542346939895201862) (lf 1400995)) (node (lf 893021) (lf 963875879145603136) (lf 893021) (lf 893021)) (node (lf 16577896691) (lf 990900776048754758) (lf 16577896691) (lf 16577896691)) (node (lf 3277145) (lf 7231952420594004721684) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p36432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c201918e871b149c29292bc81eb4b348c885290a4e14942908dad01ea006c0118095071a146428d851d0bf217ec8c1913b0f8e459c2af85572106463c95c92cf22f202bc05291071ee600ec963876d0e5a1de43c0824504560bf486e82b905760874032917307760ed4248848f05c14b3e3e391670aae0fa48c747c781ea0f948bc80a50f8d1cce2948525048a0bf415b438d81ea0e348c7855722ce1ccc88380a3015e4ba295dc40707da4b3a399c38d231e156484181f30aae459c97180f5012a008c29f85290a4a1ccc8ad825325ae1db4396878125a23dcc05291790b1e091417e82ff25754b461c6918f0aae4afe1fe91668fcf149c2928459257d1cce39987c787fa3dca399c013014a03f48bc80cb07da06948c5438d81ea0e34841855f25a2459a1c6c3e922f24bb407a80a51ee600ec05791070b1a169496682030ac24ae40f980130a7e149c2b482090eda1cb440b851f06e60e3207ad2cd232214fc29485270a461f1c118908303e64b848b385570092463c01680f5200e00fc978822b21ba15a496d876d0ee61cb439988170fce0dd42c5851e8fcf1f9c8bc52f18bf217ec8c1811d22754bbe351846f0c391f9e3f383e081eb1f1c2948527259a4644118908325c2459c024802d020a155c8c781f30a7e148c088913b0bf603d43b6872d0f2a0aa417e92ef220e0944978827721b94bc629192cd23221f1c11890830a52149c9709167009200b4088913b020a07cc2fd853f0aae463c07a876d0e5a1e5415482fd25de441c128826b0ef215a410d8065071b45cc1dd838ca5df08c484181f3259a46443e385290a4e4b848b38049005a044489d85fb0a7e155c8c780f50eda1cb40899183102e0ddc2c6851f0ad24bb611590dc81eb07cc6d692eb1ee6081c13080f522b54bae0f9803b04c60832970d2cd2322149c29192e10eda1cb43f192eb008a011c7b9900707e2101c238917923164aac1f052eba5c21dd439b87c30462420c02183710f8e4b348c8853f0a52149c01692e7200e11c41c352e99ee60fc48bc52e78eea1cdc3e18371259a464429f8113230611641c352e18462420c02181f325c14b7602292dca5af07cc129820c81eb4ba40cf929301ea03023e3c5290a4e004400e87c725ae456c973855f22ce00f40208f73200e067c31780c0a5cf1f1c841803b1ee64b5c973915aa5c715642ab90830086459a96bc7c700d643740fa853f25c6420c02191670aae463c96b8261040d4b8e3e3806900ce00446d6855f22ce00f40208f73200e03f4060818b032a0762186c30d03b14ade421882c8f8f1f1c97192b6a5cf01a403380111b5a4b9a974c19901f703ec06052e781fa0304972c199031e0762971c06b21ba07d4970c53f04154b6e0fa853f0abe082c84147c780da45cc02c801d0f8e459c96d92df8abe420a96dc01d00b201b48b987c722ce155c8c7876d0e5a205c3c0877900d643740fa856706e6004496691910a7e14a4292821d05764b6c883858d04ae147c2fd913b05720bf412280971ee64b7607e80c48f8f1dd439b87c30eda1cb43e3856706e64b348c8853f0a4e14941cf838708ee11642229182a5b701b48b9856700d643743b6872d0ef201640fa821b04d614a4291824ca5af14fc96b52d98d4a187296bc76f0e5e2084036917325ab159c969c5e90afd4b362aa92cd231d4b461f78409259f45e40528f72a59b156c1fd91668fcf1f9c237845d2597462c26291828fcf1f9c41e92ab0c3a1a8c8c552c98e6620f430e52c78a7e0822962c5a503f214fc30885fb0ac2147c2b4822721b94b0e326814905bd4b0612e8255231e156484152bfa3064af62628446a5770adc89d52b984ae098c88380a31ee51f4e3e988510ed94ade1189082a56b14e42928392a567183434c82b6a56311740848128a55f154410652ad8c9a052424c52ab897213148c183770bf2042421c52a982524a9e3b9874f90661d3a1c7c04f071d21363ac881510994a961a881390c720b1c331879d10c6211209ac68d09ad04be09a8015025d4a861be92a0a5474a4c09552a18b4202bc1ef529f8a861cf439f872f0e6e20ec412861b0a32160294ec69706314a6e28b857ea533028c94bc27704994a560958023252603fc0605293821e04340ec52918b024a169428778a51f178420f528d8bc2108a838c25b20e11b7e1bc838c8dbb1b7437a86de8f9f204c3e7528b90a21f4a944c37907254a1e39687c6800f001c000856904354a16428881ea4f30de493c528390a21e02940c7330fcd49fe2b3839ca4fb1cbc41047998e661e623e4c72f0f9149ee1bc83908ef7214c3bd52798ab60e4a3cbc8510ef11e0e3cb88430f0549de0fd8210a4eb15a42c05273822604ca3a4c8350e91170e0a18147005916fe2e185230b7d49c60a28141005949be346926d82d2135a1b2c34d06c949ae053827904a118be044808d005918a631785250c5149a60fe82810491499e933844b08be4592933d16708a6460a8bdd26722d20fc48bd526787ea101c8b1526582ca05a41f04197831a065c0ec526385920bea104c1f3041149860fe852d055a089292fd15d0bd2457a92ec06f00e6076292dc04f072549660258132a4af113422f9040a4ab495492b8031006a3c0292bd2551cf200ec72d5255806600e401f8e5ca48b49547e084072489495620484051f79) (ReplayFast.packedGroup 6 0x4b12963c37d258d11263078448a2770df489d52eb8a9a4baa959c20125654ae61be92b88e5f0dcc3975357809e4ad21c7c379071d4a761ab929ca4df13e4937428786b60a1a124c1ff049109360ff824c849707fc125535586fa496a1c5c37907150f8e1be83e287bb0df41ee43db86fa0f6a16ec35905b90b861ac82e085c70d64171444186fe110218fc357063d0c661ab8318862f0d5c18b422583fa0892127c1ff049d49a60539268a4d707fc93542b184020ac215ac2010569110e1bf8442876b0dec1da42db86b20b6a16fc35905bd0ae610082b88567080415942b784020ada128c1ff04a10ede1bd83b687670dec1d943af86f60eba1d8c37b07610f7e1be83de87c30df41f0444786fe111a1b6c35506d949961be9264a1df0dec877531183fe4c4239bc2010e6d4b0e1ac92c2a6a7014c93c535182462eb29a7c1a3025d1d5e42587568ecf1d9c0e1534d80820e1a840d0810082042409492f7070d1fde40a87f68f3f212c3cf534b82ce069a9a4c61b070e1f0c41f50f3820e4cb27f3cfe721e509e613c80a704994d1e3a8883ea68b15d433b43938aae0e4a9a1c5b50b6e14f29a0c1710269478e0358077078d0a16384828503b143be03b8577076d039607280e100590e1e1b88386a04b4094227846908ca408a812d0ef08ba116481250efa07e11c48f1444586fe11127f3cfe71fd211c48774fe788ba11647f3533f83c20c940ae8182a67b11748f251e788e211748f347658f761d9299dc1610d0e10c426053398d1e0c621c8c04907214cde2e985d10a7921264258848a66b1e543de5333a05a47cc22891eaa66341548fb845b24794cbe37b86fd0da94cb61b88041024e4bdc1c344458c1e111287bc649074e126a879cfed21ee116c879532ba03e46fc22d91aa888b0474222532986fa168429e431b86ae0c6a993c05507254c9608984468ae315d42b88708854f07e4153532386fe044c22253218d1e0c6a3c0c71b0f014c7e1bf8444a63b159c03085812637020c98cc8250e7f204c39f53179f4a103c7d851d5a3aa103c8f05315819e09d218ec35706394c4e1ab868f06394c462d080af049d08460fd855d04214c3e2a28580a61b177c2ed853ca6171c9c2895307a60e05540a88f06a60f3dcc0a78f1287e74c1c1f98f9507de3f1a1f9d30707e60fb47cc53098a8a0e1a1f9c3f3260f3ebc7d584051f1d2dce20083fd07d6476a527ca4f260e2dac1768b72a60f0b9c1758b8e949f297c52782e914a54c1637e86f50cf94c0e1fa83f123e94c060fb809d04894bee0fd92fa8f87204c3e152ff821200fc22e92af25fb4a9c093475190261d4297dc04d04214be63688628a5ef1f143a9c7ad0ea54bd697a846f08ae3bb297acee908ba3be2979c0df083d4bc61aa872903e20db2976c7290a214ba62e48353019e09ca973c71106c508362a4803504194b8e2a6858d03ee025c975824325061db2970c0cb0e321c2296dc72925b54b7e0a88469024d1e564288794a5b707c428952d181be040a967d2cf0aa215348fe52cfa14a15248534449823a1122162c35105894b3628e87bea5970dec03880e9076d4b1e05283dca58b05a40b283dca583170c016816303b14af63d7878d90c61e3295dc1cb03ae040a3aec8590eb9032e34586890a79031e063801301954ae605283dea51f03a4947513b814a0f82416c3570d2e1e062e887088e7b0d5c34c87088e6f183c08e82b4836317fc29e863f0c5506be0d781c503611cc623881070251082e2a3820a8e5f15b4032839e8e5b0824351c0810cff1dbc28ec8530e7908360f98261041903d68c680f50cfe08d407a8ebb0cfe420c397853f0e6e155c8c7913b04121dc4398882d0eda1cb43c0851d22f2162c0f992cd23224aec883809d048a0bf495e869d0d461a948c5915b2572013c0d280cb068a07bc3948512a57b162c2f485b2a57703d475d872f0e6e155c8c7851d22f214a4291929925730fdc7b952ab82ee12e494bc69d09f944ee294852304ae4ae494b91068e6f03d475d867f210607cc397853f041603d475d9167259a1cbc28e917906ea464429f87750e6e1f0c1c383f107da11c47b9918b200e012c0d092e7025920860f9876d041519fe07a8ebb0abe459c397851d22f215641f7918e8cf719fc37b867a8e730694064472f806e00d496f91668a3b147429385230e5e0dc41bb91672306155c8c783e1098a0ffc8c547338e361b52397c53f0e66459c2af85572106463c2018f73009e1f1c3bb87390fd61cba3e3c1f304151cbe2f485270a4614741f084b9259a464429f85290ede1cbc410857f0a32159c2b4917321ba01dc016810507fe462c26291830872117480381a101911de607680c48e671ccc1fc918a8e674b348c887790a3a03d475d87330f7e1cbc39e87bd0e5a1f8c3e384b9098a4aac8c190070bf210e400583fd1ee6012c0d080c301da02023f3c05102651f1e28e85270a460f823bcc47108d61164803918b2306044c3f347338a7e149c291838708d6116496583e08a3b03d475d92cd232214fc01180a51ee600c428e916706e21ccc1c392bb0fce462a399c0f51d7602947b98031015e441c960853f0f861cdc3ba8733231e156410490828e671ef439688170f0214748b38371014a3dcc0579107258207dc04a8023259a46442c68733258a44ea28ec0a51ee6)) (q (ReplayFast.packedGroup 6 0x2e742158bbd156e07ac98584af176a2eb427b8bbb08624e9c5e08629084e2e942ea872709ba241c58585b1016e4e045bf816726a211047c191bf237a068480a847123424f0e0278392a7330a5c97f535186ae4f0a97fcb8f06622c2a8d1c04725fe00b280bd1c5202e11c48d14ab7920e2adc9cc8b8f27ea4d440f785110e4e1c745de8bc1066613c42d585bf23914d7602486dea6a34d449fa9399171e2adc5ce93d126b94d4626e8ab727322e3c0f08bc106664e143db876327ee02c49a853f98b42107a9fbcab727322e3c199890714be04bc5d681231e1202e458553f5818e4e645c78ab727a227945d68ab7016a241c52f812f02463c229a8c18926a2297a9f9c28b04994fc60238130a7df05a427b81aca6bb1c749ae53ed8a4614cc31553eb852a16fa9f4c55924ed4f9e1d28420a7cb12bc22053e38dfe17d29f0c12303014f7e3d684c2a7bb148c89d53db86ca4f660c293a18ec61eda317c4710c134e841c341658c12193a0b1c16302ca18ba9ebc0bf25814f561488b8ea7a7058c0b2802ca7a30cbc58553cf8c064c8a9e6c2d305694f2e0b39312a7930a4c5c753c78ab618aa9e2c6450e114f0e349831b2783182438453bf8b9a09ca9dec05124ed4eee2c093b9a4fa1dba34bc69706394ede34684f50db54ed60ae832503094e161999384a7671c9c288539b8b2e092a9c1c55b24f5241e4838295120e4e6c19089e50e4e07ac288938309ba13dc5e08bbb084e1a0c5d285d50bea297c14985a503c62e3c9d8c711275f0d949d6c6af275720f43d8490984720c12483d39b1212241c5de81eb085610944f28291173a2e94585809101be4b442d781a526b6063c05e80bf0df61c740ec9271178216fc17d8a4f175a13ac8ca53a98fea12029d3c71d27054e960f28a5ea7372adc9cd871d274a2ef414a8b0b13ca02cc0638427174a17542fa86d314be2eb409784ed02463c529d2d39b0e3a2adc190842b13ca4d745ce53a3809e1b7a9d0c7770f894e7e34383cf09851d661b1875902b14e7693882e0a7370d249ccc291052627942158bbca72f1a6426d53958096030a157c69302d60abc18f53758b561c3c278815f0d060f3c357937509854e4e3af875702ad1d6e402875a8ecf1d743b353918eca217a9c7cf5704c644b29c6c16109854e2e15582daa7130e8c29e45d78bae17d29c3c55707154e06342849f095e297c5da813b27014e163888364a70707ac27d8510a70310c442c8809100a1fd442a847f0dc61aba9bfc16909b14df62bb83b4a6f7073c081537982be13a49bbc683098512fe26e84f717762eb434184310d5e12fc9bac7ad10b94dce0f78510a6e305cc34c84d8a6df048c0c1536d87421084381849aa6d707849b4c71706c94d760f792ef26ba297a9b3c5c504e54d963a587b6a6c70d9413487890f694d8605280c8906f1ee441b535f817216bc134535d83ba07bc2898511093e12bc27a8bad176a2eec091813b02be10c40c1875f0eb61fd4402847f0dd213023acc7590f6d4d6e0d28510a6774a043e053338d06130298ac83d0d5d1da63e18768a61304ec0ab5303814e02bc20f52ff80ce01a40ec52ef89ba1442973c00f0ed14b8e0e1881ca5bf175421052d78a9e4d22957c5d50be94a961d0849aa533047430782b6a52b004400e8132a4ff20f4359486d8a9e2082435c04b25290a161ad82848e5b00d43964869a04a4cca433c03325bd219617592a490c71524977485989fe4cea42bc3f72605214e01b93088f031a2c3c0485186a64c52425c34d25cd210e0f992fe906b098c971481586e649fa409c03f255d202e2a892d6841707cc105473180821cc23ddc1ff25310a8e0fc82a2840b07cc1024367869a0d9a139c35304e509160fb8244848707dc12143d386ea0f4a1ccc37307310e7e1b9839e858f0d44163421d83ea087210cc1f50431086e0fa821a84eb0d4c13a426f86a609ba138c35304e1081e0f98206855307e415442a583f20a921b1c34d06c50d861a6836086bf0d341af443786ee10da1cdc37307350e761b9839c88670ddc219443b86ee10ea21ac3770869130e27f84c2897f13fc25f47358f761cd23dcc7bb0f711e863dd87a0838720540e14763902a1d8a3d6c81510151d2e40a874a8eb320543ac47778f5a1dda3a0c7ad0e811e6e3d6879a801f204c007481190262042400c81310011f7e40987de8e8b204c3a247e990261fa23c8c8350f211e2641a87888fdf212c3f747f590961fd241ec85910ad201e42c88068f4b21643d2478790b21e1a40cc8631031201643188048fe3218c3f8479d90c61e72419c83310791ffe41987fe8f5720cc3d547a390661e8a407c843101d1f6e42187da8e87210c3a145cf90a6173a3fdc8530ff51f6642987d8902f214440b472b90a21caa3f1c8510fc51bce43486f290c321b4379483190ca1bca40ec86b0de5206e43386f29033218437945cf9062173a28fc8190a3d205e40b851e8ed7207428f47699036147a0e1c76903851cd63b581c2801f1cd4007472b8e56003a9acc05325110c161a78304898313fc260447b8a0211ea23fc50108fd11f6280847c89031404240443986ee10e292bc46724ad09e60ff827887270de41c9533986ae4ce21c8c3790721496e1bc925aa64f0de4993532983fe4ca2990c35726414c961bf9324a603163c98052c586fa) (q (ReplayFast.packedGroup 6 0x267aa47c1511501507623b931f1b293646a4583570e0e075c1ac835b08424c9c94480110026005401780530092013c112852b0a5a09441ef82b9291e0fac6848df11aee326469a8d9106e607dc12a809700c2041ca46941ca91f339465a8cd11986335463b8cb9197e0dcc0fc810700c20274105948d801e1dd2a45c35906b652262bb80770449513e01f814f289d521e1ac835b07b60f74a42c52b00360892a41c59522755206049947f8036030aa3ec7770f8d51ee3bb8206a8f3055404154778c1208221ccc567073151d6262913aa8e701840788080a8e3120ca37c06d076951b6369946b834a0d12a34c1a506ae0d54a33c6d10689519632984690c35518e1ab835b0b2e0e4c0098250a8bf156c92d54598c0618926b2c35706b2355e08e860f05711e0e2ca85b8800b4adc2d94003800600141228783055135561ab835b28a12c5e59382e7162d354e1ab835b2735353e17482e71a47049c9a3861a99eb067c1a04cbd8abe4bea642cd4f19ea32f46aa8d571a460d5c1aa8231045e32146a9814f14a629441918a38997b353c65e8d571a460d5c37d81cb03a20d64382835528a635941178d530682293c0d486d10ced359638083570df60d5497d83410aba069436a4cbd86ae0d546b283431aca355c6918d69197a33d41ab81cb03a20d54a2c544b8c0a0aca6b2cd571a4635a465e8cf5289635540be81cb03a2069c1aa8d651555512e6b48357039607441aa945e9acb355c6918d6906ae072c0e88d551aca069c5548323153935a62ac92fa9acb0d5c192832f15f5353e6ab8d2300a2353c9f48d649a9f353ca258d6906ae1c0437d83550b4a518c6aa86d70d4a2e4455c83251701518e6a78d5186ae0d541a04d4fa8960d641ab8b8f1aa2355c69180510e021bec1ad835524ee148c2ac824b1aca353ca3181a30daa0d0aa31c5a51ad21c041ab86fb1aaa1b5c35282ff1701512e6ab8d231ac7014410847438e861dc26aec35906aa0bea6adc41f076d355e6ad8d630a8e512c6ab804304161dd43b9876f0f8620cc93e8d5ca8c30d641aa945d8ce20bea6b0c1a124b135766ab835906aa357417d4d5f8d9a18a26aec3871ac619442c085850a3217941fd8d651aba19c46b486190d3a16fa6aec6fb0e0a357c33a844d08be15546ae8d6128b7180c366862ca897356ca25945b1aca358c2a38d5b06b20d5401a820b0ede49f4a2685e90b09516e1c98053009e0d5c0e581d106aa516ca2e8d5528bf1b4c0d48340a8bb33d465e81cb03a20c840be825f034e2a72a2dccf5197a0d5c0e581d106aa514ca2ccd5528af069c0be945595562aa41938ab8a8a70d5c1aa8342a8a3028c124544f824e4a9c105544d8ca20beaa25c233190951262b38061073d511e2ad8390a88b00fc0939443a54e1f1aa20c567261d50fe1ad8355053150de2419322a86b011c08981309ab70d641aa8d53149e50d4a1b82030df61c146b1867d046a082c3b7927d1ab6355ca1ec55b28770efc1c84d5b86b20d5452786511ab650e61ac835516db2db452a82e71705356e1de930f0ace356aa1bc6fb0e0a00bc01a8043190a355c2ad927b077e19f2a1ac35906aa354c52794338df61c1433b5431841250be30d942d90661dcaa15c5fb0c3550a63678342a84f180c9925403894a500aa12c34f0d0a2062a11c79d0f5d508621883cf09be48629e0c60d2781507e34286aea83b00fc102541b816a077c0c254198e4e4dcaa0bc1ef26155056395874d024d504e0e684daa7130f549c45411810619fc3e3540f82e61a6426b540d8e4619e2a05c0d901b600b29b2d36506cd4bb60f892eca813192c171540783d6143aa02c1ef0a25500e09d863708fd0b1e17581390c720b1aa00d4012332195c92954018ca619648ce53ff829212729fec6370cbd4fee1f9885723b6102491553f98236045c0ec53f7a44a3f041f891f0a48b49148f653f58e221a0c27293aea7cf0d5c0b381d8a7ab13dc28853d181ce17549f353cd82ce0c72930d26127994f2e10f8286a7534ea43d953c9849a17649fc53a58bc203a4210539980a604c29c9c0a30f0b165c12641b58b920c8c11c82670f0a1e243c687b504e606d49b452bda57a09ca9c0c33d27954d4611c832304ce1e143c4878d0f6a09cc3728364a5ff181431551bf839e09e418e4bc1808a03025dec5550c4d2eee02f821c976b167c1274bad8d061aba5d2d39303112e760238092971f04441584b7f8292126a585c37f06fa13523c7c23925d21e3c1824ab78dea1be426c81cf083d297e9c881848f1f1e943c749e5a7221ab2260c15f098112fe09d876688fb2adc23e84bf120f07ac9d944bf897e11f455b81eb274e14445e0872925fd12fe5de847d156e241c5d68a5f0d3a16fc2d584eb239111f655b8b7f13ca11f425f939914bd12fe55b84bf14bf4e9c5e0485f8baa0e8421044bf96fe279455b847d052e2e3c3888b0b0b62137427b8bbb0d064e949d7447d956e2dfc4f293a7178211f4585833127a911f655b8bbd274e2f0427b8bbb0d0616ac3878629175a2dfc4f28425174a037c5ce84dd120e1abc42e885f0f5a1ee42df91d108fa4b6c8e18b8f089e0d940d984c088fb4e9c5e084f717761a0c26e86af10b61fd45d6849f095e297c5da8431027612fc23e83cd072a10725bfcab708562ef49d38bc116fe2c2c19893c896ff) (ReplayFast.packedGroup 6 0x158e17d8d2887a3522c37d83590e0a0d6c1e88b971c0237447048371008632743288677045a32543e387750ede1f0c93e8853261e116423885631bea34141128113002204c264ed48b06b20d5423e865505f6369a5cbcb97193a363c1ac8355149e0bec6d84d8f8df61c1411486769abb11c48794c9d993a35743288d758086363c3e34d5f80c2020a64ec56700861bec382867708fa08ac64e806119631f1c3b6876f250e49f41ce84250afd3276658865519152e5e37d87051bca37b4a508c91045a368c33b85a98caa11f21e8d48b29462e5c01f86110b4e522c1b885a907a2380464e87c70eea1f0c4298d5308ce11b46ba8df91bfa357c6dd4c9da91652d21e8c6110b5232741e8803f0aaa0d641ad8ca900d608943e3852d0eea1f0c1c3846d0c5a1b347214c9d820e018464e8c991b6236ac996846708da38dc7218d5f8ce2357a6d5c35906aa054417d86711c6d326601f814f28212e5e30885a7291652ac2d494ad00f6326464e8d19172e51846d88dab1aa636025cbc1d50e0a126c1e38e37172e11e49e78e269b5752bc7238dc8993b010c1b8855506b20d54a4387c7294e1b343b7885324fa510432882fb0c56293c3018daf08a636aa64cc07b0c2216a42aa948b06ae34146a98d751b760b94a308e05193a0f1c64c4dbba916369ca578e471b7552be1ab835906aa0bfc5bb8b6905ce2942a56d48b295e52b4a5a54af845632a2a56c3d12955326617f8b7887a352dc02183710aaa07cc38081d106b20d6c3e3876d0ede4a1c93e94410ca218a431586cd0a5a17dc2998603044a205c26b8059003601ac1ce83e107a23262a55d48b294737446f294ad2943159c1ac8355006a1f1c3b7927d0b02194452782fb1b45521e2b385550f8e1dbc93e857f0b02179432894298b72189e29986269c8f1b3ca294d318aaa522c698822d1902018401b8d430ace07543829461093634f470286cd1a7e117c1c387bd250e0e7c23c93cf1a7138161ac835b0c5a14b41128d6b802200740984c9d8086522c36786cd1b9236ec6d08dc528c2370422f8387294e08b464645a9a97e522c6cf94b31b36327402185a9041132761ab83551aa635ac12994291b1116a62aa87750ede1f0c93e83872882194431586290c061b346ca84531b31169e64e948b0b4e37446f28d2d0ace08ac64880350f8e1dbc93e85810caa08a46d145a7993a522c2d394af29560fec6a380430b5232b41168db30f8e19546c7c76f24fa51022d4c0430ace17ec0fc837100c25284a539287102e0e1c1ce846b08b210341e88e471c56386426294868b4f32742d38d431b36010c6b294a31c4d169e1b8948b0b4e34c46c78e0503e6010c6b28df50bf211643e3876d0eea1dcc3e1883310a61874a5b85a9102d169ea628d650b4e351c7158043294711643b4c6090f8d169e6b2856706e20d5c1ac835b0b4e34e42fc845929460894295852d0572008c088825119e2349402081f70b1a1da41c354a386e20d5c1ac835b00b2006c00e806b05723204299885304a21ef469281f72945169e02181f30ace0dc43e3886d0eea1dbc3e1927d070e51042bf86130b4e205a64ecc9d29855326030814f0105531e22d8608a98b53046c554c3a97a52fca60c3fb1b3952fe1ab835906b60acc158852d003a0892a5ec35706b237b4a258d8aa9670d5c1ac8d8f2896382264ecc9d1bca52ae6a18e4f045632a4a55840919c952aea5583ef1c2952c60518250a957522c700806100860d641ad941d1b02095ca58820900221db41129287295552c6a0e8d8104ae0294a458e0100c2010c11482091b621dd439f8081010603b40a78405018634640d08e42a95714ac2b192b9081a0e7264ed4ab29623274a56c22b1921327664e822b195932761f794ad283a32742c694b2993b0fbca5694bd0bee17f464e54ad8456326264ec35906b608ac64e840508123294a568c76a97b010c1b894b703f21daca5dc777041552e63b58777041152dea45835906b6158c2b3822500d63252a5ac22b192952ce1158c86a96352ac1158c80a957522ca558dd1295f0fec70254aba95634b41fd8d46a95b1314052844707c200742958224a957159c030803504161db43ba876f250e1cfc93e94a9902a0204214857ea94f00d42b3806106b60d543e287bf0e8249f4040857f01da179414c54a1806a1db4105541d86ae0d6c6f8c5a1015e09426c8cc8529160d5c1ac835b1b22148429f85230a4a157c2ad8557044a016400d801d00d6094415c94a11be238247298d9f1a96395c6c283730ace07e401a858d04ae08243b69287102e0e7c2fe8477263e38ba6f8c35706b20ae41ad82511be2363c6938d9b1ad636741b9856703e600d42c6825704121db49438817073e17e4a0e4df18e0e075c6f894a71c9e10841ef83e91c29529e1b985fb03f20d5c1ad82510ace529c9438817294620546c1840d0b160f7c6bb54a78eda207c2bf94a50bd2351aa52c0350415528e2b38373294537c638381d71c0a10841ef83e91be1528e9438817102a163c2c6840d07be3862a50ccb1195a32546548c81190e32242c683730ace07cc12b85fb102e1db4103549fa77215faa4ec58d102d526e008927aa9331d4409448218e562082a4bc22500224a226c8cd911909525694087cca777151c9dd820aa92715443e354918cfe08224cec99d05d2)))) (q (q (ReplayFast.packedGroup 6 0xd5c1ac835b16de2dec5a6829f298915f65b0829b039607442be8ccd198632d40d380430aa634a4104876d0eea1ddc3a88d7a842f0f1c0fa835706b6085a6bdc10706e20f1ca6382bd198e35ec70e82ff1b2a32fa70ec35716f6048c5284d95878e07d41ab835b06aa0a7c1928b49042f085c10a876b0e56161c04a82509af70d641aa8aaf0e62119c676945d19b9350e1ab835515f62bf41928a9c9a53094c1308cbf178f354c674457d96c20a6c2be8bc704a634a25e3c29b1b160d5c6aa8bc71ae134a66aa8d709a4f05440414cf18b2a17023b4c5530ed132062a9804304a651da2bec57d06ae0d545b5cb7b170e0c8c581457d96d633e42388d9f08b63654301846d1b32154c02187c70ede49f42be86cd298115f61e386290c5a19442aa8d9b1b3a15a42f4857c96d70f1c1ab835906aa3204678845b08e211b42338d27057a2daa693cd431a520fbc6934d4b864e2bf26a1d4af1b0a35ec6bf8d398aaa516a693ce571b6638ac71d8d830c0619c469394b09a5334a4a0e94b11c3a383c6d485230a6619c43154d299b0a35ec6b68d7f1afa35dc30194750ce2349e291862a9a4b19c43144cf19aaa33da640c35704a62f1e17f8afa96d31ee44274b6185360d641aa8d271a5a32e45b08d29178e34e46788b6908e2119c6a5945d1a792da66958d2d06e20f1c1ab835906b60d546aa8d2505fe2d1c5b48217046637e46a18c8110a61efc93e8d3f85f619442c04d399972012c14d8d2d16c22f1c6958d291a4e0d5c6aa8d2505fe4d242fd85fd1a9634e4a3081131a7a2dec099845f034234fa9a4c357178e34ac14d8d271a5a32e45b08d291aaa349417f835904662de4a148df906aa0f2ca3082fb1a9619449a4804b28d552f6154879b0ed534d638a865f109e1ee41b34be58e2a0d9a5e3c29b1a4e34b45b08d2917ca34e465c8bc706ae0d541a18341034a49bc69f94bd1a8e520c69a94db89762ea2a5ec7010df61694a6e86d497cb32e4a5e8cb9178e536c41f94dd1a9617ec5f254dd86ae0d54a6e54db86ae0d543a894db1a9653761a186d10d9e34fc2028d46a9b70d5c1aa873102ee0d025f2c54f06ae0d5430e869d068a06941fc8d3e978f537422684591a7a51846a54b6199722d845e394db06ae0d54a708cf108da2f92a70c35706aa067c1a24bc7a9b6349c1e382bd06ae0d641aa8d2b1aaa349417f8bc3178e0cc458754db9a4e536c69583c7057a0d5c1ac835516d72da45b5832315f1537e0259272a9b7536ca6ecd3906ae0d54a6e8d3f034a0d02a6ec46d297b33c402594bca9b711642298d4b0da234fa313c5230c4d531e1ab835906aa2da45b58325154d52f60cf9272a933044c6b0546b88b211ac69c8d3f034249ca713c2ff14c52d8669383c7057a0d645b7429b9c4e0a6ca5e8b6119712f96a358d3e96c335941ab835906b60d541588b8f0566005408280230a6618141288d2529320d0c69c8d2d19e2116c38083570df60d6c1aa8341034a49bc69f86d5290634d425d8be516c208e459e54999a9634e46968cf108b601042fb8d2b298e52642d38d46a98f1a7430e883f01921d440bb92b0a97b0d5c1ac82b1056600542929276a93311c4020835706aa1a9496c8b81172220fc19294989c5f1e5c10d429b8536150c2a78de485370a6c2a294da85370a6ca5e4e27840637e4a6394c31c5e359468c8e2708b61da60218768a9b7512c72954d9802a535e01180c4a9ab011404994d380360312a40c0452901534600a94cf8046030aa66c0152997008c0644bcd85d60bb45e6544b86ae0d64a2554c79c5e379296cc45d0bf24b62a62c2170482205aa61c35906ae2e3aa5ad47d1081169e29285a6a9630d5c1ad94b09c5f0d5c1ac8b8f1c5d52ce32a861a9c5f52d46b2835706b238bc6868cb529661164a258d1ea97f0f1c109807b046952ce0218371296631f442994bb0f8952ce02183c70ad20e1c3df927d296552de0218609041538bea5a804304161dd43e18e2f08e20e1a717c043041635941ab8359298e512c71754b59aca37641bb8ccd078e15a414d81f506ae0d641ad82b1171e0acca5e8105004634042fb8533007e1174128820b1ae21db43f18817087216342c784b91bd2520c6ea54b38afe17941ad835501fa0a62a57c35706b6165ca5854ad8eda1dd43b792870e7e49f4a2054a180c25282a55c56700c217a4a54c081263215faa53cccd04aa35c2a51c6590b015286207839c80070bfc001548ba91600dc0188ccca917324401e8c76a90f32fca0e8cd4a90b159c2bf544180c2159ca5454398c064c7aa14c043006e32025e4cbc905d62fc2966c0ed018543ce04b80991ae250746ea4c85806e0e1c9668080878f321411383c69c6f041c67d4e09806e1f143df874124fa020c175930e9c0b19445274b1185d60bb45884e018a5617026c8c35706b20d6c12594850491357e39f8d5e878f36441e38df99bf2151c2a28d2c9bf337942a98d42878f36441e38c849beb14ac2dc4dbb8afe17942de4dab8aaa50a26d3c5211b1f14ac2de4d31909a055a64ec6a70c3932562ca92b8972f18942d3c5330b81158e2aa86cd0c490f462628440878f169c1e88d2d172e158ca458c95045a34c43388c8119e234f41e3815114a932561e8948b045634a41e294388ac70d641aa8a4f0ac52e5e6a1835906aa352c6c7847d0caa) (ReplayFast.packedGroup 6 0x156c2ab8389172a2d2422e807d1dfe100c73b407d8022004c0178b4908ae114422e863300fa3f3c22e853f1e6e148c2b582090ede49f42908cd90ad608243b692870eea1cfc3b7927d28823e941da84770fc6042421d84b907c20fa47d8456b8212095c1308f5d1f16093c17e83070ad63d9a03ec011002600bc5a4845d00fa100c866407d8022004c0178b4908ba148c29f8403106a08243ba873f0e8a03c40438081001201f241ac109005e004c12f825523a244e412782fd060e45442b5c5fd0ad60aa203ec12300fa02ea319c5230a7e148492990cb1f9a3bf400892eb0eda1f8c3cb81f3021200bc00983770c6643ec02f872b012e026489b923107c212e441a826b043614642b6843b242611dc1da483580260932319c01125d61dcc3d187750ea21db43f181f3021200bc1bb8835044a0aec114919b029e0bbc09282f103c21c540be817906ca1ecc3db88490f5a196c37486370c6618d421d88170b16130a41ac26b04ee20d489b4b49969232d474984031cb532d62918521196a0fac2018d7a9aff05a426d4d7ba0b63f8481d85f9294a0f841ef876d0eea12e420692870fc61cfc6829031076a11dc21d80f1001602026a8c2bb056934e638e86d6996b148c29f85211e323c0478d844f294a1154789876d0eea1dbc78a92870e7e49f465a94411e1932d665a83b3076a122c1f48f0f07c2133420a850703b134a62b4805f043534562018ea09a1b1a740bb84fc9a1352ec3f54d058ace01841ce4cfb8ace528267cc569177533862b3858099b314649694cd58b563072668d47d0fd5329621b861b178f11dc32884b69693415c2018f16968f4bf49754a9b8c9a4ffa472c01b07bd23661d783b700da0f2a453c03b006a399a120c10b05520904104482180961deea65813286970d2c661456b84821f1a1a5c34b199215ac670855300860f1c4539487104233643018d8908be3374a309437198e334415e856d00ca1f1c10e877b0edd2086229810b1041229e670870103a20f3426c942719b2114ca6d456b86ae0d540d194668697154c0218d2904121db49418795069615aca4388a728c2337422f844d19c233643018e1d07de33a2453cd290086154c104876d25061e541a5856b197e5074a438797078e1c0437d81d10e0a331c15e88a7054e14642fb85fd043a3364032932519a21364a1b83ef19d219f42b148a7878e002c10e856919c915ae1e382ff260233542b582bd198e518466e845f089a338466c86030afb1314992456b854a0a8c28d800d04890d2e02185531a5208243b683711af632fca4383ef178d0c0e41982a90e620cb430e42c38aa60a7e02187c6847f0d5c1aa946c84332d8414d857d0432362c6668d01007e041c6528ddd047e0a7c3b68df90f8d0a7e1e387970f2a0a9c28c85f70bfa08746ec805f00ca32446e8804501fa120ca6b931e84831e543b6423f96c233e46ee8ccd1aaa35c414d8d8b007e31bc1e381f506ae0d2c1ad8355057a0b0c6d1823f048237b433888e5168e2d24314847d06060a7c36787151bd2197c2a6858d108a1f1c40c876d0ad6205a120cd551ae211bc6f081a508de37841ab835b06aa0d143698de904ae2a6c0918a36847f0a6c6c583c7057a368c6668d551ae2041c5b0803f064207d41ab8355042a51846f685510bf611bc3e38de10eda1dc40d28795256e0d14154869d0da60c0411f8239048237a439585b3114e35fc46c4cf9999a33e41ad8b4c994b33341ad8ca5169a33e66aa8d7106ae38ac5bd4ca59a020d5c1aa846908c637b469c8de0843315f45b0829b078e0d640218553194a330c65a8107043232fc67c8cc7057a1f1c3b687970f2a0a9c28c85f70bfa087466c805900be019463b8cd119f63374233815314d133ee1ab835b077a120c1da931f0a56008c1284cf999f211b4233847119c2337467b8cec99f30a6c6618219197e041c2a9804306e20d5c1ac835b16de2dec5a6829f0f8e1db43bb8216843308643b44821878e0d5c1ac835b16de2dec4108b4c8433041c2a9804308b611b4233847119b2338466e8ced0c0608646638cf78ce24be210cc3c7057a1f1c3b687970f2a4a2c15382a30a36146410c821d047e016402f806518ee33441de84830762110420684b9098a0f4c66a4ca586ae0d543b48ca519f211b42388d991a72367a652c76919ee329467d846d1a3133ee3b48cf7194a3464721847128d2394a652c3c70ad2329467d8d151a0a51a468f4d058aa6010c1b883c703ea17ec22c87c71a1a1db440b85870b1e51d46844cfb878e15a42a9804306b211ac22f8d1f1a22518467d82bd0f8e1db43cb879504320874a5f800b00ca31f41518d0504720ef45894ca58aa6010c1ac835508da119c23887c70eda1e5c6a881a51c9638cca2e83c70ad236bca5f82bd194a0874022805900ca37f407e83bd012536160f093da9aff078438b93da99ef35541ab835519ee11b42388d7f1a723612410c23f1041395e2a994b69c5708e458148218aa6010c1b881f5042a20826c4c55300861f1c1b88d889b9f0af46d94dc5a88604a267ec10b19f936fe2a98043041136266bd876c9a730694a334cfd8bfa10e22becb61053615f46db8cc919fa0fec6e64cfd8086154c6c48cfd0f8e1db41b894af1ade35ec22d846d08e236fc6e28d391b9d38763668d958aaa18b26bdc3c703ea)) (q (ReplayFast.packedGroup 6 0x35ea453c043114d4f560f593d4a70b07849c253ef83d64fba429c37110a5204e0f98812a9b708040ff94d78686532e1a494c982ce0c7aa63c04f26c1510e22e9442a98b153c1c354c1898a0f8214fc545053d2dfe3268b7e858b18e416254bf89ee241aa5ec1eb0a1952e603a83b0a96f15bc1d9407180e20762a58c22105c152be0f480db03b152860838dc486970d2c666549da7820adaa49c0df03b151b60f28156913f07f41bd85770195227644e889f0a79265e0f081e703ca265aa35caab170e51a60918a52a8cf168405784f907c151962ec853ca8c314440e281c909b21bfc20f545d815a13341f0545b8df21bfc36a544f8e3219d29efc4e50d062eb49fa885d03664f7a9dac1e127694c9e2af9326a88700fc73c54298bf60a9aa13c1092889371601f8dc4a8230c1c16f53ffa7fa1fc442247cf8f9e1dd29edc033299144de2af8055226d4efe2a3944f001632629d7d49f0f8d4df601f87c6a6f7117430d5349833e04ba996c041070e1ef43ca8107054e0b1c9965347807e049a98ac1a1025d4bf63cb873aa5f3012c09852eb81460932969c5970f754b263a087d0a57b00d402f9410a56f155431552ab8aae0e3a954c81f0af54a5e2278c56a26f0ee493d41f783ee1504a4e4efd821617f4a5e4ef9852a16ea77ac023002604b2779c05f0e593bbe14c8229050d3aae12f8eaa9dcb103c74f4edf8ad215fa76ec1a30da60da41a44eaf8b2e16ea755c5471d4700ec1044e9f80ca15b41ce4e798bf239e49584e91a5921f02700c5211c013a362ab935881ab148c94440d181a2035439546aba7561aaa743c55d25f539fe18383429cfb0c1c1a04e7b822204c273cd3470c39394e06b93be9c971fec3df4e4381ae173495e4e2b8e2e0d826fed491010d1f9e08887e6860717ec08383870f7a1f143e087950ea60c0a224c37f089137e62ac93bc9bc316541ed4ddd80da0ec26ddc71d09f6501a6ccc69902e60c72684c7110d064eba651c07726f931ee390867c96931514a514755a7f24c7a31ac1c526f518ce2a19464886f1d443f48127094a10da2e5c2551d5905e6299824e827b0124029813d1d2a05e42018e92897b1c8433a83978e0617d20bcc0550092014c73c807d071600bc1cb844f08aa3a3474783b91d0e3a442b384bd1cfa05e4741825f0aa208243b7927d0b2e36ea25ec0530092113c74683b91d0e3a442b385f900aa39e42a881f3005e0ddc12a94b90092014c01780551cf2113c7468e9107723a1c2b384551d1e01f400985870b1e3a241ef840d0b821b4c741880b0eda1dbc943927d073a019473d85510b0219541148e80872f17e402a804900a639e403e802f002218cc73e8755072e014c024807d0b821b4c2008e8e872f025c12a85870a56165474483f51d1e1b4c1cb84bd167d0e5e74485f90aa207cc25c83970eda08221cbc37725161f8c40b83d3086610341cb8477076e3a1a25ec3210b4a17e42a881f318f631fc1bb8b3d097a08243b687732506205c41982430c36172c3868635262a20c23aac0550092014c73c8e7d0aa200bc741880b0ee620cc30e869d0b8216541f58e888c67015402480531cf2154403e802f002610bc2cb86331d120f8425c87550fd61ddc5a48e8304be08225a4c59702f2503c12747558b2e17e467e8e7f0eaa3a0c183824e8eab165c2a887548c67165c2fc80550092014c73c855100fa00bc3198e830eab097c10487731066187434e85c08c6705e41fa8e8e82f31b4c6e8413d80fa012402a802f002618cc3aa813d02f112ee25a930a82f305e425d83eb1d391d3e32984a8897711742fc81090b2a0f8425c84390fd61d4c0bf8d091d3105fe0be92b082f3012402a813d02f105ee34684d282f3100474f413d88ba17e4084807d009200bc0f98551169204f4958874d0e9e1d443f18773107e10e4409861d04aa1a742e085970b2a3aac25d8ea8827b2d242a881f308ba17e42d2810900fa0e2c024802f06ee05f40bd817902fe329c6518d991ba23aac12a80971086204c3b687730fc61cac4198437087204f430e861b0d061c3425286af1dde21741dc81c300c63b726e8c5970b8136662a881f30d3a187442087770172204a5a4c02f169134562cb85bc96932d24a494cb584ee1e125a4c55108ba17e40848b488eab18cc03e838b00920154017842f1d463bf42a38cb508a24bd477983b91dbe159c3aa8d7b0ede49f468a8dba8eab09543aa85971d5d32d60248efd00aa3a8c319807d005e32d26c4c6490a7935ee2a38208996b151c0848cb51a2b165466cc3eb1dcd32d665a8cd91da6100477c8d098da6170266cc17d2552082265ac75508023be2431c59507bd1d5612f85c10da63b4a319c049005e004c319875510c52d1e39385f490c701540248d148eab11742fc81090aa21d5477d92eb0eda1dd43b987e30ea220cc21c92b110c6187425c8177252e3bd23aac55108ba17e40848755168e3bdc1058b498eda1dd43b987e30ea220cc21c92b1255618725a3c1f308ba17e4084817f25621d343a787e30ee610e440984b9097609547728ead106b16841f047558aa211742fc810925d62d1c68487750ee610dc21c8751106604ec958946510c6187430d817b02f21a7c32a81590eaa20141fb84c28c6701242018efe8ad7150496a93b9041101f6027804900aa014c01780130022) (q (ReplayFast.packedGroup 6 0x183caf456058a9a1f1a8e9d1d31d3e43c2b01d287103e4b52b00c54b259d2c66881825720f92a865508ac1163a0ca45ec4b11962228f255fc42516552a86550832f064a2c62550caa106462afa5e5c15d1b0929161758bca94772c4451d8a4494533de41f5917e90af28a442b55ff9f0e098c84b55fd9f12445412a90988cc31c543308366abf71c1cafcd3f9088506d62d781b494530bb451455f7802e009406455cf83de040aae6d5cd2b9e307c2518c24a847508c51f440b9126102a820d04108b2409aad2c71706cd224e44982ed2b4957d60fe81fb046957ce0f792d0abe307749f045ef8e2e17baaf7c5692775566638b85ef106e4da29fdd3392b324c829c8c1c703a6040a23dc63708f546ce0f281e114592af655e83f907ce467a55ed1b307ca46921e1c37b06f20f0a519c68502ba24869c886ae90af2af41738a328817248445043f387e64fec42b840b080e477a330cb690cc157b627e8510abd7019410e536f89de4dba9bfc4f726fd40fe218903e936307940ee89b0abc3578401655e9823a111aa8ec4f50da9542e23e89d705da266a4fbd51d0a2527ae31c82e92a1527a60228092933b27ac4ce82ed05d627a24f5c9f713560b9c4f555e7838a1442af2c1eb0a250e9600b8025018501e61d28078abc74ee41034a2994560ba45144893ab4a0ba44494fdd9fba00ec789492192920b9c49055e18e0e54be08a952eabbf1c5c1b155dd8e2a0d8aaedc56f076d57661f8902aabaf181415a55d581be1072ae9c42514ad542e38a950aaba300d43518204ab9f129c2528c18ab9b29e453d84a11501572629095c88dc72c5c37155cb85da2952ae4c5230bc5571e38386ff0df256e2ae2c59907bd56060f09580ab87028404f81d8ab83013c06055bf8022004c07555bd8b360932addc0ab03b156e62b88224ab6f062c06455b58a76111aad9c599257156c6008801b0191567e175959eab5f166c12555ad865e048c2768156ab571fdc3db4d319a62198aad4cbe902462b02acfc70d03ba129c09186172b3d569e314924aab4b2254175891491b323641e054258e1a185ca1255a38a5a14cc2f1558d8a064e7c343958c82af07740ab8362967b2ce41e78b3cab43071c288484b8246079419984ef1096055e3d987b70eae1d8c0ab559f827218e4ab1559d838e1262acdca9d064a2beaa70c31929c20c6aaccc16f0499565e0d186d49dfb07e477e5595896a5012ac9c1232ac556462c885baab1f07f410082dcaa33166c9754157aa32055aa12d4250d0a0cb442a86acab1b201c418558b8b2216f2ac4c0350d465372a32c5dd28c9561e38686170cbd5616822844d2055560e00c802701912136426946cab0313b438986170b560ccc35993ab06c555fe59a8a3f094e2cb29ecd3d906c5051e24c8495028e0eca58bc37f06f61252588cb11162d55f60c880c8aaf7554451c46e38b86126a332c6030c55198633286e30cc155e60088224aaef05a422353b581724ed2abac3270d0a185c356557381d60762ab8c40b1f25050e24d8143092955be053824caad7185c52c5391a722060a93fc70d0662079493f956aaadb04ec3ac4b4d88fa185c5a6556b86620bb4425556995fa0bb451c556782123712a98c70d0c2e54c2aafc0b9066a048caaf55658246061aab1cd310cbd5586183824aaabf16c4278818727221acaaaec0b51541556e011801d01d55566257930aaaaf0524171413f827e11faaaac6d325d9554e55a81231755551637c87032a89554654e812316050bd617a8676aa9f0184a2492c9a5920202aa6c511038a135aaa5c43108fd552661784a71839551e0f49492aa8b12d433a41438286111aaa1c1cd05c5550609c82c489a71364269816d263d54fe31b8480aa7b13d426c553b90964eac5d655398ace4eeaa9bc06129fa52129bad375173154d618881d8aa6718e41758662aa6313ac3594dfd806a37f2a97c11903b154ae06f952aa4ff49fc3d8552d85ce2be2a95c0a1014a524ca83841caa5305cc0b58446aa4f00d4a6e80610d455496021803b1f31548e0a482e0aa4312c433e4e2f9c5e1db2a8fc01d01251dc601a803b1ce900160028770aa3b071c24d5505838e144a0d9d22f1f960fc48fc4189823254120c3c18703660622a8dc03f041154660dc8182aa2f06941a455158e2a1d660f28758aa27429479a83f1216553dea7b90a507fa3cd2a88c173063d543e2b48d29250b4a142bf550d896a0bea163c71503ca0b1aa85c3632a132da4331550780ea122c1da550586120ada971c63902724b8aa3fc01128fd540e050818f019153d600994f4a8472cd41768b1c858f0b1ca11836294770ba451d55018b562c32594c5ab165153fe0d280c6a9fb4c6404054fb8caa492aa67d4cf02552e960ee8ba4a9f353e484e83f71e4d53e620483ef1e5553de1fd84031e4d538e05180c48f3b1e74a7154f58036024aa79c115056953c618e93cd02de0322a77c03700be34a497ed2fd010153b602280c4a9d707a40d354e980da0ecaa73c5fb020e0aa2a72c1072851538e422865ea9c302ac12653df8e224f7a77ec3771df939e622e8e78848317f412054b38a8652ca1a5c29b069535d62a28d74a4c301cc930535b83d64d6a5e0c0fd17812d262b48b4882ff00e40bf52d58a824b529cfc161273d52c60a294b0a6d70cbc9b554dd806a) (ReplayFast.packedGroup 6 0x39340218e411c610166281850100b201b41cd8e069c630fe47184e4188b23902726ce510ab23512718c3fd07ca38c2720c387267610ca718c52319ce391470b94751c51387e7248ceb1c3651d4716443389fe14042fc84329bdf1484a3794e900da31bc29485271a4227a406f80bd03d24f5a6a6c58f1ae5348607e948081f7011489d8415014a133407d81d899df06840d28d0325b236e2668c5f909fe140421d8105021235846814cb388ba5b2c01f8cd08f8302940164435ad82348427f8501196637bc02083fd07f20fec1f28cef1c9a396470f859528ea38c4084845b086a4a043e083870aa635a46a64e0b852a0312659ccb30716155c72c8403274633ba659d6cf19663954b608d212daa38c4b6c8e410772512470587d12d6e01843a09289009e33bc07896b8ad6f14fc2af85571a9a5adc72c56d98a02054422884ab2d965b5e3f187f8adab5b5429185571cb2100c1ff83e919de3934a3a8e1eadab5b5492d8ceeadab100c1f584011cb2387c72685952982004c94456d38b2a5302b67c04925123954b608d210a46155c72c840307fe0fa46778e4d1c3e51d471896cf26b95b4607e80c2ad9f0efc1dd8e411c1611441cc94952d955b3604f80a5083d0e66281850107315b2e27f8501021210d2a24c501077e0ee465994491c155b261769562ad8f1c9c28556c58e4e4abab60d6c12d8a387ab60d6c11bde0fa4b6356c5ad925b1467756c9ad8237bc20196c6ad8b5b046f780a52d8a068472683ff2d8f3a3472c56c5ad8237bc02980c8ad87067c9b056c187ca387c1fe83f919de3934b5fc04b03424d82b5ec5fd054d5aee32c8584ad7300c404056b78fa24a1c3bb881f29ba16bca424e098ad2017c3de8e090f2e2eeab5ac55f24ed4c0e2ea93030f095ace27a92ecad6318843119464ad5f0d643218708906b02bc41a56a580ee5a92b56c6410ced5aae39385d50a22072421056a9802e009406256a7a4ba0892aaec0b72ab95a962bb83b2ad47192424d4bb5861e2ed2b50cb9f2d3e2e52a18c55128615a7e30b847cad3b182c3038708ad371914384860b0939427e22a909ea16f116485b56998ad24a12b4bc6010bfe1c220c2c1df066a02cc0c256958aba18b2b49c68f063d5a4634184e10d515a3e1988364ad1b0c6c08f86990d2611026d6cdad03b15a2e0c196898eba1ec41af56878c7e18f429e56858e424d0c31e86210ced5a0e31b84a50cc54a961d092a52d03074c210567f827618dc38a83670f661d5c3fa884928da500c22e865eaa7f04ec252953eacfb12bc1d083c8a6230a6407485e1262159ee36981a8acf300941f056778e361e04384868d227559d666383fd1b4559ce310944eace300a498f566f892201d41da40878c82126a042c08700020212b36c723096a142ab35c5730e1159a62ab927aaccf157c93d566583fa0a1a988d28f26220a1a953c1e706c9049601f87c7254e0492330c1e70cc1598e3018440ac7758ec8fd566195fe2e0c1988b9e9beb14846fa565f84b6425a6a5cafb1a962c32a84d50906cd597602986deacb716741ed56598b2616eab2bc22905c559563918512a84f154c22d9426aca707cc02f948da91a0812a21c55128854b662a492d8a4c30454930454b8aa6152ab00c5a52c0126c60f189b0aa7b1a34a9e554185d65502acac7232b29548e3269522886f042421b565188060fa47b74faf9f5e0fec20183e91f1d593eb2783fb08063daab27d16d07fa3de2b26c26320c5592e1f49162a44347b47de83f1244157f683295fc9e9f3d3c131825d20cd3d3e7a782571e4d59264c1898b086225e2832d64920c9477e2cc83daa26b432489a8fca9f5f3ebc1f583fd23bd3ebe7cc83e51f5d5926132825b04c23c7a832d0651e4a095c7a6506584c64192b23c06d296d5916434902508ce11348235643a12e3e1c12a9112ac271094606507780920e4a7aec55707213d56b098f5520ee096479684591e6d3d5612f82531eaa11647ae56419f0611647c5563f88ba3e42b1ec3e51e55589678e825920b9584eb099624ac77490422d9058ac27094c12f8f4ea8ef010ca3b538fa71e584c7f1538f88b211c47ed512da71e44b2b1cc2391e094d06269886300464c7c9a05637959210945685635824658ce1e78431206917be2f795a4ac63151cb17c0610d4558b60918156ac5742247bc82552211419612e826520c93986b158e60a71f4e3c837825d1e5d58ae12e82631d2d44b68968fc104aa42fa41bc40307d23ea22f7c8370bdd037606e8102ac535724ac556278aa2582ab12d06704b23c9ab11c25f04a63ce2887cf8521260954887562185fe090283bd07720ce1164836561fa682218ab0ec2591d2d586e2ab958aac3342dc7ef845d218d18266df855300861822b0bc54f219552467ff900f08b2401203fc035292201fab0ad45f0dad4b9e2a392528a97152c2a290c89ddb151c2a6855323f13b6e76d847108b6462276dd16f08ba459276ac06503ea02749734e859daa3a1474584591d293b5676a847108b63bb276acedb08ba3b52b09c45b217558462fc861cac1f427c7eb845d214d2f2e1928bcaac1b176489d95d49cc3398412b8e5c94cf0ba4533513584aa44d22e5ce750b963a82b05c05f0d454e3e12b938e8d4700d435187c6ac13429488c82532351578610095e0ac0f010423892d6abd3))))) (q (q (q (ReplayFast.packedGroup 6 0xffc1f48cd11c2603f4a7f8dbd04c21a9496e80a31af216342d9882f105620cc93e86190a3215ea668c0a525b9320602780fd07fe0fa46a08d37014a44ec27b80c28ffb05fc3fe874e90230ee436f47fd8ffa580c1cc47fd90221ff464b83b9274520466508dfb07764e8a3a7c55f0aae35240bf853f0e9e38f44088caf294a1db494393a307320ee470348118e9e38f43fec3bf27451d3e329874f10061ffc3bb882310221ff46574811806a1f1a3fec22b0b0215a46b3474f871a118422784691c9238b4a4c8d1c89a314041df83b9195e381c01a954e871b14043a7417f8ffa17a426887fd0bd2155c675855f1a920e3470383990fa21ddc0bf438d8aae1ff42f48ceb0abe352428083bb077232bc71e80f10ca610041f58e491c3605fc3ba873f100202142548151089e3474716811307191ff62ab855f0a7e1ff440884030ac3158465d48118a063524675817f0eda1dd494387df073210b470380f1077632ba3fec4d10a46100c1ff83e919c6335c36f801300fa530466d44d18aae33ac20083eb1c92386c26886de8ac3158463c80352c0a1db43b7928724fa0e642c28cd30ca60ee466f456187760efc6698cdf0ace0e643299287255113462ab8523002601f4a608e2c82ff00ec1054059801a016467385570806394207dc12f1a350166006855f1a8a155c7288523086a01640bb83ff07d2391470b9475034206947148d1b1b961a94a214059801a013c2ab8e51019202941f48e16801b01640068de6812b340c0259360801b10d402c84d1001a37ac2018ccf0a460fa46eb94751bb6029466887e3107233bc3f287d90a0617a42b0842d009a4b32006c5250ab2379c6978095199e0fac6eb87fd1b723aac3b68775250e1d4440083990afa374c6ef80fb1bb605fc681800d01da03c4649806d101f0ef45ce400d8ab234bc6f38db91d561db43f187750ea21d1412f803b09fe14042fc843b02fe003468180bb02ee04ba3fecde70ab234bc04a8ccf0a4a14fc36985bf0d4e1f4e2f283eb1bae140c27f876d0eea4a1c3ef8801073210b42be8dd301e202dc6ef8c93077a5574a5f8b30812b02546dc862f8da60694a7f8c810b7d02562ac8d2f0c5e324c07e850309fe031c96e81a1012a02940518d031bae35cc01f858f10161f4c1e9462f8ab234bc6f385230a7e140c27f94a50eda1dbc94587e324fa18bc6eb87fd085615fc28b856907a6356404e87bb1ae51ff66f385591a5e52943b6928b0a4614fc28184ff2c161a8c6ac80090f7635341e946a780761f1a317c5230c5d13ce677843301861174279462fa8ea33446ed461f8a0a17d22bec5010ca612a4234844f1a0615f46ed44d180b213446f344f38096340a268c0591bc610d429f83ff08020f9c6f58ccf1bae15640528d2f0c3e377c2688dd307321f449438741103e4b74649803500c20204215948489a3156469785250a7e18bc6498035101e13446d286552776082c28c942e89a3149440785591a5e13fca52876d0eea1f8c40884d11b721a9c21984f31bb605dc3fe480f88aa11bc6ed94371a0513462ac8d2f0a464ae420a948318de14fc3fc8d0308de5b2c6ed84d109061ff40bb81991b8a4fe40ec810700ea052c1658d8c8ffb120c29294cd263d1fe602596c28c5f0ef46f7461f80b2378c21a85010ca6118425487f90ffa1fec94387e30fb6203c41d83990866374c6ed80591bc60f9c6eb83ff1bd610046679483099e148c95c841318de10d4292853f0a0613fc30f84f30d3a16fc2f285f3085a1c24076848f0c5d187e278861ea8ef1f3c1cc4e31814a012c0624c6d814a031202cc4351c620164636533b8fc610ca725c3fb1c9131b663683fb07f23922636c53f0ab20fe46a080430fc233cc6368e3499e7140423286531c960e1a636c53f008639047128525286e4cec68b47e1808637fc1cc928710d918bea6c931e80b30ff402c40fb898a120c22040598c5e38c421a85290a4e148c29f87e128ee11647208433005e00dc02087e50f920e641fd83e518da156468e8e0718ea32bc70d81a100b203ea636c5290a4e148c6368c8319e634cc69b806d034203ee05292b9005a043407d54778c5e1f8429194770ab234eca3a83e51a6d51de26e852307f60f9470f4e4b9c9612a23f0ccbb0ab20fec675462f9c6210d4101856107fa18ba3e1c04b299d18be1f2853f00863904291862f0b7e1f0c3f080c7034253a4021933b88e20e1c3e28c9f8eee4df23f0c53f00863904292852319b6335ca6084c50046111a3e1c5e50a7e010c72085250a0603b421687d70fc21f6494387770f7e0e641c3846508e21f0c99d4c81852e0d223e1c53f0086390429194a50f8651d407e8c9e8c5f0f9436994770a7e010c72085250f8618bc66d8ccb098a4c9441a8cb7198211c4640462f8a7e010c720852328ea44ec27c80fd26c2327c02594a50c5e343a3e1c0431c82335c70680fd193652943ba87c3070e5b3e23896c1a932342aa3bc53f00863904292947719ae383406394d909f2111aa3bc53f0086390429285232d82336c66584c5264a20d465b8cc104a611c4a3b56c1a8ea44ec93780c6991f323cb5bc6d30b7d53a668594751a1d51260d09394a677336c65b8cd3286e337a72cc4711c99395626283e51c2d38c621a83fb1c61393628184ff0a02306c61b8c53074212bc1e04e318a7e) (ReplayFast.packedGroup 6 0x1404af992db13ea286c28084f709ea26e450f86ed037a06dc37385010666269c09189208fab32842348c7e8fa7345c2348e348c3711842378d1289a3165429e4387845a00341e4838a845b003421a822d25124c9c9c393c31d1a50ec01783b90abe134422e846f070d157e63c8cd3197651dca524387a70e0ee40069289002650ec74693c3264e0e1c21a44d18a0231fc68380f12a9d0e1e268855f07d60e643e887cb0eee1f6c30d8d171a1e5b4c685422d801a10d41c39289002600bc0278053009201549c383b9045a10cc26883990fa21f2c3a087770fb6157c30d8cb728e631fa30dc503294a204c6538c79016e097c21685e5191d157e65d8d3b1a820facb698d3689a337fc6698df707d65b4c6f9422d8fd61f943bb87c9073208b4a528d32870f0034944804f009201542008cbb18f252943b69387250e0ee41cc8cd2845b0e2c1dc8c968257027400684350a024d6468e812b1c7a194c23484a910061ddc9449327005e082c6a4412ba64e0e2c92d943b1a92134467580f1195d027604e83fd013a04ac21a8543045a390401b8043195e08c46a4422d845a0f9470d422d87f20f347168e491c3e131429993251cb23472095c4350a8600341fe83f907ca1f4c2af8e13045a165c09583870c3636f21c3c5030da653fc2df80ed0bca10b2095c5430fae1f743ec92870fc61ffc3df83990faa10cc1c68387008204aa3eac46508e21164095461b8a861f8470696cf0a861f84706861b0faa33cc1c38e110f7a4a1c2228399090637ca30dc3211af2150c6c9929d0bf60bfc3f48e110ca60e3430d87fb10751fa62808bdf095e2f8a3f0ce410fab010c0208d37277a342a116cc710a8616f42e0871b0d3a1aec11685f70be25a743f48e0c845b16f42f885c10b7a1c6c63885430e1208b47068e41006e010c64d82311a6d08b62e0850306fe1f54116848f090a19241e0894f0a7908b62818501045a303a3eac37f09fe140420d841f0ae6123c0e7853d2a7a25fa2afc54306fa1654a4192b90b7a17042ea871b0abe005c017804d0096390410c96770faa51d4b4e8d410a7a15cc3f047d589ea38923e9ccd718d6338c2ca85bd0b821c6c34e86d30d76332c3ea87d3104a20ae2f88708904b17dc3038cdb0fd31164219861d0fd220fa3eac71b18d6174c38485730faa108405484f507c11f5627a83da8fa70df4994853d198200940fd8201298232ec6628cdb0086094cb10455f814a382a21dc3bd28e10f4e66b8e132d823832095c5330b2a38346f98e11286e342a04ecdeb025602746678c6f001a13fc280855f0fae4a1c3f183991ba60dec1e98d2f03f60fac2008dd71bc616542de85c10be217cc35d87090ae610ec29e455f801a157c0788c9304620f4c697455f8a0610b42f283eb0b7a16546eb43d398de003421a84ff0a020f4c3b687e307d610046eb8de30b2a16f42f885f30fa610ee2fb93c12d3a36346ed810b08750f4e2af8434813b003421a850309fe140411685870a56164c2c885950b2e375c6b9809d07a61f543e487d90732374c41281eb274e4dfc2df8e4d2ab212ec630861718bd209628180c72b6203b4979842d076e179425787fd8b7e1f7e38e9404845b140c27f85010b7a170439393a7018e5014a0c84af09ea30fca4185d525e504ae6f5812b045a35a4667474fa74e12b614a80c6845b0034116859507d6375a116c22d0b824e9c27f80b908022b3c27a8de2845b13fc59883eb0802375c6f1859509ea1702095cd2f0256324ca528d2f006a10d42a1876d0eea1dbc943873f24fa0e646e9822d1bbe12b46ed8483194635642b4805f0afe10ac04044ad8eea1cfc3b687e309fe14042fc84330876115422e800b1bc6340c04080f1262a333a116c76f24fa1dd440084350a86140432984ad0b0205542b48da504523562095cd2f1bd610d42a1812b1bbe194c116876f24fa16042b4874e845b10d46f58d2f0256377c329822d0ef319ec23e474f84563562116c74f1a06194c2a1822d1ab215a42c0882510020e34230844f1bc6376ca4c855f199d1d3e2a18469007e0e34a3e8802825704ac6ed94351a0601643b6928707321de46e9412b886a13fc28085f90e9e340c0958dd307321f34940843b020a4fc23a7c543196504ae03684350bf2003427f8501008e024c3a7843b020a04aa3a7c7eb0eee1d3a095c04700da024c1bd8c6f02163634100940b02560dec0f493d303b2541c14a8d8e8ef301b46379471090614b46ee8441263e05b400a8117012607bca49474f8abe03f4667455f8a861a9a0bfc71d0a15016601f820a801b00342af8523086a01640bf874f0ffa0fa43bc87df1a6e44ec27b83e9298e34da408c1a5298d1f7ea52874f0bd20fa40bf804f0a7e140c3b687750ede4a1c3ef927d073210b42c280ed0ca631b46f988111c211de62f483e907fe013c2818d411c260294a5287750fbe1de421647fd801a155c21a80590ffa20ac329849f02fe1d3c0588503037a1b9c39392db282e17d428595e50e061bfc2ea84dd29fe19d436b8c5115be2fec3528d849a8b1c842fa4c818e4220be32086749057016421a8653093e00343a785e902fe1484415804f27460f2441795452b2a595439181c903d619d4061947f0c8202946ad482f8a061404626967d18c520ae21a853f0a4600342af805902fe1d3c64086530bd2)) (q (ReplayFast.packedGroup 6 0x72487b8c3f12ff0e8c2ee8420929f0ccc426c0b51b0920fe27f8435013a21344a7883b107e579496d80950a02308c640880389fe306c6158acf14fa129c0918802907720ec614494fa80a07bc37c86fb0e461c7428693f9073213f4221844725e61084299849124ca076241fc723107d213604e843509fe0724b2a8513107f1c743e443998a0613fc1cc8c36907710ac500482388ca379a331c41b083a1c0c0e9849c873705cc9cb422d8abe198a04ec09d045a12d4006838b012a1f6204ec09d09fe14041cd8bb08867140c28084328abf1c74411439b845a0e6c2af883b1bae0fe4709483b87ca0f9c6f147d99c2e0f946f3455f845a0254006883a87370e6c04e822d012a003421a855f07a61f6441dd25b19ce0fac70b47d9812a379a2afc4350abe08b4280883b07721f6241dc41b2baa1754412ca11085631523ecc095086a1f6472a8de687370274280839b070e13d460c8825086a185c33148258a023092331c501184d0e6e04e839b045a198c55b94608cc7027404a800d086a140c28086628733140c27f8398904713d4af3953c813b12bc04e800d071608b404a843507a6379a3f0c3e91bd50f4e1fc845907fa0f9423883d28d2b305430b8c16813b12c4257822d093e0254006850309fe208c2828c0d183625444a987e109ea0d541c5809d083612241d587090d231a4434a853c813b025400685d52b2202747284823812a127c25784b125da1f823ffc5d5083d08b611687fe8fc3307c37781b70dce29e43f08be890071f941768b828fff02540068e4507f210046f3935519cd0f5e27f8501096e1c8c288937303d6308c4ff8acd07ae02d42768ce3272a345a3fdc5010a0612d460746638cc630d23f4c2ed0fcb1bbc0db81bf0dce34c23f0c2ed2a111f6e06f84208cc73914235846f1bce346c029927a89e75a74220439b8a0213fc9768c07093e025421a839b18be314c27f85010dde06fc373861718c24e9c54a8ae902460bb44268662873713fc28084b5184508b604a800d086a13cc11684c50735157e2818501096a13d4219cc351886185c622439b8fb2140c2808e031c52157c1df8de70a9e1164720843300020e6a2afce290fb2380c2818501078a32ac2af806108660e6ea4a839a8fb30ee41de8cab1bce38a401b854f1c8108b611687d789fe14045d847d5a5264962279c22d09fe140461184c5045a00341c584f28f9b287c30b8a1c89e7025421a85011c52379c22c8c18870f13fc2808c22845b0254006838709e608b41f08013095e49ec6f3422d89e60e1c283822d0f9702b41f0422d89e60e1c1ed822d09061f2c0eb870708411f2e1168487070e076405494c08f93306c6168617185508b62798095086a08b430fc4ff095e306a279c387012a10d426284cd09e6153c30f83d70a0e141427b8e290f9202547148c7306fa00342be87cb0b86076420a8417093a5a6c6c447cb886a153c0178e408f93346c0208e408c3f02541c384f325720ff4673457d802e00a4096455fa6b238a422e8d1a89e7025400684af0716379a1c3c595070e02547284387801a0e1c257838a8733312430b8c4a870f025404e422d88b238a204ec3fb1bcd025621a809d0bd20fec116839909e60e1c63783e90806375c66780a5085a376c04a855f091215f42ce85990a0a1c222bec48b18de4ae489d8415099a07640cd80c68abf375c052842d1bb616942af92b92276104c280850509ee1f0c2fa8d0308ba31522afc52b0b32157c1ea83b709ee51fa2afc4ff0a02187c62e442d89061314a608533088102561fd85e9012a06846778d031072117499d409581da140c04a87e50fb210b204ac43308ba0252279c399045a027400684f307720ffc201838f19c513ce04e83fb09e6378a28fc71d0be913ce1ff809c873302741fd839909e60ffc6f144f3813a0e6400683ff08064a240278ce2873308b404e83fb001a0e646e984030abd0e6604e85e907d208b421a83fb0a86003428183730ace0e643e687cb250e1f2441992810fb6207c216857b080603b428f855f1bb6375c66780a509e5147e2a1855f1bae333c26294752bd239342c38d8d0c2607e428f455fa876496c993855e871b01241e4422d886a02741fd822d0faa0e341ff857c8fab14046ef8ddb0ca6113c3ea84a8871b08b404e85e9001a10d428183e9071a388c70893591a26117421987e50fc61f6441c842d25b2100c0768dc319be06942b0c04f014a030a1c6c00d086a0e34234844f26b2343a1c6c4350ca602742f485430ac20e322bece351c4a113c3eb422d813a17a411683e9086a194c1fd854307fe100c1c38dd71bc6333ca3a85330afa15863ff88230b090e1e04e84030bd210d42a1800d070e4c9c2b0838a870f003492d422d813a0fec0068ddf0806496c66f412b987e12bc608409d886a150c006809d025608b41c39289264e4f0c746802f009232ec66f8cb718f2194c2348151253e020c00594448fbb1c8c2854387813a1f7499383868fbb00340249288870f02740958e8d070d1f5e71a8e25071a1f56b6b8432870f0274095822d070e1004058800d086a4a249c3801307d61f543eb80f1016e328463f8c83071a204c3bb88028faf14043eb83a12be628423ebc503140e218caca8e110ca630ea3eac3eb00261f5407887d710c638442348d0a8faf1f4c05883a109fe) (q (ReplayFast.packedGroup 6 0x13141cc856288675a5c301843287a7021c20f842107420ea400683fb07a510ce2ff81d509310f4e20f842107420e2c6378ddf07a6376c24784cf0e110f4e63796970896378c26587090c8218aa1d4c00d0ab615542fa80950752377c6f385e90a16131453f83992a910ea6006855b0aaa0fec04acdeb1c7a113422f8e2d098a3922043c095010e03ec262850a810f003404a86030e062c5c2ec85dd010e14f207dc00d0aaa156c04ec9ff1c360f946f540958e061fbc23a40878baa1c0c00b92890a165014af2851309ea0e940e395910936104c7d7400d886a003404a809d010e20944114087810e02741d48513039607240e380fb280a0f4c00684330bdf220c440861b087e1c0ca32843d093110fe3488709083e19141ea853c8867021c04e83a90a26072407d850b09ea1374af283d325b610ac219843f07b2316c42f8c20887f2fa442f8c0088672b2c42f8ae487b306f4373894e810f03ec04e83a90a1613d426e95e5280a4b6c28181bd0dce021c5fa8c3d15ae253c5034087813a0ea428981c701f6142c27a84dd2bca50141e992db012a10d428183d916fe021c3f0843317fa314457087e9151910ce28181bd036e1b9c30b8bfb15be2a2c5ea833305ce1f921ecc433086a003404e80fb0752142c1ec85130396071c0e284f507a6140c1bd85ef0d2a43dc3ec869109b610f4247843e8fb325ac30b896e8bdf027464083d2887f4cdc3844433813a0ea407d850b09ea50141e984350a0620bc3f0842b12410f66262883f26b210fa1d4c3d301f6027404a800d086a140c37b86f50e4e2c5c21987d90bde52f428681c5038e07bc26c84d721ee126c1d48803107e0f642be8966900730e4378c42b140d17be04e80fb08661c7439392db012a1bc428181b709ee17bc5fa8c3d18722b5c2d588028bdf10cc38e87270e4610d428189210bde16ac2d78b3a8bdf140c21a87230e3a10cc07d8727124213dc2f74921989e185c62645ef88661c74391809d25b6025421a86f10a0606dc4908bfd18a227d42f749ff87d20fec6eb49f585da2a32490c6f10a0606dc30b85ab17f62b7c401c3332b311f86507861714191f6604e8433012a10d428187d9104630323ecc09d0866025400684350a0649ec0298967181910ce04e83d308661f3637c86f72549186e29685310756200a219c00d0e4e03ec38e861b0f0610d404a809d07a61be42198e5119aa308230dc00d012a0f4c37c841b07420e2c3ec44338c36106c1d0838b10450f4e07d809d001a10d428185010f9a0f4c37c87230e4e1c746218c6718c610ac2d58a1d03de4bcc28684c50f0638b494b8e3c87a7027496d80fb086a1bb428181bd036e1b9c280850b280a579426e84f507a630d42198bf7188a282456c8a8508560ccc0918c41181e24842d295450be90f4e07d809d0a1613d426e95e5280a4b6c0de86e70a020f4c5088ae318b2253c5ff43d3813a144c0e480fb0a1613d404a800d086a209441f841f0bb217542dc83d30fc2375a412d35912cd1f3607d809d001a10d42818501104a27d430b87cd0a16144c27a81c9188a186c20f47cd886a27d430b882501f6027400685030a021c9c38e8c450f9a4bcc30dc61b107d27d62818501186a03ec412809d012a003428089f50e4e1c7462a8c59085616ac50892f30f0639424fac50125b62ffc0de81b70dce142ca0295e509ba13d45088ae318b202d4547833305da4f62412c65101f6027421a85010df2142ca0284f50866175441287cd8ca2185c3e6842b18c9259e71c84691a351f4e37c841a8c374a24029861b0fa6131421fc43f08d21174711443f9a26113c687438d871a4a220b6c16d00590f6621f843d098a14f41ec802d00a6186c3e9483f907e1194230844f1bc613146ed483f9bbe11642358e23098a38d2411c8231c71051e21e8645028d200ea32841b08420f540e996a30a791fbe37f8413092b504c24c4475892e12540e98703084107060f492d081f7027427f850101f6070423a8c6087335954320959c838303ec04e81c1086a1fbc24c8495038e59541cc47c9a75a0d8a1ccc4ff07320e843e447ef813a1bdc28595e501f613f23f2d41b0ec34e841b1475dacf214f207dc09d25b6070404a8435274e1c7428981c701f64ab44ff84990c821d741d088028ebb140c27f8bf9186e2b6c5438bd31892048c17384a70fc903ee04a84ff0a02314c5748a95024603ea0e0c09d09fe14040e0875d18c24e9c38e8c5308862ba4a0280150046044c50d8a950186048c05a8cb68ebb027428084ff038211d621a84750e46317c30b8c5288eb4b6c28084ff180e5794574833308ea1d743d8938488eb13fc2808a95037a06dc9b78c528383027441f92db012a10d428184ff037a06dc4ff83a1091e2fe461b81c10732312cb2a8723281a07ac2858a8705ca2b6c26e812306665a2a0e0c4ff0a0620fc21a800d012a02744fa89ff074230dc4b392db17f2123c217837f037a06dc0e086e7274e1c740658adb0a16501428984dd1416072c3848a87016a477c09193e107a61d7c3b0875d0fde1d243d8847501e605541b34a0189e236124ffd2db0a0613fc4ff81c7039207ac24d80870e06108461b8bf918922a1c56d87e98246129c3f449ffacaa144c37b86f90e3a126cb40839893eb14b44fa85130dee11041d3814293eb140c27f8501038e) (ReplayFast.packedGroup 6 0x3430886ed0a0606f40db86e70a021f820a3c7d70fca4b6c043800d0dda140c0de81b70dce1404355814717ee1f0456c47d789ee52f23e0cc45186a18443eb4147801a17fc30186010a661f9404383990932051c0e681c72ab2136c95c8dab02e11aae3f292db010e003430886ed0a0606f40db86e70c3e07ac355896f1172226449c880312c11aae28086e7036e06f428186ed001a021c355837f0fca1a443e0853c8fcb1c7427a850a8f83140437381b7037a140c376800d010e1aac30f81cb25b6184431287230a1613143e0809d0b221c2432087e1986a2fdc62287d790062a123e0c72303d607bc0e580870a06140456c89b50c8210ac38485d115b91aae30f81eb038a4b6c308865f0c4a0e6461a8bf7188a2a144018ad88d2b135c37a850a8cbf13d409a461f8a261434b2a86c30c4905c630f86951bd505b60b8816c8cbb01143e0461f88060fec66745ef907e17bc2018c7902a2337a2f7ce3d02a232ba268c6cf0b8111d66e38db908da33fa21fca5f0d590f66176833307b21aacaee443384660f2a1ecc00d0c221bbc0db86e70bd219721eac1ef0a19021e04387230e3a1f821c6c3b907a508b62aa85b8810f0f6411684dd010e003430886ef0dda13fc373850118a613d462c838d18aa16ac21586a91832284442d9595280a21245478c57093e197c176829117fd0e361ec80870a020e3414a8a10871b00342ea84330a02021c1ec84ff18a64f54571822d09ea25cc05a8c19071a180430185ff2d2e07440e58c6b09b612eca2f83d50fd10e362ea84330c4a12d425d81c9255e0e3420f83a301290f661ec84b1095e00341168475010e13fc60d84f507a610ac60e85d5087d0f6628981c703924db4af292db08ea08b426e808709fe2b2c60d8be909ea0f646104475845a021c27f84d10a2650140e381c90396284c2f780fb098a27f41d0847489a3021c30f84b1095e127c11684dd010e003430886ef0dda1b9c9ea84f5159627f453c8c1f18421344176829117d1134632f8847107a1ab419a8b2c887f10cc31283d50fca5a5a1eacb97001908b6043850b26e608b425789fd0a22072411684d10a1612bc0e581c5010e003427f8c1b16160f4c4a8842b086a30742aa85d5087d08b604384ff0a02314c9b98087045a1404508422d8a2207145858087039607240068501085625cc62a8c190baa5aac21996972712107a043c00d09fe1404043822d12424e9c1ea8ae909ea5acc9b98ac5137228c421582ed15d61754219893e87ab021c1168921129e003430883d50dfe1f5c28892ed038a259c58584d70c064c7c01494650ab6255a4b3c6ef09fe06dc0df86e70a02259cac98a948faf248404384ff0a0213d45d843d5924208b4043800d0fae0b941ea84f50da24bc44b343d58fae021c11689210ca20034285851125da07140e481cb083e1084b4b84b706fa0e8c1dc895712ce1a341ea84d72ce214f24b3c4ff0a02301c1768a9492af00342aa84348faf248400689570ab615543eb84f508691f5e04387d692af08b4328800d127e0d54b4b862a927f2484043800d09fe14044ab8c07128224fc27a855f104a0f5428885ff0a7a07242b9842092af1bbc11686e7001a18440438921129e197c42787b9036e0d9a4a7c4ff0a02127c253850b09ea2a52490c22d0ca21f8230dc1230c36558c19082e525e1208e0b9839b088a208a42fd2891f5d20fe0068d1d08060fec65b945f1a0520ee0b988238d320c6a1c3c7b906c908b6043800d09fe140411683870a264b6c28595e5280a07240e58bb109ba021c00686110dda06f4373850109ea20ec4118a3114e2269c19989e52835208e043800d0dda06f40db86e70a02208c558483b801a14044c38a1f085631942ea92df2d2e107c1d180950be9208e308861b06660cd4591438789fe140425a8c5f152e4f5457684ed02460e1c27a85111a2e07149e78134870f14045768a970c221b9c633955f168108b6043838727aa08b441148258d1a13d438483d783961442116c00d0c221bb40de81b70dce14046128acd0ce229ec0918825045a309c27a83d6904b186c190833325e22faa411d3d5001a184437681bd036e1b9c28092db0a1613d45f58acd14f6309c401c3330c350e1e0438386871b0e341e044338aaa17d2043c0870392144c2578433010e072428984b10a221fbe27a87e08d2b0ff4675465d86ce2da432e44358d2a10d23f4c6950fca1c2426584359c96378a043c087096210d43f047e598de0fec63a47e18c52003230dc4ef13ca4dba21ac61b001a10d404384af27aa127c30886ef036e06fc37384f52d6614449b981c5026a120cb5587e508562b4453f87e117dd1f964d989a113e21f8609196c88c3710d404384af0962186c27a851126e6071409a84832d561f66617842b14051a561fc83ff1bd5186e043843527aa003425784b10c221b9c5698a811866557c59a44d18bba0eac210445f831a04b221ac087095e10ce27f8b98875308ccaf94087801a021c1d487030866180ca82849888671c0c58b81430742104c21a80fb28c90ea6043800d09fe107c210843307420eac1e983a90b4a17d4a02883a886b13fc4ab43d38ab60e2a1d4c37d001a0ea42aa85950eb90ea66f58e3d08ce113468e93251c5902561be855509a1021e0068087083e10841d083a907160f4c04a84330a16)))) (q (q (ReplayFast.packedGroup 6 0xfec7cd4911abd22a6a469c3bf26b9233632684b691730de42dc8fae913310041ff8f98908f042cb5e42078a8e081a3cdc79b104d20fe1f583fd213920de1fe840323f920961fe840323f1200e3e78e9e8ff719547d247ef8b2a0f821a5c34b19711a5629b85290b81187e2f78f6b07ca3dba2f7c3fd07d6458a284cf3504a63d6a0a1c3fb0bdd044e3eb94bd028607ac289808d0dee187c37d818d0226074c284453b84ca3c8a0a1c7d703d6144c37b808d0c3e050c37d92db282e59549d382310a76052407e85bf1f5e20d4119964f0d2a18063008b108d2b0a7489683fb07fa44d479a8f1908ce395a29dcb170932126c0368695023656d49e941138932044c29d932482272c5c24c81d90226502a3f4c5530a8e45aa3f0c5452c2d050e9ae9289077614940a1461f8122187a3e0c44d08ca3eea3a1c03b04121d0c05d4799a2ce460c22d90068f07100c1fd8f928efb0fac91746ef906e3f041f592248ddb0f3c9ef46e78b5e16c462d469581f2076230fc0fd0c3d16e629a85270b71187e9ae81eb25b6505c3eb9655274e16fc30f8835046208ccae6964f225a508a30fd417274e16fc9ae8fae86eb07fcb3242a58c860b7a150d3d3034d0a767a79119214a09547cc421588ba5134a18400f801e34b41ac837505420a94879803b053a340410a8d8b0c3e2be210ac3c706b2085214ec00f1a5a0a9401d90f305420dd41e3835706b22e3c6c582158d2a2be40fa829d042a2334a46469586b62bc2152c375001e0d5c1aa8ccd053608646aa8d8b1ae20bfc67a8db68543003c69686fb03960a841528db7199a35546b882571bd208fc288461f86b20d5c6ab8dd906ee003c69683c7053600ec87981092ca632440fa835b06aa08143b6872b042a2bd41198da305ce28da1bac00f06ea0864152835715f50dd61ab8afb06ae0d5415082a51b6e33d466642a5801e34b40588263294e354c6f442a1801e34b413082531bd2354c6b8400f878e1a546c58231045e37946488da30ad2017c15e821d0efa1e6400782a3054a041c2fd8d011ac637b2007c00f078e37942b486951b1608bc6d182bd0462324402f821d0efa1e641508e87285237b2007c3c71bca15a434a8d8b045e368c15e82311922017c10e877f0c3e07d41ac8ccd291643cc37382a1001e0dd44698dd5047250746b842a1878e379434a8d8b045e368c15081071a02358c6f686550a860a9a373cccd21e608c4a4583c71bca15a434a8d8b045e368c15e8c9100be08743bf81f506ae1bec1ac87051222003c0838d011ac637b433b865517891aae0be8aa88d2b1a541178da28c3f08bc1e3870106ae1bec1ac835b06aa368c30f86951b160af45aa8af3064636dc11886ab1bf2358c1a1959706811aae6488da306b20d6c680814f14911a561e3835706b2355c14d944b298637648798ded1a020ddc084845d00721a541188c908d2b07d402f814f2829187e6d1835706b20d6c1aa8b5316ae0b9c525461b85ce290a300c35d147517be1fe83f91f8d177e07e89e88a134a4c9f844c1898241348f8845b24691306ac2846708a247a2153c569057a160440f87970f2a087400582a6892b0154b3344758aa252d4b08443f81ea46448c1845908ba459c9ac90068873042422e85f9087110d62ab878287b3151ca6e93b919c106fe717820882e307ac985414782d207ac27b81aa8257138442c40fb89c6130204ec8070fe5021e1ad85df0e11003604e850109fe021c281812b07b2003407d93a70c5103ee0b8809d010e003407d871d0d1a157c288837d038a135c301812f037e10d42aa86cf2682218c2ca84af090a0094052853d028e209423a85d32c6e13b468b817d19c506fe301855b25120f4c00a81b7895e4c7a07dc17107b20274043800d0c221bbc3768503037a06dc0df86e70a0203ec1e984350aaa36ac31287270c02180caa643d9813a021c25887fa82e30274043800d0c221bbc3768503037a06dc0df86e70a0213dc27a80fb0fde12c46074147810e140c60640fb893e12bc25a8c4515b230d45428c430c36200c5fb409d801a027407d81470fca156c286850b038a1c8ca2c8694828f03ec3eb80870a0614040a386ab15b1051e006809d0ab603ec9448013010e051c289861f0dee1bd4299860307be12520a3c09d001a156c07d92890092005c00983d328be13749a987d70fca0de496d80870c221bb428181bd036e1b9c0e281c7039607bc28490f7028e17bc348886309b6180c2b1853d0c8216443844147945e268c5368a8d066602d421f40fb801a02742ad80870a0613fc0a3945f25124d4c02480fb0d9a17bc54340fb813a00342ad86e7036e06f427f85030dda021c2808c3f251201249a983d328be4b6c5fc861118960f64b2a9559150e36ac2f7409da5b6021c00686110dda140c27f81bd036e1b9c28080fb187e2fe460881470f82312c1ec96552ab200346d5809d010e0f6c963859502e11f06043800d0d9a0274963817087b32a1c0f58adb100630da0a3c503010e13fc96d8bf9001a184437681b70dce52f42858a8715b61c8c393871d1892311c1ec8c4a81f7051c00685550a46021c07d92b902e1051e3eb8087001a140c28081470a5a187c0e387c115b243dc56447c18fca4b6c043800d0c221bb428181bd036e1b9c35590f7181a305c5f3880314ed1aae3f292db010e) (ReplayFast.packedGroup 6 0x40948f98927a09e116c91b48e78cee22d637e86d6893b248c54d8988829b14e429385350a5e0dec1bf8137029a127444e489586f60df4aea44bb91ce12ec4a6802b00320dec1be837f0e3a2f144a28937280a12bc49e95d5274e22540968941127658d445a48e796ea239c14c4915893e5912473cbd3170224ea43ec5c11f5d12ee25d88e7128e0dec1be887c91cf251c212893a8977239c45a893d16de25140f5869d0a72149c1be837f17a624ec1e789372ab212ec4a089490c4a10c430b921e90fb5754215887c91cf2fbc43e88e71292565449b48e78d3a2f8c2dc8bd312762fac49e837f06fa0e6c4938b7511ce173428184f1122a50925f7c69d17c616e45e9842712752fae0bb869d084e109443e894709fa50625f1c17706f20df45efd5831f5d2f4e1bd837d16a92f1627a8b8e96eb0a2c5ba4bb18b7a3eba5bac28916e922be4578a9b117d2e3e1be837f02f52e06213887c96ff149c29a85c10be924561bd837f0c7218dc48a8a9b12812dd6146887d084624ec214894696df13dc58544238bc20dec1be80e9084522de45b91c92222095c84a48b7916e41c486248b784a60984898488f96a2241c45b941910e61c9c44792ed0a16078c45a849f096a12bc46288bf05da59fa585c16916152da627584df131d2d465a888bc96af0cac46e4b558baa106a5a8cb5102ce24ac46e8b5525da24f25aac37906fa0c8c55e497581d24a3248cc919153625d25a9c28d04992d460158019026207ac0d54b418c161102598c4b319012c46a7c951295eb1a342234af38e12133c28d4af18d8e1aec3844aed864e507a575c40907e238621f1c0ad07c52ba62b9864128dd2b962ea964695c707bcb2a4ae18b22164c3844adf87f210047c94addab8655ca56dd55314b92b6656c90a507ca42ca56cc3fb07d2427208ec11d25592b5e39195e4959b119c3b44ac58e061be433e454b9dda152c852854121452ade31086230a792a5e85e865521812a56a7d92469523405c547ca8f2022119480f4a8f88ce11a48d54a8d951a4134232905a951b119c238924a950f1f047d984591f852a16126824914ff167c18d4a7da4fa3b7a53dc5730c820eda538c4031e7920964128a711f9529be1fd8a6e94e320941fd8f9694df0fa48ee4a5fa05211a48fd4a4b87f6463a524c0df01b20f7a51dd0870ca6422a51bc3e507fa3ea24a8c95114dd10de228843694631754aed407d8dbe01f41c54a2f8e4612c4a0242a78bf60a9a50fc64d2aad286e26295e8942715a4a514a0f80be51e2505c57704524b0c1124a09aaba270a486c59d0ff3132c1f046ab815e1684126451bad3a111a287c4b910690cde6af8774848b4a1c682423f898a111a10bd1cb08e2469210ac5230a6618b20eac1d51c6608541ff8e3a83ab08fc66e81d51b82069410b423f842a100c71d421583aa370419b82151c65085e1aa835703aa0d046e041d583aa003c0e581d10642091468882170a1e08fc0be945f19b9143ea2f81a6847f0d5c1aa8aa915560c8c6a14217848a34441ab835906b638fc28d8d3d007e154435587c70eda1dcc3bb8833047e38ec35292d9170224345ba8b511c4235946cb81070bf60bfc10b423f8d5608fc28746ab8642075400787010df61b5c2ab925b0e020c8437d86d70d3a146c69e82451a2238fc0ea800f06ae072c0e88cdd034e05f455494431c4235946cb946305fe35f228dc1d5264e003a287c2451a220c841ab81cb03a20d54a2b8cdc848b07540078245264e34f2122c1d5001e4d4c12243378df6072c26e850e85532e045c883231619085e10b8d7c848b38fc19081d5001e1c0437d8e8d1c761b5c3528261161908fe0ea93c3001d07560ea8d11047e02c41fd8e3b0702072c0e882a91b82069c122817d1b2e512c6b28e3f204a2aba122c3fb1c7608fc05881d5055237046a98d7d05fe0912154c357039607441aa83412cf60d0a122c1d51a2208fc0588357039607446e081a70d5507561fd8e3b1bf2075211fc3fb1c7607546b48cdc83ab0fec71d81d51c8e08fa0eac23f1a7a07546cb80430aa60fec71d8dc1066e28243fc825f04121db43ca9283012e0bfc12282412602146c7108e0f0552180c2628105088d0cde19b8d3d03aa365c6e083fb1c7608fc2aa80430aa60d6c66e93931afa0bfc12982411c421eae301862c866f34f40ea8d971b8208fc021855307f638ec1c0835b0d3a1b345048cdd04324e4c3e38d7d0ee60bfc12987ab04820cdc710817729bd28262038e32847f38fc1fe823e8ff3354c6be423f9a7a0fec71d838119ba08645048dc1047e1fe471983ed1c1d28261fd8e3b06b64e4c6be81d51b2e17ec021855304a6202c17f876d0ee6090494188331c424c047078595290651d45048c9d1c650856369945283ab3594710944b1c7e17e422c83810536010c2a981d506ae075c0e581d106b20d6c1aa8b8f05660ac46888533020a008c5b78b8704a2353c6be8dad04aa0852504c45908d638842628e32940f4f0415c49ff817236124fac5f90212348a249c493076d27969498130937307bc05292f30df21c1c2ee952b2809261e0f481aa92e70d4409c873492df1c440af84e91b0925ae25a92da92cf017c4b0c5451909255e290852d0c5925461488293134a10ac548494f849224fe05395ba9273190c33e49219db6524241bc8371f9e)) (q (ReplayFast.packedGroup 6 0x21f2128c5270a6a0de42e091f482c322f45b7897709ca1a141f2938d100a21545ab8bac825716c446e410b8a4e14d42e04021897e035c208812b12aa2dbc17e802b0a720ae427586170a4e189401080270a6a0dbc1bc852f06f60df41bf8161069e2dd412882250a0248b491e91f7241e453489990f90bfa042c1c183850ada163c76a45018a4e14d41bc837d10fa00ac1bc837f034a3584995832b119d058627586170e1a1a141bc837b06fa0dfc31b86390a06246c0b0873523aa198c48b434f89d61c3424b835d2aea216c42488932b0d04ae20884eb097e185c29c852701ae1894015837900320dfc095834f161604b4998434f8eca04ac1bd837f1536104427584bf0c2e1c3434281830a72149c06b8625069e125c013801916de22fc28086ad1032171406489368b8b171428285c716fe230a3b2c12b097e060c5b788ae8e6b0f949bb880510aa0fec354412b86f60dfc54d8411097e185c38685390a4e035c31288ff0256240a356c6170e1a1a1424b884510aa4ff4aba86ad05ca12ec19092f0825713ac342837906fa0dfc218812b23d6487c40283ef10aa1aa2318c5a50be9104606b837b06fe104454d89890306231c25f897d093a18c44c78859086220243fa9403114518c606b818316de231a24ec4dd16162da2208c18301ae231c4be8b6f16d2035c0c188c716de263c25f834f12fa18c4491841112e207ac24e8497273e20243fa813f1312108c4c9955912bd108e1a787131231104627f849d092e0dec1be837f08462f4c478899308221c4c40e87f7027e198c4c4463186fa0dfc34086871afe263a208c5cd0b9225c45e98992881712bc4c4438789e213b44be418382ee255406bcbc501ad05360f295a481af240c38e837b06fa4e9c06b851126e6072420e814d25da060c4418363884e258a0c1c4bb064a139c25f84970a72149c29a852f06c603ec44e8981113503ee38a82ed2c59035e4ad891d09ba4e9c481868709fe0d3c25f837b06fa0dfc06b842316ea0d7438a80fb118625a41b183cf273e260cb2487ad0c6e47fc208881c81f7035c211895b09ba4e9c4818539004e0de400c837d051e030c7d786d30ac603ec0a6c8bb084e21ca07dc4bf16ea1c540f0832501f61edc1b240d7923a137401382fd00564e9c0ba890301ae23b44548bd311d24e7c4068765029a12ec9da88c8829b4e9c1bc837d029a4b6a06bc91d09ba009c17e802b274e05d4481834f097e0de41be80d7118622bc5e988bb0b9a5634213871510e612eca0b814dab0625b47d740d792b6247426e802705fa00ac9d381751206058427f871d069e12fc4b784bb0e2a0784192884d17a60d8c1c38965273e173406b880d2b1a1cd43b287b90c62060c0a695dc870f1c5442c838710190d8e25d832503c212fc38a816106f60dfc54d840b06c61edc3b187ad03064e7c091889a909b12ec192871502c20d3c1bd837d109a5014aea89690b9a563431b8959095e260a426c4bb109a22224b7d3a70a4e14d41bc837d25b6560c7d785bd12db1b4c97881f106aa14e401080270a5e2f4c14b85f101d62bc40ec82d1091a193a4adc91d09ba4e9c481868709fe0d3c25f8979117a222c5e98963273e20343d6876512b623ac2e6881d084e1c544b7888292b72dd49da88dc911712fc1bd837f111524c64b195d50856220a2e3c37b06fa17142e3841b117524762f293a70a4e14d41bc837d2b062ec207dc3250d0e0de41bf87630f5a4cfc07d812108ba4caa48cc5c72b1923be0648fae918b588cb12413f886204fa445c6370c722462281c37b06fe18dc31c891c897f26445e9896d12f614e4293837d06fe222ca0c94170a06256c2578985097e2dbc9d3898d0c4a0f3c218921f07fa22862388fa7034240d225fc9911116505c4bd895b095e26144508bd312da00ac00c837d06fe23140968123097e2f14b19898c897f26444ad88a1118a0774445941906fa0dfc4ca84fd073624c4196815d097d140e5fa898d178a2dbc4aa44bf93222f4c4b6828f11de035c1a994170a0625ec25788a1130a12fc9b74bf59322222ca0b8bd312da25ec1bc837d06fe0f3c8eb895b08622fd2445c99117a625b4213888a97eb12bc4c2499193220dec1be8bf52baa10944b64bf597ea26425fbc5a527612fd6215888a93030df41bf9420893b0dec1bf863709390ce619c83c292df0a5c25d49558a4e14d41bc837d0b822f7a48bc37b06fe245c54d8964893b18e424e48af86f60dfc31b8639115d24764c08a9b1239254e22891e48897112c8114897866625ba24bc897092d22e61be88b8912f255444b84a312a5255624f8b80892f125c24f8b8112a92c5e19888dc892f127c58b86f706f60dfca82849697df07840af818297d702cc6c24a3784c6424a4a4ca871f2523f632182dc8787059c18b4133a8f62102089c13311fa0f0c08989418032009c062493786f20df44a091f291fb0de41be8a3723b20fac7c94133929200ac00c8133126e23f24a4c53906f20df45f5894d1c3a25225f5c3c3004e0064b684a4b9496459a4a4d3f7129247641fb8f92929b48844a691d907ea3e4a5f1c1c90a252e061bc837b078125261f78948929b0fb42038fa8929310247d443c3878623e24a3d2db0531251622c876892833f0c1f89226927b0de41be837f23b2116490b493b8ada57aa49bc37906fe) (q (ReplayFast.packedGroup 6 0x59c1e181fb004a005c06085c920ca1ec441e92ef0d5d035e10081ff062e056c0b3833906fa0f0c48588cb037a0dd41a9802503fa005c4a18913116613fc27485c510f603041bd80b301ae3cec1608f608b8b171410081ff062e059cafb45c58786232c0fd85290a6e07fc77c95fc8787242c46581bd040207fc19883350b8a0f0c45945c98e224a9c9c2887084831c8c28840038bfa000c1204339840207f40ff8319062e1bf4aa14301a19e417c12b90ea837b0a441ba82010a5214dc0ff8663121606f4149891f06020ce448785bb11a216b4195823922290c0648581bd0cc60a4c45681fb0a52009429b81ff002e16ec06088d1066a57f20ded2f112160dd41a982f90d5a1724387887708fa2244067863903c618ec31f88f50d0a1ac40de86f310c21e443d092e906025502358c3750b92033c0f1863f11ea1e3c465463f86ea0d4c10081ff06fa0c6418b863f120118ee485863b11560cd4465463b840207fc19c863a8d5b0a4c4824663840207f417982dd05b61bdc0e3836c8c7f1a040ad84ff25c518ee46588f50656242a2dccaed1a1216e22edd6930681173643d8879064a21c22e5c20103fe53222e3c5c7114a0c9446a45c786460cbc45845c591ae252c19589248a730bec11a437591c60a3414583750a7116e6442837d10f114e629b85290b7a5aa401283df002e217a29ac425085621fa1bac0e90bc20dd204ec09d10b114be14a85bc8a4f116481a45038d1a1b621bec17306f914062ed828689f71acc37086b0897f0aac18f44bb803218d405f93d2893b154cb0544978906328a23fc31b062e167c97544118cce19b4384440b834202949ca43f188da116c8c243878ad2151c2c043858e061be433a43838c7e15e21bfd02510d22454493437d840207fc34c831e86f707840ef887a86f310ac21289a286df18d40d34019803223e20c2d259124104fe31d813e8033061400c434f8d9a170215cc7210ced0a5e73085ca83731bfc36c4185896a2e020c1c723096a19f2089c64305c1035e0678767030900ae3218676804f10c4010c47f03724cca00cc021097e14e4015852706f200641bd837d06fe035c0898bd305721894013839b16de24cc494861723aa0f940c1845b025a40f2013c0d7022614e429382b90c4a0a5c0138727097e0df41bf84fd2bca0d3c1b783fd070a487c1c18fb0870b0df41bf845911410dbe1bc837d06fe475c8f08617131e10c4205895e869f0ae406b81130a72149c3128bd3097e14d41bc83e507d20d3c30b85c123f9009e013837900320df45b9836f2832241c1f280c31f290d361fe83f085730ae406b853906f20df41bf8385070e0ff41a68faf1f4e158c1f8c4591f610d361a682b8870f4e9c013837900320df4477837d06f20e141bf91d7274e0ae406b8539005600642b191e108ba04b48104385a74e0ae406b853900560de400c837d06fe0f941f5834d1f5e3e442b18f9b08ba04b478542b98572044c013837900320df45b993a72832030c7d583e51f290e0e22d81a120790dbe1bc837d06fe476c90c845924590d8e1308240869f263c1e78970869b13ecac142b98226035c01084dd09be13b414b888f171e24b419e88c083070df41bf83e5243d044e089837f06fa008415c892f0736035c25f85390a4e0de40c19649274e18944c985b90c2e490c1fd91ea83070ae40c1834f12d1060e08982b906fe0df4010892f0736262c06b84970a72149c1e781832c920d346dd893d0c4a489a0c1c11301ae0ae41bf837d004224bc1cd898b09be12fc29c852706f248648eb84fb0c4a264c2dc83fb0c2e48ca089c0270032032415c837f06fa0084497839b13160d8c4b483cf092e0de40c18113069a59241fe91d683070ae41bf837d004224bc1cd898b06c625a41e780d70a720de41bd81831f4e3e3c7d784590ac64c5a1b1c2b906fe0df4010892f07362254461802706f200641be837f0186222405a834f2c923e441f28fa6869f0dec1be837f0cc5060e4c584df092e0de41be894d030659241a6c4af12b10ae615c85270a6a0de41be8bb08573009c00c80c900420ae44a0837b06fa57540138535069a4fcc9c0434d884a24a215cc0d7097e14e4293837906fa18942dc82b90c2e16ac91983e523f90ae6013801906f60df445c842512e257540624297870e13ac24e88c6851f45ec7ba42518e3a14420c1c37906fa0dfc90c91e507e23ed2085c6fd0db1035e06b897d004224ac085833d02ee13ec5a8410b897e042c4bc871301ae25f4010892b117a060c1bf837d073625dc19d84bb025623720c1c0d712fa1c74085802112561a3c2938535030616f436d418381ae25f438e810b004224ac34785270a6a060c2de86d68307035c4be837906fa1b345ef410b91ba12fc085871501ae25f41bf837d004224ac1cd8977004e14d409588bd16a64e02095c15f09ce0cbc4ff410b89760a5c4418bd306c5035e1be802706f2006434e80d7025612ec14b810b018a3eba095c0211256222c25f870d0256035c5e989630306109c4414183869a2f4c4b1837f06fa0e6c4bb84e50d0613fc14788eb0b9a206442a8b17175905868d483e5236d035e4bc837b06fa109449840218822008409584110042060c25f870d01ae22f45b7897709ca058412882b90a4e14d41bc85c111ba0cac8d442b98a4e14d41bc837d034a) (ReplayFast.packedGroup 6 0x232e75290e121aa3f9446590ec91d32b8457885c091c70f1424583ca91c34a847d748df814611fc12448dd815a218a46bcea51fca054487348d59e123df47c58f6129ca11c499a94c4915f22bc7c348d184260f1c9e082d515c214f2467c0a12af921c643891cc919700dc39848c984260f1c0ec87472d4d231e38c86d6918b21344c348c3839e07240d548c18dfa1bd433b48bf833606440ec448d891a0b640a548bd917a0cc41978ae6917b301419a8ac2869f15541a748bb88e21da245cc8190ec922ce02f8569295122c67c0840f1efd22be32a8f8a915b570c06248ab98f619ec2aa881891533ccc32a8f36914b044401648a381fe03dc0ec47ab8ab61eaa450c9dd1336048c4d7489d913a3cd42a08f32913b151c2a68fca8dab032c36a489b938226fc17489cc912f04540a5489597f60b9c5ea48938aa24df2448cb8914b60b9c5b8488f8b2e5582446d3c10569221e443888d1f46095488f488d84ae098c7a8488b84c2222612f8fc0910f3ca4855825d20d105be0b7816b0059221693e851491071ee40814881a9960c6243fc1e927cd21f60788ed290f70ee424b40e581ca0a1a43cc2770d5521de2a186a290eb073c96292650bb21082438d01d1da246bc03093db0e761d0428e9287104e1dbc40a8059213221c499391a890e31514212948490df150c93a486d8202076242ec54f26991cc6238873125ee531242dc18b03b1214e429885b208e11ac811485b88a611548164853a0824152420c68f06761b6217ac64305e920be4178b330b562cda417c5af0b6230c2415c3df07ba167426b47618aa250ac64f8840864b07841928761267d1eb694793c88f271c8c258882e8e8705f412f87428dd71dbc93e94848d2b00d49dd46798a9e3572318d2eb0a464bea29bc5f903ed14c602a8392849f008c12744c39c12214a001c2ff000511e623c872e8263004c011813086fb14cc29285bc86a70044a69433f97ee17d2160c3570e3a1a3c09f42bf8dbe0e2c0088521076509ce27a937284a323148678f3b04aa417a013c85d0f5a216c3fa8026847317cc41541ff829e27d2060c1730d32366418d86ab0e6e0e6a014c877058200a41ba835301ae080401281fd03fe005c06788cb1216094447b833b067e130c47a88ab018205740ef80b304723d24660836903863d2c09b82bf05b623ca128c0d7003e009429b853106ba094438b8715120a11f42ea93a706820dec1be83e084a30d7446580d7064208040ff93a711560d04b49815b038a2fac26e825084730dd411c80d706421e4c3d482730dd62422160c8770d3a00a431882c10d2a5b12318c293085624122e5c6410cf11726a6e876d0ede1e5c93e8cf9057634fa2dcc4a52ad914d68249257204d0e961b4829886f71c8c20f841b0392144c25a84b1076900a6014842711f500a601485350526221a014c37b10f600a4446887f0a6a221c1d281e510dd0e9643a887b0e2221f443c85cb0dea1bfc1d284dd120d0e9643d871101ae0c841b287b1107a18c42dc437b90f600a4446887f01ae0c841ba887106f621d41a2837d0b9222143d784e9112e21b46844029910221fc06b80290a52009429b801707be4a249d3855f10e20e94096888510de048c2768faf079e1b4c81b487d81ae0c841ba82391c860d92439c293069121b63c6825d1ca501c603a807090d31bd49f1486181ce00b242fc7110b620cc4a9d41338aa204cca5948598aae165429741278002002c09348578d1a1b5a2c2c0a12b6d160e38186f90ced14562c285150b0521560198d26827f15bcb35409d813a04fa00cc019156d197600c865c8ebb00643ae469180321a420b6c01902d90a8600c82a090a300649eb484d80324f4a40ec0192d09206600c9686901b00649ce480980325ac23fbc0192bc1058e00c81628fc30064a3247b98032502a3d0c01926191e4600c91a28f1f00649a1476780324cda3b2c01925c11d2600c92c0836300640d840cb8032032a3a3c01924e1170e00c85c2805b0064016453d803214f239ad3ab09f51bce2fd94308dcb095c1318f388d673c7435990608dc33c74359c25d20b91ac686982551e891abe03b8a0a8d5b536c06b44bf82d612fa249c57309251a1e2a987e0873312c41cc46858c7a59ca072c01904d60dd4072466386a24b8a196c32d146518fe021886c8c7758343ed45cd86ba215a2e3c2ed2a291716301875480f3039c03c42c785ce0b1a261c37511ea08e446541bd83ce1d1c3a4878d0f6a2144372836681af06f49d380d6837b22ac2e2820103fe035c99c8375004a005c0de84c310ea173443c80c1047202e47a644c3837a08040ff80d7267218ec46b85c703c208040ff80d7267223540ae85290a6e0a542de88e107861c5c9b488df0f6e1a1c27387ad09860fac6c2463b81ae57dc0de820103fe4ce40fd85290a6e18ec49285c70a5e57f231dc1fb03fe41941ba85290a6e08e4194852f222906f614885c5040207fc06b933906ea009400b887510f203040de45c5804a005c07685c50182232c0de83748b8b08040ff80d7267223d227fc3e51ef90f0e38e93b6837b08e40de43398a22071c17142c186ea09ac14c41bd83fe0ca47a680b310ed035e06b88f50786232c1ba81ff047206f446585b1121506f634a911481af171446580d712161c4410081ff062e071418c86f50d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32443554c9fa2f63daa641c0431905327638c88f492ab0d644aa4c9bab8a325e4868708992737c4648d3a52541323e8f7904b08e249225e9c03d17a5320e01d803f1e1519d637e86f50ce931fe41a883b1be105ae0b5802c988f1c646234c798fc2108263ac6ff08412bd62aa86c115c216f22dcc7150b7112367ee80391e5d01ce039848c83ff11740ff45b985da16e242fc4e510bd009e27080268d131a2457a42a181ae0a82635c1e518d52aa62d7950092bf2aa4acd42818502257a398c0410e6131163068c44828305049c548418e3e2102139c71d04e5124e03a849298e7131429183e1004614942234c71811e022c0488029005931be2db85b5052a00a429e4571842615c21a6c3e5069931ae250967e82d705acb4640fb894e03ea633d16707ca45e2632cf7307d645e2631c56921b531865a28b268f071e0c8f883fd1f81317e1fd83e522fd316662f8fff08a2459262acc5918a9317e22684672009317616f958f0e8d260e20083f91ef90f9e1f3898288db115c23691ea98b30fe41ff916c98af183ca94929898a74c8c26d480dab1e20325e2cbc518a610047b54c55a32a0fec8b447b981ae1ee2629cbc522d11f2638887c8984b4e840c34adf95be3ef41fe91ec92834cc44a0933d10a52dce5568b8306662e7a4c1cc2516e6260a627d56908f91e3e2db871b0f1e032c9e24c4b8ece1c224cac71b04260f1c0fe8994926724cc3844c41961a310457e4c498e361b6a623c81913121ad43844c4586160aca056c0ad07b9291e5238a3c90ff0d2443f8342988756ac1b34b45954a0ccc5a24c4186662a72523ca470666289261fc47108ba46821b0c71506c130ee02788ce986f0fec2018f7c8bb7176c1a44c35922e15e2618d40f088a1a622b8c3c70ae130be0c788a292db04fc4b64c2ba5d6028c29593c9076d30a62a188b2984b2dcc7ca4c2382da135260cc2551d4d303e8ad908304be3dca5facaab06622ae225dcd5317e906ae06b84bb0355301e1948aaa980b5b341db4c01a2aa3ad483d963122b92aa6191832f15512ffe7b4907b04aa44025fdc5b70b6a17cc40c88f50d6a08e25fcc31d02d6223418c434b869608625fbd10f17ee3d5c1298f2e97ef096412f906e87070ef41c14bf59a56332412a8d6e97d7008c4314bc9907e2f247934bdf87ca3eb25eec3eb236906a631a81a892ef18d495d92d112ed0f9e20083e707f23e3a5e5c71517952f56981878500360eda312d6970c492f4e0208f008c9319242bc4bcf8a7a24c63248930979320fcb1e4bc587f20ff47ba4bb1a2063dac12a907c92b30d642f985f10b6a25625d6c35703b12c5e58b8261162e095c8894b8f8e3617d437f961495cf2b9c7504b818df61c1c2fa4a7594ea41825bfc569250a33e255bcab704ae09848674b758a8e22ca573cae71d592dc6880907b04ae457a358c6b120c10e5e37b839696df14ac1db4b6987d23eb25abc25704c63d625a8c677287a19f2576c54715d92cde59b8e9704b63a6259bc25704c23a9a58bd65f20e52c2e0c7830906892bb601a95368a1357f4284825904be41d2445cf2f11163e120ffc03303fd2b9e1298ed0958706949b04ab7a0ba096c82f4a95a212094c8af4a75a1a6094c8754a659e6a0fac8594889a386222485f4a29aca228a2519c25f1ef1282e13082631ed127fe131916c93eb3ccc12e907293db0924482894e93d758ac4f5825d2c9927ae79182571e95268ea2a832f066a0ca45ee49958446264a496c92d150229941748a6a932716d42db80cb12a9264635e85930b8124b65e482e705da2f3a376c5b10dd9249e4968926931f014cb34498d83ca27aa2a9c54f0aa6580486645858096161249bc14f284d047608e92c2905b20b449b498b8d260c7a186c30d129d262640c8674930b1c6c322870893070f947d5498195c216ea4bed3450cee190c1124851817a2142187c59f061d1a6634c951092270664489497bab8603224bcd6971779241600d890492ef01c41db4645827e0ed4322878e92e352249618ca2861f0c3c125496fad3a4c7a392cfbf0caa3f0a17ac72505e925b603883b4835307a40d449698dfa0c2c17149658ae25a9a365c6bf0d95257e6c881c912bd258e269844092bf55bc29596a692b716d438d89598b6e1af44aac9170e11253637e830b05bd238e47181d89287250c1e2494b8a5a4c7a4a1c3cb0966576a3c8d2930f2111b623688529283214c2389330927b164c49bc6930a7924ce9e286490a7924c61d38578803300642c142af855e0c7c34c8440925f500454a492da60e396c0a98e6e9257116c2388fba92533c2c78d84591e211b2e3658708924f4c1c73149259ee6194c7bb4923abb240ea48fcf0b1e320fbc787491d923a11b4237916e923b45a42389196923711ac8044919827e0eca48bc64b0c8e14f226cc16d09b1245624490ee92275364062814b2b8516762ce8708921f2a348f8490b955a2e7c5cd9375172524260ec93c5029519be334866f0e112416011814a92071b4c1a446c98d7a1b24384490185f623fe33586730e1123ee19a8a7491df23bc47d91cf0cae470247dc6550cb2471247cc655235523de2e086890a7921c6438915e91eb206433b48f3817202dc4d948f1a2a60f948ab48efa2c24574329915a91db27b419589f8854f19542a182a691d71b6437e85790195) (ReplayFast.packedGroup 6 0xc5467a4bfb890613ca5c0caaf09ce2ea25a0c68d168124c634385510a8e47ea26fc6ff1261027626f809c88a72e042298bfa9a772eac2128ba09a6f12d425883b0995703c47924c05ad3a4c8a601d5ab2a7d2fee84f90a697eb13ac2768ad49703431c85b90a096774acc9364b1b9b3257a418c83170c1654a210bc217203111aeaf48d992531114e235845321752b7622095a309e52a9637e87030e0a24ca3e5c5950f95045608a82b494af2cec58f8327163528d623e8a5705da2e12518c1951159066e0cd819115b90c4eb1d91e720861164814424f8b3e0c4c1278a06944b1a4426d492b8e3621a436b4929925224acb1f8f9a93430fec1f4919e92b3017c2b48d369213009cb4848fb99562fd247ac6570cb23f3230ec5b10c390f5eab7830c819b0444a4e40a98d321aac1cd40198e4e03340c9801901520f5c14984c30cee190c5b648bd94ee109c4d044c38b4e36521ebc727052a00a42da85b711ea2fec1a783d6854f1904a90426984d228d45154269865e23ea0c9c4b5079503360668293123602a2066c0190be208d42ac8203052616940548295079612bc1e284c303d652fc9d389071c02169c2e08563088216541538359117a24241908df9032601c41db841f019a313ca8580b704d21e2c3a5895914b224a4742892b1f2e3e447cd8a098caa150c0ff495983c603cc0a78f0f07ca3c2a484c295003217c41e584af078a130c9d38e01046a15642e088bd0b2a07ac484841f076e004493b4909839e4ef40d348bd809a3012153c019046a156426193a70b8216542c985a70796241c2b18e01078a12bc2f8829301521c9c14a8d0b1412075c1e3829b083e24246728ced054e330a261c019052602a414a80290986293c4ac8348898700642f882350ab20a4c0548727052a00a452784c30b6a255448b86bb2b420b82261c7270152006414983cb095e293c2f88295018e130c45e80b72a1522f654f80b511da28941768aa4898708d42ac83590c4a37e462792770986211600a896e8987130c5fa88bd065e51a449442db86120b6a00cc845015208d414987270bea0e5c2c1801903062db4b4a860511f928264ce80b70c0121161498a090152246c0a18b810e4e0f2c2838844941302a439382950bea4abc1cb85d312120a4c11a80c72bca28247438676941312dca91892c92130a541e584af078a0d4c1db40a998060a54504861f178a1654a2e80a9052608d414685590d5617049d386d311e61d769898aa11ed102a6601861f0b2a2f14a2e96750e4e0a5401483cb095e0f142838071146208d42ac85c111d213d435d8573122e1fbc3ae802301522422504cc031ad208d2479c8f31411300e11a82951a752f5e5eb82e718052bce2428af299e7268c6a54ae7a63e248255dc5831a89006614a80290ba2174c00c4913818e031400d8912946b0cc451a491d966e2b9a48dcb832b9611f22e6c91d1ffe246c80740b38166173455d8a2b05d62b1a64dc0a907c1130e26196411ef93016062801b18092a7e4e089cd05da26624f7c0a903b121161cb81431f5e4abc6608c9b099a2112476ca9f016a2702471c8ed066227ba422c8450152238a4fcc8972a6927be4fc832313dd2f6e195833117b521162fa83c500e228c232dc8450cb52dc685c845b1fc12c6658c916c946728cc6798b7089873df47c38f3b0986399269dd64f18be01346364d37a63615fa699d289002a146a698c011076934be3528e78800b00141044c5f98be592c8b64d2da2fa194c8c04927816a249a4dbc0b9016e26da693c71d0da6142a06ec1ef01b9175e39385d69a47068406343afad4a0eba68ed52f0569346e3049152848f091c1434d178bd21452689c91705c10ebea9183af297215cc1704d118f0a2fda687c5e101d20a1a685c709027e193a684c91705b933ce12d826120c52a5692c8ef5021e0434451939494672a54844453b8a7633cc51990889417028c064453b99e6282c29d4925924a3dea435c0f710d5341e2aa837d0c55340e13d95bc9a031f8497947ab8f560f2a67fc64118f533d6a9782b699e73da483d826322bd33be3f0841a92a73cd40be8fe08a6b0ff48d4444ba4ae14d4231844a8a6b495c4a98534946f097c7e54899abfe4732445cb9b084a2e4a444c889146e222a0a1c1431131285e1f28fb0942328444d284a5142d226644c91f508063e52675c5f5255e5712673d38f2c1d338e2a38cdf8ad24eba378c4250de1337666e924108a2416266ec44f08d2410a66dc44f08d23fa2429c50510a613f251bc265146d335e2a892528a1341942844bdd97ba3e1a66acf0907d6404a669ca310be9333e165830903b12f7e2278f9096430ff45ef4aa3917a2cfc5908333154533368cf83eb1ef9332e36086b512a933162f095da993f20d49474af5833a064c0ec416d82da136a2bec0d7033e15f24a0caf50b7d24c649880ca90a71a44384446d9282214c237846c92731c8c38e862892471c8c49c428fa2f60a3c64f83ed1edd247e48f892307ee102481045bb8aaa2b8435a85ba998316641ed4bad98ae2a6a11fd4c10a6608fa08ac119022a2eb41594cbb8b320f8265cc7190ced32de316859dab465a5a2ccc5990b3932ce262844297472e8c215842513b52e8e4f18427174532be176847c99570cd41978b90994f1b346d54ca1965e28fc2528b349923)) (q (ReplayFast.packedGroup 6 0xe9c44a82fa8903064c2db85b50be617c411782290bca00a4374848105760d64665891712aa2bc43438b41120e04bc55846e9832616dc2da83c50be617c4149802909020d64665889512b6245c4aa8af105820e8c281965b16d62af2240c3cb052654320c9c1930b4e38041e283cb051a0a4c5de84af17aa120426e89070692031c4ba898289030b942d282930796127c1e28395090212bc23e89d50e2a079c1b387b30f621fd441e8ab313b6353469a86e90d512ace5d3953f14b112061728293078a0e541e584af09022e1a558cfe706265a646a7448188fa294c5c88b8913b61202520c1e503ce2692518c68719bd1f2619887c8911b352444649c7818e012c51844d5905613524dfc999084e2902484c47d15722ac45598aaf0e1a5a7c31b890889031c3424049ad938e26b44df89cf139a567c4cc4cdf99ce0c4c66f8fe694db5a7468540878c96021a515c699059a1cf24cbc9971455299e5338a6c9b5b115c8b24d97a92e36f2196c4f10659350e2b882249a830ee420e46a98e1a1aa2635d15318a70ff47b44c4d83ce4d940794b219b2e11f258dcb211a8117262a385c881071cfc0058082948b151caf185808cdb08ac1e5422d9b5608b4336866715c1264e76b80f11f2925d60978b1a912b0d644c94711948a2252001c2530005117e4ba8c4c821f043c22f444b893e112a157c445055d19261768c6a8b37177432442a78e460a9a123c7112d1d038607082468503073c14042838b360a0a452c2011149191637b86448d231a4462949938e36264a0d5c1e9035523260fe88c891a30804468492f85ca24ba157c11b055d093e681824e90834e6c4208eae9a3b185c2404c9f9fce339cb058e84948b0bb45224c0784620f125fbd6311d992df6b0e8e98969f22bc7b44a918452343c14c48f99a061c2221fc1eb0541108e47c91a686ff02d44e343298b2e4fec9cd424f849e1c22159cc9f1a1d0a16143829884a327bc48287ee84430944110812e84a30a141bf847d0b7e0a1438f83550442031c6d3837d00524bc40f8850305e608a414482331a7e2a4408c9339056610fc12883290aae16f40658ae10db2193c26e967d0856108a194c11926720acc21f8503018e1a1c1948bf7095e11046738e851a8624a2194c4a7151e289c1948a509523165c9cd956f1a3a4fea21fc42b13790ace06389e315b62d3c5be8b09016e58e208cc2b505660464989437f845e4bc2142c22106fa16fc2d282850ab249dc99380151baa0dfc52782fb1242140c223437f8b4a088414293271baa16fc1be837e850b08840638da706fa16fc0148a910aae16f468a80cb251200440098015009211f438e85030db204ac2238c07149e0bec15a929d02ea0a1421f8dad094e289c05c8a38850b12bc28382350532052c3278284980f0df45488557251200542df8221018e140c223812b00521c7423e80490b7a16541ac8ae10c9a34f460382e51b96363c1dc8cef1745301e11a821f05312a46110837d0b7e16946ea850306fe293c17d89210e6e111c220811b095e4c84548895f92be2ddc6038afc86ff140c6e9837e8a071c7427a850286ff11f40638dc705ca0dfc2208229143d0dfe063892906fe12bc6e54dd38e3a374c23686d90d1a57a26e9c4f51ba537560638aaf160627745d58b87136e077c38b832f26c61da47be4dc7a58611044948dc71241374e23e80c72bd224a41bf84af1b8e372e6b780b513a9371e23e8c4f1b8b02e46cb412b955e2c0c5d58b8717521c5c0954afb816e26ba141c2832add27be3e589ef0fdd2a96527892084434e9c2df409d95f62c145818b07013a2be20a2c6f7154901e60458221028a01e268dcd1b20f5370e32a90969b83155c1e5493d927a0c726ded1e3044936eeabc82349b7300441c94d2d9a5a45e26dbc8ef08f936b67bd8f0708d23dca6d2d03d1b470fac78d4d9795560bb45134d93878a522411a4d91aa5e0ac26c7cf131f8611747d94d8d896a2b5a5dbcbb7094a2982192c4e306490a1e96590ef050d362e0eb8707083d36261d185dd08352fe62c98357253a2fe46c2c359059a2b8243ec87d1f1535f620f841d0bba0ed26bcd2890ae255e26b9c9b315a210a45644c4d8836107403795c6941b28342158427189928365108425141935c684991c521ce589c7654481894a18dc09d93ff090135be5588a2718d62aaa498c0152a3d1a1e4988687214e150c8514d67859a0c2c3844ccd869a333269ecd3d08f935261ab82b082cb15cc0b2456f8ade51ba32ec0e30cba107261cc4f92905285638e937293b711f4b4f8d4c93ab35244ee49d38de228542138c38934f12844d3442393a6276c4ea89e30846278226fc4df1265359615d82fa952304bc5484d618e46262264bc505192d357e0cb92949abb328c956948896372a8c6798b1b08d9356e0e781c9034d108e31c842290c3424c329909a81c7038c4304d598842038c3f741b98df206e2503d52f140d042e37b810a97d7587c6f0464987561922269c441263e2fac2694d57954a12621a6c3fd07ca0d326aacb9b085627626a7ce85062633e47f34c4388fa29645d58ba7170e26c43898c432a7d35365c88bb718d629826a4c99b13ae31ac4ef4cd999b239da6a1c0f12c1535068ee83eb1f2d0d361a68fa6837f15a40df4d3f93ba10ac5d54d3d8942129c52d431583b2) (q (ReplayFast.packedGroup 6 0x6a6391866b0b323eba060c0c1052a4e4443f80df2b2a222a060c34327220bec4b486ad10fe037c0e482950b7e030402b888311c212fa06ac4b72b9a44b470440c1852a16fc17d834903524e4443f80df01b20d0c17284f707ba030418395e901aa0afc1dc92ad0dde34f469d40d5a72221fc06f82950b7e49540768a9b13061acc4fa8d3b13b6337a060d39110fe037c06c83dd052a16fc1a1896905fa03b4a6b82e3143e093437b8add0b0e030443b83eb1a76276c91940c1913a21dc7b28de71dfa3ee203ac0c1274e03040588295052208a4145807501aa0bdc180816709390c060f480f706020354058847f052a1276aca81b48603364408a81670d26353c18e42b1ab2a4e8a06ac0d701ee02f405f81e905f61d1c45f93e701aa242c94c8cf508da14cc5b58de881ab242c95a8cf480eb03dc1458291018202f405f81e9052a21fc0d2830105ee035415882010e6e54bc59d85c308da01d431d83c51bad0ac618082b1061e54644808ad681ab03dc05f81e901aa0ac495a811481ab035497542b186860ac4440430181ee21fc05e80bf05f61d1c35682b18dea4d6a060c0c105620c0417b828b299a56c407f80f70e320a543ef82730f265654335814b1146570c0ba8cbb0d1e35f46fb88c686030ac4060822f052208a407f82fb06020b2c4518a1504e630ec62b849c86031f7c17d8a1f05ca5334339868704e6110c1804673893e11f4058804f019225ec05181372672349c14a8a1504e613740958d6f0ce62f2c529946b174919ce52880fb16ed0ac606082b105220bdc1a0828b01ee03fc3398309022a228c34295b10962225a339c0f70fbe0d0434788ff2a325a4c05086990cd61c64ad88cbb0f2656546be8dea856303041178291045203dc07f834105f6333c17d8a1f0682285413994cd08860ac424ec68706030a540768c9f02550bce05193c88563013c61d80c901465a4a060c29105e608bc060822915c60f5417d82cb114630ec1e589d4818330d417994cd06020bdc33982b1051603fc06095ec860330d4179822f05f6498c16588a301ee03fc0bc897b009e1a1c0ad88fb052a16fc05880ed06022c245868a9d15fa382c2f68a0085e70a441178c3505e608a414582950b7e03b447d8d7115c6501417d847d0dee1be450f8bb705c612740e683cb11be531c9798983123a16c46f791cc93072c242128b0085e70a542df82f292170b8c37b937285e708bc61a8aef05760bcc17b8229051603dc50f847d05ca260c47d86872b620a54076849d078a20ec6158301923a0c04b05908d07f6426241dcb09161a2a7457e95811605127647d80b1052a06d424e883b1215260e02780c90146028418b804f0192028c47d80b1052a03b40da83b9251236f429f8aa913062c22577c22f186a0a4411482fb11f656c4aca87931bbe12741d84ac79bea3abc49e436f83d20dba19acaef18160cd45634e0ba1d23b3c77990969bff0a542df8dde893b0a542df80ed137203240278687105e43ac6ff9099093a3b426f9c3b3095e0eda351cfa11e663d0c73980650d452756343829501da16fc4178dff1be62a343b490bf1d4243244ea948e9c1332843774e07809e233c451487787d2100c79f8fb11f5a39ac43b8f2a9c070ffc2008f451e6a39d444e960a80eb01d40a54dffa1e24294b058ed88917122c25b46b38b4a398435989f5156637ee2f488b29bef58a447f4df3951a1da47f04def9566194c4ea960b21f937b6165817903b137ae14a888a8d67221c4fa82972c621aca163cb3516262c741638a3e96df1904a274a4981b6037c5b78a489bd3261c9328abc890f121c3aa4de79e8a15a47e54de5a5fa33e26f1c569043916662cc8a489b0753f42c047b984b209946c141b595fe2d2c5cd8b79036a2e0a0cbc1a30f72065a62cc6f90dfe1b5a3cccc590f31377e14a80ed105e2dcc6decdbd213121de02f887694ff55bc53f894e9bb73b242278ed297bf42441f49098950f2a1c5ef4dd9827e0ed26ebd6131839375650f9409076d374e800917708ba45c26e5c71d0dae167c347926a922324449614dc7ad3e2c326deced1239a58c48d74d4fa5d6237c29981148aa7154c9674d279a4e23ea6a6d15922c211648a94d4983fa01dc0164bf7a35a471c5fb90949a4f4ce44af4cdfa19a3bfcb189214927b035c49e4cd7a2d20fc48044ccb8ab23452653c2651d312eb62ac85bc86232eb4961417981560c440bc8cf49887156c97f4c41a632021261bcaa126422dca47dc8fb188130d61488348815b13340564b578a9e3a422ddc6fd0dea16ea5a2cca304692bbe5a28331065e2bba559c5470a86150486640038b1a000a4c9c2651e65218644489930ca621848e882631f1527d689a8ab313e92ce62ab8d1495672d5c89a4ab18f8e581466b49d5a17e194c8664993a36a47341fb8f86823f074c08f80e293072cdc1808b7f162d25d6a6c8d5a8dd3095c8854535986e14d22ffc3fb1ce914d629a8f888903109c59c41938466064a19cc5b70b6a30d444a419383260bdc17c950d0795064e2198481032636ac3608ca70aaa4bb431592ff2a1a17fc114833889a7349c2df44818866064c17284af04420da424093a70da60f141ca8c43018e04bc23e8d6f13aa372c2768f15132611c47e444b389a62faa240c5bf032700a414985f107960f140c984810966) (ReplayFast.packedGroup 6 0xbae6cf82eb04860ff47b383f910d64532175c0fd07fa3d9a04ec05d013a090c1dd8233052244fc48d88fd16d9090e4f790791ff6017486b914f0a8e367c759805f193201d489f409d81da27bc83c914f0a8e017486b82431d66027401a914b11660ee42f4966922a1090e1dd965c813b03b402e90d7229e15a44f790790a8e367c759803500be02043a088270b02284c328809d227d025e9e1915081074e4c87f405da29e017413b90ff04d627bc83c854704563acc114913f05120a2c10f80831ece025c12a8ea30eda1dbc941927d0486145c2c086511135020e02e828b045244fc1158eb304ee43fc4f7907901063fec175825301324502175c05d045244fc10f828915fa067ea968a388107053c0418177018d04962a386eb29b901760cf82eb1ff601747b3914f13de41e4114913f00b2053c3ba87730e7e1e8c9ed914529121abc09282bb14b6452c17884a1277d0bae02e8f6713de41e4175826304aa454487f813119690bae1158eb3045244fc02e8f6705de27bc83c914f29ba1dd439f952705d50bbe02e8f67045603c475942eba28a04948a58155010904961fe86af19460ee48a1405d84563acc8a789ef20f2367c02e82eb294a1dbc93e87730f461dd439f876d250e00d48a08547152a3fec0929441228a08a4a44913f0576053c51c832f05dd0bae0bb914f13de41e41158eb300ba4504092818b11be11fc87f8253045244fc4ff948915f245141ec82eb147127fe9788c4f1a9627de3218cb8824b08ac759914f1ff6020c0a78229227d020e4f79079007e151ca52812501061dd202ec229227e453c4f7907904563acc190854701323fec02c814f0eea1dcc39f87a327b64514a4486af0576296c17782f10c6e1c5432c8c99010a01749d492a6833f08ac7594099833e367c54a40978132025c8a4887921fd27be4f79327228627dc7b3804d1ad2454420283ef229a2b0c8a449f7a64e0ff48a149ef845e4bc48a789ef051a08bc89f82311d664c9c8a1854513de09ac113828b21ae15a4694950f0f2e207c98786512ad2246c11085af22a127be9939143045e44fc1188eb3044e00dc8a790d70032017c2b4829901da020439d87410f2e209c67c930f05763812349c2310d252756018854101e237ea349c22f0d2525a69938018913703c444d486d81f221b230dc2950c352526a3e87d08b1716342c59120921732ec011851a92071c2420893ed0361240652c847d05da2e1a47ccfff2ace459245ac6f7116900162a68004919b0e2c36f85211a611b56295852327da1b5213ec27d0469121e24381d8914b595c17d48979656270c2148b3287af0f5c4a448899476196432b90ca910305cc34c926103b121de16b8a06903723ec4774537816e27621bbc3770a6d1f3643b87cc8fab06843ea480783ca129431b82ed1a691f3625783a10f9a2f8c21047f3944a13f20ddc6370d0610c4a0187f30fea201c40d81bb266521de1d086f90e0612bc4fb486b834221aa06ac0d50e112186688888890a741f44ff8f6a907729c487847c1ab1e0b74302853c8f0b2ed447c47379e0a3c6412b8f008d7f320c5e9461b964a0a5430d8b14880f101c92246b387f636ca356d26722d24614226918a880f101cab891f0880f101c2028fc08d47106c21081d313dd1a4e11380188d0b068ca5e467380ce03aa2cfc0c115a9047e0e7811e8b0b166c3c744bf9dd204f4738449d983a303421489fc87af1f045438f9a859b2df412f8c18835301d40d493eb04934e9c09741a984920b3404e830115c607a40d48102859b02741668074860301d412481e901ee0b8e94992f8859b5654b2e42c181024c64670409d852a02742df93a7049102761248075013a18d49c894af03d2040c06c82c1038208bc14593ef07ba3ebc08180d90c6a4e4414a8053114a29fc284898285830274124829105f601d411481a327224dcc37b82e302224e640a14249825e01d206ac59f0499030627884e5159d027606080d700ea012c4108585017a0a4404e88a281834d2403a409d8e8e0bea03ac0c100ea127c3ef407580ea0924060828b04520a44117809d06de0b9414a87df142a09ccae795f32b2a543425780d907ba0354b14878515e20b34693812b08fa35bc1808cd481ab57cc13995cf01b20f743ef84af2b2a0dbc7d783b907ad027612480c100ea0a2c148822f052a1f7c50a95f3013a1aecb148af111fe233417d409dabe609ccae780d907ba1c7411482910dae372c347850901aa0bdc3c9809c81ab0bec06a8a1f1f5e4a6415f8a9a849308bc03a829104520a2c12480c0853b3ebc355829c849318d49c882e503de1f7c50a8273274e573caf989030682036c12482c1093a565425783d7852a04ac23e83d71add1276af995cf01b20f741c58fae85830b046f943d7852a03b44c183010172227478686a31cb658c47804301852a2b6c09195d284931afc14a85232b920f5c36588ff0bb60b3417d40c180ea0a44060828b045208bcae780db01b257cc0f782950b7e0dbc06b939105ca127417d847d0602015c4418deb078a375441d82ab0492142224ecae32b2a34dc6ff4301ab9e03640f782950b7e0dbc47d80d70c6a4e4417280ed05f611f4180883b0a1229fc14186ab049a0b34430852b0a460ee44298e0317ed0c06af9836f057e37fa060c075051608a4148822f0181)))) (q (q (ReplayFast.packedGroup 6 0x40cc2bb878e85e3281c9ae902d07020bc48198a0f00da0a544f442f184623f8c816804320b2151c2f282f1290928962f482631665285e50b83fd07ca3c6c4f7903c942f03f450748d1a74e031a3c7cd1f07fa40b43c780b11b491e3e2ab81fd0b2a0bbc2e085f10f1e2342500c5471401284e02486df140f281c81683bf0776413c8198a13103e4a1c3cb82330456403c7f6872f08f224ec23b89ff208d284e82c8a07205a0eec819856704623f8c1df904f0a8e160432c8233201d281e1158a07141f0ff478d4a07a0b23fb404782311fc60e0404883fb20b6064c807804318da40f4503904f0cb257ba503cfed04623f8c82c8547077a40cc500c9491dc927fe22282bd000127be0228c6c84373fb410d902d13de27fc4fcc5e913f127fe7f6877f043640b44f7804f006a151c45980ed29c63fe412b89f9a786416a3bfc547006a017cac4877f1af527be10d902d0a8e00d478d8da501e2100c459905b0bca0bba10dc05f0ad21cfc10d826b07fa3c6c2a383f907f6415482d93930c5e3fe480f82531b7e56243bfc76f085629f239fc05f0a8e00d43bf87970e7e207c040842b1dbd27b61138fe29313325481e494f93d252040338069117d161614a80290b09248e9fd895e91fb150c28a857f290a195463148f781e230a2468c71b052a00a48778077113e17544aa828d2b71226e96188d12a4521de87782dc90eb1c844be486b8dee1bf4381890290bb1bec0e5812f03421442422d3c3003121069e18192869b0d343b44363a52233e2195cf331ec63e1c1b18fb685530aa434e8d4b06560cc45bb441d88360a0c20e47f384ee08d23d1c235092a00623ced1e923fa1174815471f8e3e07b23c8c0910795108e211915286db2ffc68d41ed83da0db23a4c74904c6098479d416f81ae27b42f6816f13f22a123a4d0eb04be3d12177c59505dd08f611e88168d5f07740f08a3c8d2b076418e88770e1119fe0b7931281c314f43d080e08ce71b4465c43838dfe0e0c9824603806e2d2498c8a0e8bdb241449f45618cd612da0b5c1d901ae253c0bc893f02d5145e2fc937a88ff1b341a785a71c0216442b183d98aaa027420841db8e4e0a5401481db07b216dc36685b513110f660ed847f270e169c393851303960724af292db052a13f426284c70ffe136c1ec8923158a0a9c146896f003a24c4adc801887b34e1c28b85550cd20f6228bcb7319024c8c1a48a8e89b727f42138c0c88ff0a5439395e5018e144c0e2847f270e23cc1eb8b9488ff38042d382950052155404a87f287b30a540148603098e312a0edd5cd0e4e144c0e582950052076c2db85b50d7617c449941dba70e1c9caf284fd25b61c9caf28b730b4e0a5447980c72b9a144c0e381c503b613742d28bbd2afe0f646198a81183e2fc45698247024630921ecc29511e613741ec84c508fd0f6614683d888ff2c6c3298a171f350f66abf8b73255a12641eb892d0dfa30845f48a79124a136c93f822f0d56194c1a4964283370d4c0cd80c6873b35646f042eb908a4a2204ec59311ed025e04e8ea9012e08c483542e388e2217204ed125012e41ac04e9327222d027604e90d10ad2017c04b906b01da00dc2a280810e761d043cb882719f2160415d8651045e0a445279104813b025c113906a812f025c04e822921a1025e8929105012e3fcc04e90d101da08ac0498ea8837f1abc6514097813a434404b822b1d51025e8829125037e445c029809d21a207f40768d77294a58c43ba911d0e7e15dc03b808502aa448c1dc83b31946037c04b41bf85d644940df80ff01ee3aa404e90d101da0b8c7f9809304524412049c059029e024a171cd7705c506fe04e822b21a102760df809d222e03f4175c3fd1ea506fe754912501da151cb05409d81220274a239126813b44942b480fd04663d4c882803b0caa4eea04cc17d1539025e0978d6b026207a43a440938cfe0212041c03308e901762aa96592b2219bc6d5400193de41e402e90d7229e151c04e80011d6600d402f80831ece03c4b5c83fd2b1222cc39d914304aa097c13185e50f2e43fc8a091511a525adc2ab826b10820a62041c0931ff627bc83c914f00ba435c2b480011d66151c04c9141012e17942bf950f104e09ac3bb94dd04c2094c0419150812f453c0008eb301263fec4f7907900ba435c01a80992282012c02f809d0a8e025c13581bf04a6538c87f409781263fec04e8d9f05322a540d092ec812727bc83c914f00ba435c0008eb300be151c64c8569294a4af434a876d0ede05443cb927d177615fcaa086390bda1e72003c049012500064f7907905d6010c01d91431ece025c4f7907905d600ec7b3803f1ff6010c8a18001005e0274014805d21ae453c2b485471b3e17a42bf881f250e1e5c003826b01264514772839d2292103405285610ce621d40ca8790812701b41dd809285d7017486b914f0ad227bc83c854705d645442f493ae85d70bac7b38045013a31b48a493c307ca450a175c9ef20f2453c02e90d70ad2151c17593ae85e352ec41342ef8aae16f2175d14f0bd24544119913f00ba435c8a7856913de41e49dd865922960ff48a182438aae50ea04ec05d21ae453c2b489ef20f2151c04e914500ca32c412189ef20f200ec07e8f668487453c02e90d701da27bc83c85472c163aca04ec2eb2286027402480530485) (ReplayFast.packedGroup 6 0x32221bc43704c21ba221bd06704b64232195ce5d194e3a820c5c0bd03161d1c45142fd85ee311447f423fa876148421d420d8806000e00193271e65000e03f83ff1f8a000c7db812998e64a240098015047d000e1068f1707fe3f1403f81291f9a156c93c804900063efc2288e73007e10dcb024003a4f20124739855b085e00fc2a68203071a3e840308c991eee33dc3388f8725fe3d8c195800305fa324c7ac443782121db43ba87e30ea24d1c0a8814f1f7e3ddc3388cf725fe3e1c7b1800319fa143c7ac4129841a3c5c01f83ff1f8a1534101807f0b4a04a422e84b9106a27d440987750ee61d4441992b11a1a5842106c3ff1f8a01fc02993532cba4d647e68c731f6e39ec9a78f630a9a3e1c35280031eb231fc95093a507720eec7df8e73012e50b410640038a9a000a093c87913e9030e051873880ff0fa403f4097889e584203fca6f0cfe4e8c537867f07fe48a404b945f2462049c061903900fe05dc8da86a5264e4d5c85882612886486c21b92230927051c9f244378cfe025c2348b3e8187035c02781a109fa10dc06180c6886f06840278e150a0e04b495180f729a1049e537867f07fe48a402781a500fe1dec81c40c3a80a526494a86f502d901fe537867f28be48c42a48097086e488c23480c301da0a543739327274642c4048803f04123b8c3ba81510ea2049c03f443794de19fc1ff922928be48c404b804f1c2a1b7c993935709fa42c42578507097204a490d84c90eaa4c7c0e988a329a104a62a485f908ba10e43f587e30eee20e430e881281870fa4537851b14de013c1f483ff2452030c12b826129fe538c88640c3807e0fa453783ff2452517c91884690a9208243ba87511002030c90d9357086e195c8be849302ee04a408284f7088d124ea68931f08ee12ac0a882331dc510dea2f92310a9208243ba88010de6451c22284770951030e3b988330eea00fc2fc84370a2d025e1f483ff245229bc61d80c3012e4bcc14a80ed28be48c42a48e1501fa228c24986cb236a4c9c85882611305124e7718493240658bc28dd3272161025ea2f804f0b4a316465e81a5216204bc81c80c90146025c12b957a81870fa453783ff2452517c2d280c329fe3162061c51f274e517c918804f1c2a534406196cd0abe1c7428d89d32436117409690388cff100c5b440e181ae19fa012c02501c116660eb85988e0321744e343158e020c52229c71d08a51afe1c086be84f3165c13c40ab852a02aa382c19510ba216a322c7050c8916462c88bf88cbb011432e485195e625ba306c1e910a10c56306831484d309a4523499f8856109c60949898e4607bcaf6493f8d9e1b3480c44538d1a5472126c93f0499078667387d508a5077e0ee81df03c2267a4a3c4551d15248eb0c89231fc6115c85d492388aa11bc7ed47fd9f0e3cec7328f250e7e34a2055c7fd051602aa3c7c1ef078a040c27cd5b11be502ae05585be85af4fa411a40ab942a4e4c2cb956f09f21e3c12686d3065202acae78359012221b4119814905ae32e425b478f8b2e093401186d306520df415a44f98aaa3452266d55525e10fde46885be87573ccc83982592c850bc62ab8cf0835f0c840d78aa281071174041421b8a42177420d841f039208cc10d85731b1614b439187090cee144435b862c843b1c9c669421b8bba4bcc20f928f0392086c98589468437177420d83ab1b1212da0dac2f1205a0fdc178902d043a06d42ac83e50b7a165481e41b585e240b450b81b505e240b410e83fd07ca0fe42df8f1b207a415461c80c6836b086c178902d043a0ff41f283f90b7e3c6c81e905501ee3254a4186d305220a2c1798d990369086e10d82f1046a0f142bb878f1e364b4c07f80f705160a449f582f1205a347c1f283f9207a415464a80a52906165420986d3121a1b1c26684f9203e1a54491421b9d2a086c82c42f185e2284c74a47bb8fae4f7494442f18f76416c10e82f105de40f2178c2f11b451eee82c87bb0436403a3ddd0590a820bc478d8031043a0b9407885e92a6e262445990331fda0ee451289ec85e30bc44fc905885e3013cb5a905905e2281c10d807b1fc608d42a3804f0f760ee48198aed290a03b440f80c5250e0294682840f2079281e82c8989043708bc114821b1fc526268279059043a403c33d865902aa2a623ddd2ab20b60e3c24a85231fc61eec12b8ff885e308745999059043a0bc481983b9209e26247f1822f201e05545214989a9ba086c2a3876f24fa5aec114900e85e341640928cbd1fc50876178902d043a0fde1fd905a85e3262478d82f11ff2087482d828d0d560fdc81e498985e23fe414a8845809e538a178c21d20b60bc474a82950052179442282271fc6416412b812507d2100c819903d1e3601dc052804f29b200b2422c2f11d2a4c9c7f1821b20b1087610e8f1b05e23a5482c898904363f8c11788449313087478d828d27263fe4149905905e23a542f885e5044e08a47f18547131240cc2bb9489294a1dbc93e8515140e403c7f1901f04a655a2503c62f052a00a444a89e9920e0d224c4d05905e23a5410e8f1b0bca521440f92871a0a10342078988843b27a47f1905905e23a5401882950bca03c45038fed00be15a4040873b0e821e5c413821d0a2a08bc14982bb0ca226748074a0793da27a682c82f11d2a179410d80f115da)) (q (ReplayFast.packedGroup 6 0x3c92e4571801e23a22b1c00f114501c60078070827f003c09f4239801e08e2208c00f0821153e0078ae08a37003c57844c9801e279225dc00f2bf112e6007949c8957003cb4e4487801e5a5a22cc00f2d4d10de0079492885b003c2e2441d801e4f021f7c00f0f010fb60078764878f003c9494377801e1c220ecc00f03b10dc6007848686472f6c5f0832317f90d8e08c933886b3003c6b580eb13c90d5637e882c8573003c63d83d9057106a6007809103510aae00a82ab18b90d460078cb680bb003c02e42ff88ca119c0da42e98156031a11ed489255a43ba104d3a50d5610720e8c1d1203a08242018f08841308f480982092022025c13bc04f18d908f60e883e9203908260e883fb2039025e0e8901d08060fa41fd83ff1e12404c808901901fa04a4a2f8e83202a06d42a480971fca406c2f485692a1e15fc135881f0d560ddc7f84097801e074480e83fb20220fa480983ff203204a480a84031e12517c0da85f90a92035c052804f1c0e1d1c07e8e83052a084c43c82271fe23f5412b803515f208245848a390ee616ac2f485eb1066186404b886483a309dc0e88e831eba404411e8cd105fd08f60e88e831eba08f213bc1d11d0641dc0e88e8304623f5480882e900863ff413b823da0220ff478441d183a23c249e181d11e12406c80883710a8a0d4411782291faa3f940f985690efe0fe41f2873f2032404c694859504d60d3ca3a9393036a40547f8863f0bf208f21a8cffd202200dc0e88f0904ef406c1fc83e52032404c2ca834f28ea06d480a86550bf2116496b41d186a207449938fd483a30d4480d8547016203c41aa81b504ee3fc412a81d119aa3bcc3b782ef1fca49f42f282290a2a19547fe427786aa06d41a880310162335459c86ab0bca09dc2554357913652221aac3510162100466a893f05e10d461fe90108697003c0d442e98326404417482ff87ca404a174c2950b7e0ff41fc8f09203213d4a4142db95fe2e0c1978aac849b003c12642a39272144214dc5f908ba0424652425b839a0b6a11dc9b706fe2a7210cc889152e420a0fac1f5179a29a4174895083eb2f5c549411d823a35220efd3c707890356007828301a9075e00786cd0459072e32a81b4801f075c0e586df001d075e0eb800f03961c1c37d93870be9075e0078049009e4aeca1f41d58e22299c54541d18a8e095475141cb8df6003c0e58513077e074400783c704264c9c11a41d18df6072c289835906aa54320d3c1df1362265a007c35706aa003c1a193a70681003e0d381d11aa6003c1e384b916c2086442e8ce5199232fc129877e801f07540e8800f03ae0ff410c885d198d075e007823303ae21741fe8c7683af074400783fd043107560e882e5001e0754a1983fd069507561ac8355149d07460d3800f078e0d5c1ac83551aa608c41178693287e03b40e881d5195232346458c870a8a15a412c829b18ee322442e82bd05fe31f45e18a63020e0bb4151879b0b01075600781a7046208bc349943f01da07446a98371078e07d401b805f03aa36c46b68da129de096411d80810536331c39d8d8710ba38dc39541d5801e069c6a9822f0d2650fc0768351078e08c40e8855901ae075c1ac835504b6180c49681d51b4e16f42df837d0b2a34049d3878e84b737246c082590536339442e825a86a30f1c32894331ac6512c132825b1b61099602f80370a8a15a46c1425b878e0d5c1ac8dc904ca36020e8cd530ab20f1c1ab835906aa074412d8dc91b0236c430094331ac6512c132cd191b36053c15e8e2684b70f1c02f803706e207d41ac83550a8a15a44b080810e761d042de837d104e161c2ca8581102e194430986011b6a36a42b183ed1b5d07461e3835706b20d546468c8b190e1804a19944b19120af417f8b0e834f072c0e8835906aa10dc1a88231045e1a4ca1f80ed04b60d8c6468c8b0c020994a1980b11ac6069c04c8c7c84cb0d541ac83631916186c007829b0bd209921b1c0ed078e15a4007854506b20d5401b805f01021d0441385810ca218043594265878e15a42a2835906aa32b46d9842d0c0219441b1425b801e0f1c132829b04b632b4216803706b7017c6f2425b8a8a0f1c1ab835b095231dc646945104b6321a132c545078e0fbc13284a919190fbe1ab835b1b9a1ee46f88aea86a30fbc25d80b109920d446a344c984ca098c69544bb96c2086442e8cc904c233a21f7c3c7086e15a4007837109720a6c1a58b610432010c6bd885d0eda33b46618ce90bf60fbc0fb948689730ff400744379c9e0fec007442d878e373c6ce434b8696217410c43518406097c25d8dcc860b1adc361857086071554455876708210b8e17792df10c509b6136826104a63fda136cfe104b63f420fcc4372c11070e02f88550ca64c64437415d88e2153c181409b8906026a02dc5490bf600cc25c82e32c0e1a8434f87bd0f8a1efc3a9805a8273010423884b881a30134505409b9966008c216405b8e6219e40ee879529ce0574a7285fb020e07e4238804106e2219c06883050b1a205c02d84c90aca198a02dc05b01361caa068c63906a204e408381f900820dc43d387a90f4a1e7c42481c310624cb4a9980d10aca179c2c4826d0b9d143e61f932a899325cc427953289732d5ca6242c180c20b02255cf09203623dc7f244a9806e16bc459443b809a) (q (ReplayFast.packedGroup 6 0x3dc2b181790d661b249f3815b02e6496497f846b0a7e155404b8a9d0d5e2c0c23e8b0715fa28e438a84e306ce4e84af8409781da07e448e827f012e321402f8a74812f025c5b8427f956e12a458b409784fe025c22d91bc84ff09b4129845b2251093e55b8a74849b046430292b702320a2c12782fb05964fb40f7824c849f08bc1008233004a142412785232be60f0c9d383db2af604bc48f424fa5fe046601286050cd21c6417b8118840300943028c430e3219a41008119856a0464011824e82f303fc07b81790ac5080617b8c4280b70a2c2f140258da21b149b986cf004a23443688142804b1814012805b056d021e11a828d1a850096012805b802a49e2012c605056a009419d83070ab618140c486d10d8a1ae4100805b04fe0a640438d0f06ea14f4b5785a30cca20aa13fc55b0da21b1435c860504021d9cb5786d512a9016e19d805a804b0cec2ad802500b70b2416a82d304fd009619d855b0d8a1ae43028201004a1cec09f864b00b615e239dc2010c0a156c29e86b90d8a009419d86d105321d9cb5786d4804b021c012427f8c0a080419f82e10ece09fa306c0f70c19134614a80290ecd12b63ed885c86eb09ac1ba87a084f709ecad7405b8ece0a62006c00d00b506ee00681ba867f1b1435c837685a3012493c419d877e59720cdc95510320bea04dc09b03365b1a04dc59501360ef40cd8c910e4e5aac26883da833721cc2f8809b03360ef40ce94bf0959066e0cd819d2615066e96d834881370a5417881930b2a38042d3819b0be20c841e283cb003201dc2f9829311021a8c30384dd28ba026c16882390d02132c27e81a3067e2404627950b016e24a219fc29512422e1c5d78a41067d0b4600c8489122a193c20a82d10a0e0762351c28d10e9181e14989e889a34bb4a5f850b095e30c41a2441d8be21072256c6a31bc110762db82950052165433188190d7a18fc39c86d3051a107439d9489095a135c0e293b2895b165414a83e10026006c9448755032600641de96c6883b198c3698595083a181c5f58421039e04d464d441d852a00a42ca85b70d7a1b4c31f96ab0965066e2aa84d081cf0a5401480e7083a066c31085b506071ad4181441d81ce066c1bdc7210cd2153c3388555052a00a431087670c71066e26180e7a78617c439082950336039c20e94d906f60bdc446437b8cee190c15a419b851a1c8414a822906a625f2073c29506a612b407388b911820bdc146829529b21e4c483814b0335039e14a85f101ce0dec06340e78022039c636841e86f722e41bd93a71c010dee14a85f11182064c14693930526169405888bf0d32520c1bd48bf95fe27645a58a5517062de406781e326a122e634982950472031c45c867b046a4b7425a94f4917319ac56b48b38b2a14bc63648ad84ae5372382c705173922ae014847e91471b342df470580d2019c382489b8f9e5292395c4ab0e564c9424284c706ed172e25887230b95220614a9483297e031a18ac6fd062a0b7a0e0c0df0c1a0702168c2d905a2006241dc417107521be5548b090b622efa436d3e70d9106ce03f81b290d73b042018e6290cf3c8c201908890cb245c11c4327970e2dec1938bae90bb4e9414c485b88060fa47d3440f881e20e2428d5fb2ab6110a427c6ff121a107a252c4a5170d212618b82a88ddb2c0c5d78ba917421bb45c3415984d60a2c0ac44a596060cc45d7415982b256545ad415990922d6c526885116ca0bb414a8b630e2e0794076842506ce213c3d984a502761d5c3fa946d02b254fc019883890932d6c5b28a4d10a20bb414a8b630e2e07941b387b310925a0c212884e90ab0ddc346867890a30a441458b58909f213c3e6828b16b9213e1458b5e9073341403092c8906312bca02482d8bd20492409c23324a9200601482990f423bba13fc27f05311fae4aa888c81671804059899c84bb1cdc12e82631fa11f561058ab08f8b4bd40da89471d1d0c9648d847d172a2ab45cc8b791706295438a812306490cdea528035066d1efe10d946f16a9105e1fe83fb1e8902b60e780ad28ba14cc63c418b882e0762007c00f0315078600781e085fb003c17e4303801e0c0a34ac00f0d2905be007816e8f7b003c43547b9801e551a3d4c00f254517b600785ec82d7003c0b54585801e16123d3c00f129d1e9600787d485d7003c175419b801e066a3cdc00f12051e3e007886c88ff003c23f43d9801e0f623c2c00f12151e0600788808ef7003c3c24075801e01d2180c00f06011d960078d328d47003c3514755801e37623a9c00f1bd91d060078cce832f003c0cb4179801e05e239fc00f1acd1cee0078a6c8e73003c4ad4731801e244a116c00f0459093e007824e84a3003c128472b801e3012388c00f1abd1c260078c968e0f003c5fd46fb801e214226fc00f09bd033600780cc89e7003c27946f3801e22fa374c00f11591b9e0078d0a8d97003c4b746c9801e33d2361c00f19751ace007952e8d43003c57a469f801e2602306c00f0c1916ee00785ba8cff003c9724679801e33022cec00f0b3919be00789408cc7003c364463f801e24ca31cc00f188d0c36007830c8c4b003c312461d801e25b230dc00f185d186600786ca8c07003c4bc45fb801e25ea2f5c00f1309173e00789188b8b003c4b2458d801e19ba2c4c00f11fd161e00788b88b03) (ReplayFast.packedGroup 6 0x2e3c62c841b1746148c89d80ed1a721a3c505830103da257c0e88871180255ec16785a9162d0f5e0d281a1057e496c291913b0a7e4d5c9e1804f24f24c9c9d18165096a124c9d3812503e600fc0198ea107d23a72092c1d107ae01fc2f483e91fb23a24092902e87af40ec7f090571d260f5c81841f3a276013c0f983472466433477f9253242a0f5e44d8cfa868f0b3c03f83e90bd242d49038ee7024b098409242cf87d246e20f9c177227607cc1678d2f08ba559c5ef4159a9c6056497542cfa5621d3494382cf216643247508cfb21550b3e22e956683e70b3ca7181f3068e42e48de84d322521f3c405434780fe17a41a386a507ad0d1e50c8c5b084e2d5461e42cf81da0a5416783470bd201fa1a3c34707af0fa48d843478d4a2d0c13083e921590b3e85c9209247e58c477541f3a9c60d1c90e90b9237a482491f8eeb2252163c0f99631101610ac167434787ae1db440f882900fe162c2f483470ace15ec30b85b307d22474a5290ac89a74874904923f19f63baa1ebc07f0b1617a41a383730ace0f5c0fb881703e641b21ebc6150c26288c634842716aa31421a3c3e923fd0b3e3b7927d0eee0dcc2b3857b0c261daa15fc2bf09ee031c02782bf119e0afc027925b021e533407f80f7052a282c294935727864e8c0b2856306e20f5c2c0802d014a0e6c257827302960b3c169834725e2349c437887087af013c93c93270719043e096810f0f8604342b142bfa7460afc027816524b6149429483d704ee0d4ca6c81b718450f5e0b480f701fe02f41b8926d18ea135215fc04f2bee031c06495b1298e03dc07f80a109b2308c3058370850f186c0cc86e881830304273859e81830304616416587724e8c1dc83d7050e134c36f801100260e2c03e82bf270e14841da84891f720fac0b2921c89a70ee49c383d7050e134c26f84011f71137e1dc807c89a70f5c14383b900fa48ea1ebc3b9090623321c6c34b04690a1e1dc8495071a4e8c1c586df00fa597446992550a4200441da8483050e100c7964287850e0f5c2018e6c87af17a42018fbb294a1dbc671927d1e82145432a82291ee10a1e2018fb682cb104c38440b38a7219b4269853907820a1c98581f104661b54b6381eb018e071c2f8872707ae00a42c386af0b6a1f9433a86bb0b6e0c0c28d84df1a26146409f8bd502ca02cc6938c6a8d5f0a1c269930b03e21b540458539078208cc0f581c9038a17c439396c707ae19a42d38e01018e00a42aa80950ae2374449e87ff14f633cc1db8c6b2a4607564ce842703a90cd619a8c608cd319ec319c81b08f9161e14684d38daa134c28585bf0cea19ec3044539a0ee0a1a269c233050d0f5e14390770d5e1b4c96d85bf261607ac1a2809b03921ffc2f887271c020f0446c84fd0736123c39e40b381660f5c0fa42878daa370401483c907964b6c14396c70e4e17c42b88573051a134c2da88950b0e4c9c6cb853889a70f246e083cb050e5b1c98581c90be21c9c2b8828d05e21ffc319827f07924b6c6e083cb050e5b1c98581c90be21c9c2b882f10ffe15cc2698a7b076e193417d44d39b720f2a143d61b0daa4b6c14c86e509a60a1a285c6690a151b962df86758e3a1b3428542878daa0bbc947802904421c8c6b087930cea04fc2cb82868dab1f7c9f546698e3a16fa319d0ef091e08f2304c5bf11461b4c11045e380762dd228cc4f309562f3a12bcff51fbe095c829437986f22a2421389a8869f10ac21289b485d31b9435840c3869e3c1c1748fff27860d3c78382e91ffe403406183ff2012517c31981b4869f0d3c7408669080640321a7d00b01e201ec1748fff2bea100c806834f1fa608d42f18aed200213a41f5900289d315dc2ab859509d2146448b94888bc70ba47ff8403201a17941f582ef20050d3e1748fff080614c480642e98702178c1a78fef07fa3c1c1c0866925a600641f283f905d216fc801946720110d3e1fe8f070daa3f4c1a7825704a640347fe862f07f240221a7c6d507fa3c1c1a783fb20190d3e7e9838107ca0fe480190090b2a51d41a789210c111b561fe8f07009a0fec1f2900d2006156445945e38bc64032362c6c106ed19a683b86691ffd1abeb6384d28cd30f941fe900319a23c1a319c5a5201618cc7fe86a5175e2e3c2f48baa8c670fa44089002818719a41ff86330bc640249938fd304c2098c12b8ffd1e0e3fbc02780c28cd3178c0da855b24b6100c78346338bc618cc80283ff201204a41f490028c674c9c7e9807d089e401c1df83b920163a0441690008bc70fec7ff43078be6107201ec03d006e010c72e4305860a0c1c51645a398de026a28cc55705de027411c44e9851a0bba271c04f014a01dc2bb81fd298e0314306884d01fe292414588c8899f4b0c1db857310ed12a62a1931c827704ecaa54475a64e1a4a235c191017e02f43a3856288af08cc1a54439899e1e121e1c67106950c0e40e85b50b6e14b41818c9c86cf206428d430782462952182c12315590b26329803f11264eec3b98519106618ca034c30512ad019e03380690e210adeb5785891a8608d213fc9690469093673a8e5d04c23992100c7052901056e01f815a82f3115422b81b482b7224c3ba87510eda1f8c23a843909d24ac208cc8fb279a0aa204bc29105ca009430282330402046417d9263059608bc12680b101fe))))) (q (q (q (ReplayFast.packedGroup 6 0x98e05195c0849b0934195826304be3b42072c0230146039229cc0fd018d119e0438467018514be0db8a148a532e346578a5c83c7079c0f18a728a37121c6ca402b8e4600aa28cc72903e24d3c2884503921e2a34815846923f900f601e88a71d3600c479344c9825e07a4264448d8d7e00e492a850311a61232281c813093e1afc01c802f09f349e433d448d9fba00fc24644e98ab61814268403999063c9c01c8fd689cf004c00d813105410c1e2ca85c1060e16f21c6c5590719137e1fc8ebc823b548c08e86e289b31c543898b2489ab27042158b24865b1c3c2d5832c89a718441a544cb9b8e2c0a1d5d6430756094c12f8f58895332442844493a6ba0efc024823324f20af633d8db680171e543cb82bd2852002c6f1446f913211bc51b90c888df09844c9415382a6511222ec6552a71007e008801f003a56c444144418ce22ef2207c6b50d890fc611983c887af0da4a6b428595220a121c7d3eb1d1a064a192c325071d02de05a80b715390e3e020830516d90cde0a784a8860b1b4c06b86bb060a16dc2da8864864b1b4c97843058da64bc40db86d30d9a0c14110891b00810c1636689f684a317c444a41b7836e146c0be87df0da61c7c02086cd04a227dc5b64251896e193449641b782fa0104369871f0d9a160c48d417d8166024402093a70da61c7c07686c70d9a5654281883103de05f429085250aae156422083c512ee2084480847d1d0a0c4c67381858126072a0bec6c7106256540488041274e1b4c38f80ab01ae14bc29585330b2a34040be83c5278618d434b8a3508fa0c044af8dc5116105f60f784f912ed05760978145818604e61828b948083051436680410cf64e9c09c815d11e6031c49287d882bb01043ef4139816601069d386d304a206dc7b48f77028a01042ab8e8d04864c9c0b28d150186398c7918f6d1e96094caa8833680831b3412881b70d3a010409c838e808306dc1288f6b030a051436986c70d9a010411084af02f901067b48f7b0b065ab4395844501863d7c020815c836f06140a2837d299a06dc36986cd018e533492c871f278605144908503025504e67bd8f6b1ee217e409c4185a70e09440a2837d0da61b3428192f1064a0f5c30f94cd088e0612192c6d325e21b3428185952276517441a875c84a3051436986c70d9a0944b5693a707e202ac38f840f270e140c2f7859528ba4c4c192440f895e094620784b504a1103e05881450da61b349d3817d07e30884479417d828a4e9c6d386d301da02ac38f84b70122141c31a897726260f14993895f180105169d383f10da61b340a28295025e030c194817d22c2456422e823a86532bec54e414587e202c42da85b70da6035c35d8239028a17c436382eb18d61114149828d0652349a1f8c2950da61b3435d93a7018e3da47bd85b50b6e035c11c81450be21b1c34e840f1e4604bc061957b0a064bc427983f11ee20cbca21440f8a621a4a1f8c12f28d6030a128d3870da64bc49d386cd0a06172c38c867b0b0627dc28384f304a20f5c49088210c3d0f5e5968acb17d20cbc47843cfaaf60e3e09780c2860304bc18040c9819224142fd4347909e1872180d57b189e030a167c5bf0c8619bc4fb40f58c525a7c0da4087810e0c048b3408781ea021c75d804924f602cc167430187020c040438ebb18ce0ff44f78f728603021c75d80fd1ee64afc0438ebb01ea02441c84087a31a021c167d18f08063dcc1678346810f02cc0438f7301e200c403d830121ba089c841838f220e21e43f980ab22f2270c2078c0f22e6223c4b8438f9ee603c41fe825522ce319442c89c2810f01ec18090dd01ea089c1c792ab22ce319c1fc85951166520c8c585c10b7a0044265871b0be22654043438fa7860f2a180c301071e0f3407a925b18cd0e3e18083cd18c90c06109807b046a45e407a8301071a3dcc1fe932722cd0e3602688b2860345e48c789d51ee60b3e52580f504ee0e3c04883c907960b3c11a8301231e100c7b984e3068f0fa48bc4301859e024411a83cb079257d427493c318c90b3e048932707950afe66b83f11b590a1e03f905684bb293c17d80c284af04bc0e841f384ba1cdc7f082551fed07b6088939883572f9c21389f082f30bbcb0d841a824b02f43a3867e82371d04364410f97562e3452e8649176501ce08d957680674c9c02788d324f2013c0398033032a4be4264810d01ee1c02019c073057e496c292805b009e043c0198447004600740d580c4806705949d1805b2786496c29f82bf0a4644ec039810f1186350436e84b5120e049469d92f5006607ca0acc1eb10d9043e03982bf24b6148c89d852500b64e8c0278165031e066414381d306e2350492d8523227614fc9e1804f02b2248c3e2810f02f24e9c483886f248611bc822410f806a1f543b6876f250e49f408783e900fe4b54900415982ee44ec0ac8ba916062e840f68257079e42bcab3921883db2ea427293a7175d01ce02d812f00e6031c50a8c3480e7016c9e186dd057e013c92d852322764e8c0b2849f00e612bc25a812503da5a7c1a3925109de24220f6cab902462982087d22b241a33ec926407394162e0445b8b0280b70afc1eb85050a0e4e8c25a84fd009e043c92d85230a424f0c93c932702ca07b4a7f863b0bf6533414a807300b61862039c073071907b6291913b009e) (ReplayFast.packedGroup 6 0x1960ef806503720bac369819b8be60a4caf2834880cb08bc0cd823303720bac317803d03be3b7436984dd00ca0a3411485f10be60a4c14a85e505ca169467b836705fa16241a18681061e1a643c984f305990d9e0cd8065096e077c17581b90da608a42f885f305260e3a175c1b903be066c03285f10be60a5401482eb06ce0dec2da85b70d7a1b5a1c7c2fb06861cfc50f437b8372181c0ef43678372077c2f88293052a00a433089e885d75b1c0ef42cd94622fa46108b2d14821f220dcc2cd0466077c0cd806504520a4c11782950bca06e417d80e7007a598457f853707ad06e60ef82930336019411982cd0bca08a411785a71b2a1a1c15d966105d60d9c0dc83fd1f0e2dfc79d4367a34e2dfc87041b983be0a54a6c828d272609ac2f28233045e08a40cd82cd0b4e365403282932cc20bac17b82bb0d0e06e40bb85f10be60f941b38b7f119643946c284b9145644ea1b3c19b00ca077c14982cd2cc2169c6ca96a1239d0bae7618e991d9e3a940218ce2859b4e9c0dcc1df052a066c03288f3045e08cc063803d04520a4c2f282db07ad066e0cd8557037237420cdc1b90466077c14a82eb018e08bc9c3838f24aa066c11482930bca23ec22a81d107ae55ec07882cc837311040ef85b503364e1c2ab82290be217cc14a802906f60d9c31c83b9037111060ef8293052a00a411493870be202cc1dc833905f5066e22086bd03be155c2da819a8883077c175887287af3c942c38f8685d74e1c9d381df052a00a436a82eb0af610a2175c49d0a16077c7008557052a00a404e8dd10be617c42b885a70daa0bc41148293045e08cc2f282e50cd60fc422084af0b120bac3278d7f07ae131c15485e313b61bb2335c1df0af70ee40b8450b8af6077a24ec90703bd066e0ef85f10be60a4c14a8029033608e222bc1b1081d09ae0ca882083bf077c2df849d274e115c2ab80650dc61564032823304520a6413582db0dc912760ef85bf0da6155c03284570a160e942f093a7018e04bc4798d73093a13b478a812306f1142e0ef85bf0da6142c9d384570aaa155c03286e30cc619ac09784b709121214256846d0939115e0ef855508ad077e0ef86e90d7e16fa374c45703bd088605984b50441077e2df93a71a2a369c1be86e9046608bc11481df00ca1b8c14c880104d6073c372893d1541077e11986e906fa4e1c05984b504420ee40ef46e98b7e0df468a871d0da62854976851103922002372c0c711e61ff2371c2910526355236bc63f096d1b562ab85c08d9301b43aa43179b321f2c18b450bad8e142a07ac69d01e91b1e38c88e686cf16dc2da83668d8b04bc45080c28c37186c1e4441986160d0a1dbc07108320eda330c5b70b6a2064331456d83ca300c5f24553acae0b7a033c067173915362018f8c8853148c299859519dd080694a8b9c832710aca85406b95fa11f44de84cb0cc1019602e819280b315a42b390f4803b1534035836d24a6019400e8fcf0076080490a8567045643f4500894924663a7c2a98b9d036a016421489d88aa70a5414586ab227209542128b088403154c0b282008aa720dc035c01d00ca177a00ec01d036a00fc03590fd00da485410080650ada494c1b6894927762f1c397401d803a4fc2100c231219a08047e7803b24a608cc30b822b2bde43f2100d25300ca03f411590fd0ad208c48668201036a08cc01f855324a50196032854d84624332032d25300ca15a411590fc80cb15348fe80430466019490a83bd0aa7185c9dd4065845643f42a691fd0086080c2a9806512922054362876f24fa109476f46c58a9a0a7c8fe454d8466467404883bf000e492c30b921524a60db4670881f250e1e5c11590fd0e5e11e449d847713fe490a1b6c54d25cd05f66a6836c80bb0a542df805d02fa285202ec0910696017435fc6cd1429017614a805c8d5f109451a42d78e321af409f96ad19460ed4a37801105ad042e08581b711691a961488a4e8d3f170c2b14697803a05d4038400380063f2a2ffc5ff1ccd047e36b80410db1015e02b811e86d70dac14c46758626339caf78fe68ccb031c1f3464d8ab21a7a322c5670a8e016230ec5f1073905864d081608c3700cc1e241958262012c06281a1032a03f4151834a8c331bdc28845e39f1621f48768ed32136178c8e745c98ad2172230bd401125e021a30ad3db26325212248c7fb1f41046e08d82b488ab04bc45081d113ae26f419789ae82b730cc5f98bd1131a2a0a09dc45502b50356251813a814f029c06a43558dea0d5208bc1170921039600980e480731afc01c42ab80460aaa309c55b0cc905ae186816a837306e447544e1809e1eea0ddc4e1037512fe02484be8c170c8461b45978dfa19122c8c03111ed131e2cb859086470c8c52b44ab8d0e0c4c6738fe70caa15a402c81b487b317cc2f884ab088e131c3654059a93e0162116c22d052a00a42aa8e010b820f6431344c7898e17ee2428238892312444a5966e812b121c04a45bda8de328c00c43298b660ca205cc0b7139a02e44dd45b3816e02e44de45a9a08a17a4821459f9aca2dfa2c7c4b50165162e3e995e48b0f338c79d457b852a21022bcc5f1047215e404e43d79b0a0f5a2bac4af016508962ab8991047217cc2f88293051a089439c8d78844b15d42ab89911ba24a24008822505aa535a195c52f27d5)) (q (ReplayFast.packedGroup 6 0x1bf415c81f50772068c04d88fb02fa11f20d1c295018e01942ea819b074600a415c83a1077207d43ff81c903a60b7c0d18445276613f439e834519e633320d1c295018e066c1dc80651202187a0acd3d50d3503360328295033607d42ea83b9074200641498227051a4c0ca44803d074600a437e82b9013a15540ac87ff03a60b7c0bb853f0346085c06689750971085e23e806503360ee400c948905be0a4c0fa85a7052a1cf4155844900ae085c38084a51eaa313c30f421788fa019410b825104a6240484080c284a7240483e42518ed2240447c421795ce3a141898ce7189e1954129912b036a24dc88d40578846015c3b483e508b61c041a641a3929a0d0a0acc5d503ea00f437e829500520e8c04e855500ca066c15c83b900320a34981809b082a089c146829303ea169c14a847d02fa0aa418b926102b105f637e80650846015c3b483fd08722d3c71882fe807b01940cd83b900320a34a4485d52606089c14981f527a20a541bb82b705aa0b6401e85550346026c20a831702fa0aa423e842307fa0fe45a78e31018e1bcc10b41a38ffe073c18f82a929ae11f421183e511e246d432a91b882fb07d40cd83b900ca026c18b82a908fa015c3b4842280af426c6e1907a807b01940cd83b900320a34a4485d506ee0b5498181f50b8216543ff81cf063e0e8411393d1056e0aec14985a707460a54014862504a2015c063834919e613f401e86910652235202bc39500ca4f5438380570c5e068423e82a905fe2e9c4808b870ada296202bc05703460aa423e817d084622bc1a6883e84a3066c0fa85c10b2a0e8c9e8845683eb066c032816503ea17541288019132a117a128c1f50baa16dc0cd82950052019403683bd0bd60c0c44f8585096d07d60cd81650e360a54014806504a2006403683bd29aa0c0c40785970b9e52dc1d78ddd05261aec35a885509060a3c23681f484a3066c2db8915113e08e20cdc0b303350896b6694ec8337066c6518065044a3d7424a8234844b01940cd8ca304a208942f985f1003216f43df86c90ae6334498285712b9a2b7a128c0650a42155c2de419b833609441d8823100ca548c67f828d05260a5403294d52d8e076ca7a808710c218021d8c0650f450946032828d03360a4c14a80290aee0d5ca4482510aaa598415e42259bba0ec4a4d8018833702cc112806d15ca066c14a80290b2e198a112c22508c21254146822500ca106411a4461851a089403280190833328c20c8d5c844b0f2c032827f052a00a41124419ad4a175424786630be65a942ea8293051a0ddc20c81be88bf0a34a4443578aee01942f885f3051a0d5a22bcdf3276607243ff416da70e02cc0b6801686ab0c841548355063505b69c3816d0b1e341a0b6d38700ba00a42ab85f108ae163c0b644578b6a115a1b6c55106d91146228844f0369116e22d84710a4d116e0da845b243d0bfe28781d0832f323c17f8a5e822301443f38111032d0fd609c81d0864f0c84193934b15450eae47d816705510e4e2f6877a86230ebc0a4831103b10d9e231846103690cde1a48632860f1c5c26c8b26860b0f4c00b42f18a4236ea174cb2b159256b460642e38d620ba437042c1839a0b4c2ed4193895e08720bcc7df1a4500162a0929b000905b62ab8b96829f0a4469f405380a64d640d0852309fa348ca02804729324a5437a92b902d904f66a284e9097904ee0db93ea80d7064c294402f890e5a5200bc06500660594121801700d64e1c1c98531005e053c0bc801302760fac09e8ee080d7005c1218e8d02ca00cc032932724aa01ac20081799cee39747318e7308ba39a2035c0330aae4a2400b814f097d005e993801704863a340b2803300d60b8c0bc840121860b048634179806605947468243002e01ac0bc82e3a4aa3ccc7948f011e6e22a419b41798066005c9c3806b0aae4a240098e8d07d604ec858814f0a0104ee02e812905e21fbc937832880d70194791840107d6421483f804105e1005e0a7817904863a340b28033093e155c94480170026080c0328235196a0b8c09d806b07560894b5b406b8aae4a24008938700ba019418285bf05260a3443a8c4f00d50c1602e8065060a26f422f82ef884e2c02171c0650aae4a240098235196a005c18382f105de0b8c14983ab0606356c1804179829e00d47468165006601949c3805d07ea17940bc83670856142e212883886cf01742f285bf00ca1bc46e9858f099a0d9a1fac547006a091412a80c322e2374c7b6956702ee08ea12ac03504161dbc93e851509221954078809303690916a429537103e109c122414f8aae4a2400a8017029e09542d38e01263e02742fd4255829e155c9448017002a1c6c2da85f10eca1b2c346863e829f4e1c2ab9289002a0df42ba931e827704ec7e2919320a244bc91c924f029e0954421413b8a160fd47db8f1702763f32285d231207204ec90d4501a16a42b45048fd8858300cc798803102ca42a42a1865501e20b02263c28b2911127604380c308a211a48c444418b421402173caab144e0b9c5534413934e26aa1c7c4a3094e28721bdcc5f014a593a062c04f01890afe15f80c286cf28341bc842508560bb44f9430fa5da1b4497842fd8cfe1bcc36e42eb8a6a44ec0b042cd90120cfa023c0df03de1e943d480472be5077e244856083731bfc20988e50b9d) (q (ReplayFast.packedGroup 6 0x426c08f817d2126124c74c81d1057a070c0c6c22920bd05f60be80331e4905f60b2849302da02c474c8cab023e423c01890990a8252aa098c23300cd047e09881a3023e47340c683f68263047c8e6816d02fa469a08fc131023e01fc0c682768347005c8e6811f031a005c8e6819b841a09dc03f418d826a124c767819b009e06348e6807f07fe471c0d18033025249e48dd91cf0a9206bc0e881a922ba23bc0ff41af826a066c019818d239a0ffc8e380d70fbe014a0d1c1352746066e09a82951f0e08345ee8401239a10d48e38065036d063602e92aa82fb0ff47c34135826a0566032832a826b469c1fd91cc8263100c7c3411f87f6469a073c0170a3d027e00b8868813704bcb30813906920742047c49b0135019e047935d011e1c9c00b85f504560e5c03396c504620a4c14a83bf26165794b6381c5038e0b4417080c703aa28a409495c5254219e432f8ef513d626b424e8480811f027c0738727002e17d42e885d7072e21a425a80cd05260a54047811f29da031c4f792eb06f64e9c48381a502c253c4191842711c62a7a08fc727002e3ebc0a18679297e13d41a488fb0a69039e04f80cd0e4e005c14a930b2bca5b1c0e3808b072e0f04063821d1f5e12642628678819b1c9c050c017255d027e14a94d50e4e005c14a8faf29ea33aa04dc08713d63282039c15112b1019e3908b5080af06e402b4059802e16fa00cc42b084e2b4456480192d8900f6097813905b6074200bc16d0be2005c00c803d078208b400c803d0782005c14a8555115617cc2f893a70cca5aac0664017813601642f985f1003200f414a802900ca019c0598575002e08ac04785790dfa01cc2e089550082047c3988bc480e700f400c82950052016404d80b3045615e437e8067002e01cc03282930be617c429585b50b2a187c06392dd013e028448381eb0c5e1a541aa88f080cf0a4c033409b803200f41e480170789019e0338059007a0a54014809b0b8210a4a8580e3884e28d204dc019007a02cc00b83c50456019c2f8829500520ce452740678b1e006202cc019007a155c1e2822b0ab216dc29f806501ce019c04d85e517922c6c02c882701c61ddc35340598afe23f402c40e3903e209c9438777053e3e347c78ee51e79019e07380190b1e00f42ab80e3078a0a4c11585590b6e0a542f28067025e00e447d8b210b660f5a033c0e7003200f42ab83c501160a340478295297e07ac21f806702620d62073c0190b1e00f42ab857501c60f14149822b0ab2149414a85e5018e5364483931f262a2404255847c81c700642ab82930b6e149414a80650aea039c07180c729b252fc483931515ce129437640e381c6155c032861e81c7039c00c803d0aae0a4c2db85250a4217c40328c9501c60e72073c019007a155c1e282930b6e149429085f1052a01945aa8067044a038e2d194bf11f631aa039c28d00ca4e4c355861e8033006403296c7064a01cc261867a80e7006403296c700e6076c04340738526246a00cc305007a0a4c14a80290032031c479807301c62d54b5584f5098a11fc3498b7306923df47c18f8b128a3c92071c3050526006414a80c711e601cc2f880e30abe169c5b980e7068a13fc7c040e78e4e4dc40b9873d0736141c242837107b209e415740e38e4e0c14149803d00320a5406388f300e61794648886329ea039c6cc80e315423dfa073c41d0691038e6cc8aa11f0e39947be80370a8a0912039c30500ce37841f38065064a13f2033c03d0baa0e745aa40198e4e00f49ea861d00320a54014890708fe07ac182803d00ca2d54033818d1a46160430f872727aa0194149803d0d4612dc488892c80cf01941498295274e0c1401e84db003200a4483847f0b4e1c9c9ea822b00ce039ca6c84b7088e2444552406780ca0a549d38305007a136c014890708fe169c39393d50bca089c0f5806700e6111c1b8827d2ab5019e01c86871d0a24841898ce7048a095200cc2950052241c23f93a70b4e1c9c9ea8305007a01942f2801912621e9ca7a8067088e1fbc5aa84db046200e451840cd8b2a23746f088630b8204d401186fa812b36fc102820700763e5a01ec19b007a155c1dc943b012900f601e81f503360194066801900da0ef470083b2819b00f40cd809d8aee01dc6f94095807a0194b529387003100f601e822b033600f41de85d500ca17cc02b8243012a02740cd806d077a0ed429681f51b29027646084b6812b027401e80652a4617cc14a8029019a02543ff80e3008a0f9a04ac065033600f42f995230b36027406684830baa015c149829500da203c0fa802919a20254460846d149e06bc483834918d503360cd85d5007a015c2c983bd052a03343ff94f50ff1033626e819b0906175401e805705260a54036880f03ea00a40e480e3008a1bf403280cd0a3619da066c68100ca16943018a4f12420c9c5c389dd175e079c9d8409d833600f414a83bd1261015e1de837709121b2201ec19b00ca00f400c9137046900f6113819b007a328c24485772a0e17540fa82950052019414685f305260d5c11c94890a9e14942ab85550572015c1a4894d02b1015e2bb9507092e0a5423e8057062a07ac04e405788fa1054b308056813b031c47d8329169d00f62f9806503360ee400c8293051a089ca44803d019a0a5401483a3013a155403285d50336) (ReplayFast.packedGroup 6 0x34c00c89b281a723cc0d687b70ec604e42768186814f05140c6807d028a0d7448d80170bca047c0d180a7146608cc114891d049e167c067c5470a824262053c29500fa05141ae891b035a1ec43c381a3023e029c058823701a6099c2a080cf028a0a5400b807d06ba246c0d687af0f1a274472996c513f5033e11b829500fa05141ae891b035a1ebc3c687b70e96047c05885e503ce2d2c06780f30b3e09ba069c237052a01f40a2835d123606b43d7878d023e1794033907b046a3ad42a3803504262d2c1378271019e034c2b294a8835b0d841af81e71405068e05380b100fa05141ae891b052a270c59a8af703ce1c545f280cf0f5e31343c681a3002e047c2f281ad2132014c1fd908c835b151ca6e85c90ede09d493e85650afd068e00b829522be0fa41fd915704ee454a053c017014e142457f418d86ba59849d382da82fb4e9cb3040a7828a0d7435580a705b605f40c681a3023e151c0a2835d00fa179411982291cca167c79d41a3852a23ca0bec14506ba0b6c03e891b052a23cc7b440a7814e05f20c6c01700a62c42053c01700fa05141ae891b014e14ec0ad40a782ce005c434831b072e05141ae807d0e4e07ac053875305f505f600b827b168d058e0d2890682b70a544e180172d8a109c5954159802e5b1414a93a7140a109c60b41458526005cb6282950355046e09783f480fb0a4c14a807d274e23cc063811b07a60b6c9d38017025e04e40e88f191e161b442028f148237179403e8295274e031c479814508ea08a40978139091a3c0478b8ce31e0501f600b83970526598400b96c5051a1c8414a88691a8a174404d81eb120e13dc56b815907b612c433b885105ee01f41c994d729fe3ebc1c586df0a4a0054adf811a80fb0bac9d1807d10b646f20acc3d3002e5b14149829502b221a46a29661042a56cc063937f120e0694175415982b2005c0a14159802e5b141498d450ba2026c27b83db1f5d051600b8aba825b005c1cb4115822a07945cd8721066216c49fa93d5173104565cd8017052a045450184272d8a305208ac33103ca091c3d885b1173620f400b82952a625b1426d410384524672080c4a3261103e635585da815713bcab24091811208d2006c0f9001a05640fd80911d0e013407b80ff05220a2c97d86310a4a045405581012a06176a080c2fd017a170a055c091009a03e400693a701fe0322048c1ef0112040c148822f01b64b4407c800d02b207ec9938091274e1a941a087190d1e04045b683cb078a250c3cd80aa8203157405583c516d903e6148822f044e003407c8e8713ee056407b81fb009a049405882950642080c65e834104b6158c3a380a518be2c842948c4f26be1e2c3c487630f6a28549b584dd28d6061a07cc15901f20724113932702b6024207cc0892b9d003604481010c6a4e44006822f052205640fd887f264e0d0c11381c901be04b400a820f02b6293c07c88e129ae262c31688c081f30c2c07c814482b702249c8952305c2044c3258977078a246a0a2ca4f056a160c29987230fd504b606f80d9264e49dc291811187be3eba080c29103f6013407b810101ee0134743800d045e0a440fd8349051604943188a4f1182535a006c22f264e056400680908217022408540918112089c048916d02173dac75b90d913aa45aa006c29103f6013407b800d020349dc1a4887f0a4a0494a79400d82b20a4404480ed2692089c080800d22da466486f89671d81040674395170b9900369a480c3052a3a1c0448321001903f62f485ad02b500365d585e91d7e44f48cd800d22d503e697f81132bad02ae53d867681230e04b274037845e0e04048805d015600dcb2740ab8702209201bc28b044e024402e80f9006e0e041fd80891cea09640558eac806f03b401b841704ca0d6c32882bb0d4903e61c08534812308bc1c0809118a614d448d817d16d9024611780890c6a03e404880fd1bf253aa07ec52f134503e607c82db011218d49c881e929d606b49d38111109103e6145838101571aac7d74091852a02ac2ac9313158d012e0448d9316d9003e02583c7001e04b2046c5af165102261198089274e0cac048935d03de023407c80fd04620a2c3d481391f5e1aac0f98afe811308ac07e80890ca202449ae832b052a20bc412883b046215a4a7b95252775022614a80890a5e16fa044c0910522246c04480fd2c9d022603d8291020203f404441018122246c07e8101033a021a080c49f01f204041e38049046202444c7957f025a1a1429d40898122246c04480c304620a540858177028a2ccc46d8b1d166a0c1c0b183910a7e156c0488a3f03ca0d943d9879f0b722cbc115878f2a4604dc5898759058a129ca508888828b08c40b681e90516124c048891b052a03e44f5830d026e0e44291855b04960cf44178b9f173629545c1847d0e1e50043ac410b8122246c0a2408981120404190804901220a8416d40e181ae063497d804d1ad2148c14592eb0346038423589870dba0eaa070c8fb12be042ca5880e08347003c410418d81ae4e44170810b055223ec0a081e906de0144441417d852a0b3a0bccf850806470a029c05302da4262029c053023e15040be909309263a6465585e902f241ec0aa8c412d7505e608f80531e4a124c74c89d50319014e02983ff2129014e0be80d728be068c0bc80528347)))) (q (q (ReplayFast.packedGroup 6 0x5a437a87b909ae170c2168074807b00341d4808903de18ec01e937304821be4979913b0c4e0d2a01ec00d05220ea405f89b901be24d40f7806503221bcc4278be92746045c03885c3098214143aa4037801a0a442128be7075208bc4dc80df00562fcc2d5893503de019401b80bf032a2c7401e8bed0c76139482981a5032211ac37981d100e2131c2e1826d056605ba01ec00d032a01943eb84f70066414c1fc902a806f0034148842517ce0ea4058802b17e616ac53581ef00ca2b0427881dd065a2f6401b83cd007a2fb40b98437008e414c262800d01120d2c14580a9299a0b2caeb4047821a496201ec15f26f21d6c0c04037801a0ea40f792f32baa1be42ee85d9280a541c21b817300b500ae0068065274e1c743ef8a1504e600ac1d48047137200cc31d81df0d8604e414385e920560f9481d402b884a4e9c3ef849f001a0a441728a7717ce1c5c174400fa2fa17a48bf400d801e00f424a800f011200ac00692f1044e57cc01e82951736012c1958abf006e042c8b6404b801e0224015800d25e2089c9c8803d1236044c5b6402b807a003c006829500562e6c025925f02760e3455e404b801e00f400692f102fa01345b98aa10d1e0344a78402b807a003c00692f112363a1c0158b6c807b022402595cf01b2036caf9803d00ba003c60383cb1be614ac088404b801e089c007803d01ee013402e9595001a07ec97d84c90a46012c05d81470d4a44ec62f404b801e10ec052800f1d0e00f43c884af009a017400692f103de022406480e102c100f6993800f812207f4145829100de012ca44803d001e138c027806907720f543ef846b28be0cda034c0f700ee07bcb5281bf13721fdc979400f812201bc04481ef051603dc025948900ee0a440fe800f2d4a2d140df891b1372070417981490d66158c1958aff14662c2c184827302e9016e0f784fd2276144437c92f2801f0a44048866d03fa01bc025807703de0a2ca44800f00b60c0407b80ff05e60174034806f012207f40258077011207bc14594890cda003c02d94cd01ee03fc17984af05220a54076834106921e0450a86d109760b042b1830905be191c23e812b15ce078418981851d0901a604481f9146624741fd8b2100d209b4197946a80d303b409a81d10126426202dc0f7017e11ac09288c4809701bc044861b0096285406b82912cc200f448d81ef0a221be43ed806f01ee127c0488213096e5a84151831127d6040c06982c6809700f406b806f0522022409d805b078a246c05e403d80de07bc14580910e4628bc120803d0dfa190c6a185c500220644064403d80de0ac40f782412b2a1c8c148828b012219dc01e804b00d205740c88458807b07f4235809b05a618142b181890079026e23582a5039a182c04d86730235035e1ea806f0fbe07bcb2a829101ee02241e4813b052a03b43d293a30a96246c41791751d8245b403084671909023e3b887c680df024404495cf00de0a2c195808f0e465654571897d0cce0f4c2cc8fae811f022404895cf01b201bcaf982910516035c3ef94050dee023c07e83c9123503f60fe90ef2d4a522411e84cf023a19b4af4838928b21f5c19b408f81ae501437b83d501120cac04895cf00de57cc145808f291208f42678a1b1451023e044808727220f2424d808f194249a414094110a75035e04495f30522045404495cf01b257cc06b827307ba0cac51440d7823e024419580d701220224af995cf00de03fc195829501da2c2407e886710d645d4a939198823f0224af98291022b0a54357852881ff43bcb5283a71be503f60448295105e17a410683c481af27ac43c8a2881a70a5407e8b9a817b02f49d3815c817b0a54417966122be545c62a40bb83de11ac05f80bd0175003e07b857d001d02ee30c880c810328441c78080814f3c4c201904c810b39bc2018ef08103104c4d2407d87a612d4314405f80322e6a005c05f1da201f400593271d31017e0b68ec3002e002c74c83e5175a1654763400b80be002c0b680811da20fa414686ab1d8d0206040811f00be002c0b68ed10bd2080c58488450499020614a811f00be002c0b68ed10bd22c2408f816d1da217a4101824d01ee02041148ea504d6074401f8ce2810303fc051804f04060a2c11a92eb28a214ac4648167141501f61fd8ec280bf017c005cec300160fec768400b80ca3ad41fe83f907ca39947668ec7001604ec205405f80be05b4768405f84062cdc08f83ff08060fa47668e651d8e04a4a2f80331d923b4c76585f9089e04cc75a8ed3023e019476883fb1d8617a41ff83e900663b347638ecb025202941648ddb03a2512414a8baa8077100c0b6803b0162151c2498ed101e201f4249816d1da2017c28e876f294901f603e8dfd2b12549c3ba8009235e1d1405d83b902ee05e40a8825680bf02c40b684931da203c401d80850102017c0308749235e08a41dc915f02aa05e203ec54729ba3a8c732400b83a20b940058ecb057a2b34a2f8ec2801700fc08f820b0ede49f43b988330eda151c03e80a71da6195428b8ec9090611147588761001611c4752887b1d85029ea2f8ec307f63b4400b81d680fb047c06b8ec525aa1174768847f1da5006623a828d003201f40ac81450bca04540ad407d802e0a54b6288bc8033029c14a807d028a0d7448d8321002e0d2438d92af09b6) (q (ReplayFast.packedGroup 6 0x61600b87328303005c2fa401d803a3bfa020c065008105f627094c682f31c340dd416180c23262070c0e10f81047e08f805882bb11f4051809301360294048969f100d047e00b811f1116059c35e86d3023e05e49d3801706fa0194266816d027e034c4cf84af02b9034e069816082f3005c1be93a702da01942e5815d8966057208fc6c1002e16ec09f85552b16047a0b7c065064904862aa813f002e04843374155802e0df209fc06501660164192817e8273249447a872482370ef49d24117825e037c07a40998396030a047cfaf07a2050a004c0090bfe100c76c400987fa17fa002c16d00660024001935302da00cc0b2855b28764c9c09c8009011e495403e8005049a39a42b58e5c800b22740028f290bd20912002c5e9113a1a740028261048a3dfa002d4dd27720012047c89d24aa023c79a400982724c9c2ad943b006605b49a98403001209340058e9302360262004c13f080604e499383d302ca05b49a980f1022e00ec2a3825f0e5a549c0048743206104fe2018139264e156ca1d8165006605b477d846f2192484407880612ba104e609f8403027e4c9c09c807d0da24d4c019855b287649540b2816d02de0554200924c82df04fc03e86d10ab650ec0b684011ded05560788155080248320aac50b15d904fe993813926a600cc2ad943b24aa05940b6889d027e023e7d18fcb1cea52b4047413f82da4c9c019889d00fa1b449a9855b287649540b283ff0006011c7cf82451ce104e603e86d1006605b409c8f3107fe3cd209cc403022f01f40b6813f07a605b4a2f8139022d04fe3688401218904e61dc816d26a6014c2548953153a046e9d3807c822f2b64a2f8a6508060fa479540e595420baa062d3a7017902c605e93a7018a34940628033093e045c0b781550452036c076823306d202f40c781a5032a066419080b105ca12bc25a861b0a220e54662870b0dea0394217931f0a5a04e411b811b10de11f4087813f1c562e445298d1d171104fe3d987b10fea1e1c23d82671609046e172847d170e29642b68ba681cb135c23682b31a75031608b8233079605bc0aa8229017a069406280e50df2501a08bc16f02aa045c074888a822f05bc05e8199034a144437c850d04824e9c1b4832101620b9433f8117046e122c2568b9b105e046c13387890f6a38ac09f416f82c602f2006c00d137d05a6006819a803f007c166406b801a01aa062c00d0189059e006822082c30034362415f801a11520aec00d0cc9056e006820082b300341b54155801a0e9205cc00d0171053600682628293003426a4147801a09da0a2c00d065104fe00681aa827700341a74139801a0a1209ac00d0c1102b600f80ac826700341bc412b801a08ea092c00d034d048600f87bc823f007c3cd4007801a001a08ec00d06fd046e0068896822f00347774115803e3422089c00d141904460068930821b007c32e410b801a3552081c01f1aad03fe00688f281fb003447640f7801a2a7a076c00d06a50206006808081d700345d140e1803e245a06fc00d1141037600694e281b70034a6c40d9803e206206bc00d2621034e006950a81a3007c3f040cb801a53fa064c00d29e9031e00f83ec8183007c0d840bf803e032a05ec00d018d02ee00680ea8153003414c40a5801a2772051c00d13cd026e00689d6812f00344ec4093801a277a048c00d133500b600f802c811300344e74077801a26f203ac00d133101c600689c080df007c29e4069801a271202ec00d13f9016e00689c2809f00344f1403d801a272a01bc00d139100ae0068a20805300344f0401f80520036015800d003e4e9c01b401fab2a00aa006c03d04e6022400f95f32b9e03641ee80dd0fbe1c740068065052a0d2c338859d278e3eba00fc03d04e628543ef871d03de0034044803306961adc02d813f003e013c6f9801b0d2d013e14580df05e6013a00fc03d142a0224006834b0d6e1c743ef803300b604fc67b809704e607bc18c831b014620d40e7801f0f5a37ca02dc089078a00aa027c03d001a02241a580970fbe285467b9339052200f43ef800d142a02241a58cf70ce200cc139806527da012e4af82ea80570a540158b9a808f17a4106403d808e0a5401e8b9a808f00ac01ed595006f003431481a8805700ac14a8037105e012a01bc03d006e00ac00682e51506011c0a683a913721edc3b1804f18663084541895d05221924613805b02d202fc34f405b81622b545b98bf52ac9013e0588a8303de0a44391824127aa308426e8ad516e65592025c00d0112012c1e18ae280971094044804b2be62e4a025c04f007a07bc25b804b27aa13dc0b486f509ae03dc21e8370809700dc01582912366012c27884eb1595013e01b803d0fae46cc1ea84dd00560a44025cb73001a0b94ad287b1107a022426984fa807b00ac01e8047006e0034172842514ee30440f2885f1655011e2128c16807b00ac14a8047105e00f2023c02b008e00341d4863b072a02c401b82e512ba2a0c6168c33029a15b43db8c270ec60eb430680c115aa057caf88c20808f00341d4863b1372037c0f78723145e09044c48191068d00f601e84e509d6306a01ec089001a0a4401b802b05ca0d2c30896610e6a38aa01bc02b052229ac5f984250b562f9c01b81212b52003414883a91372037c49a81ef011202fc01e93d509ee) (ReplayFast.packedGroup 6 0x18e9d3812d07de039c3a7809f002e0c844af8063032101b60958b3d1e1d012600f9544807b00f400f806e807b1c6c050812d07de1d3c04f828d009206140c4802500da00f403c8b53002649e41f340798bb60714151406d920e01269d3871b014204b41f780e70e9e027c00b828d0092064428492a12b5e018e7d784e929c10126024871b014204b41f7874f002e034c27a83db01c628a2024c01700061b44559812d07de1d3c34e85e5045208cc17d82bb00562d4c73e80231dea287c27a8443028a010692a80411cba338c72f404196fe3c747a38f0301063d02015c0170bca00aa01ec0f9068205cc1f1402b85c62dfc14b40038032000c01e8041046603b400b802a8083010400184330031010602d803d802e010401e800f120d00f60668003002e0a4c0318fcb07d602dc91792a100922a74038803d0239018e0b48824801f1c9c06684f7025a19e2001c5e500be019c13f8017001e018c001806d016e04b423a840307d6060c1499199245e049c07b406d801e005c0318003019a04b420183eb297e1c9c33c922e80c7003c02dc0bd006605c2007c017104a019c00b83cb01da064c0074049802e11d44fa4041836601fc3be80028057064c30d400f8bca017c033861a800f001c020800f009200ac02d806d0bbe3dac4298059274e03fa02dc02b01924b747b58bb1192217ba024c0070082003c015804580be10ac02d402b845645ac015916d0bd241f43f490d91dbe100c4138f6b0eee011406e8b192a36317c62a96bf018500ae2c78059026a4e9c29c8bc4801f08c40204007808208c4020800711a6003c0158147009249e420181388057012493c83e91a59003e020800707d241dc015800f0806017c7b7806700c6517c33d4063877614e42c581128057001c0a380470082012402f83bb00ce4b6c27c802b0226302421381e3274a2d9c1068d170806207c7b692871d3e20540de806301e5001e02088d3008241dc03c917f21120234003804120ee08ac86f9175008201249c18088811b0104115804120ee0eec8ba807922fe422402490df24f2022602090772332021c2a38049003a185c1648ce10186207c9438479230e04a4a5e927280f3010403c822b000e41dc86f9199211245d477287d1250e1ddc40f83870c2e082c01f9353018501e60209077287a00740ce90772112030c1df91990a8e224c3b68773250e1f8c419807922ea08fc14d918680f341dc772822b21bd01060208eb702da3b041f4886b028e3ae2020c0791d82137c020805880f30e041fd8eb680eb1c3431b80d502f2009cb4887f10bce196a037c4b5031d01a602a8b8d0856026a016c0790bc203a410f93cb251e25fc06b8441015e05040168c7100d2083c3f9406980de0ab408a4055813603342138b84807b00f41ae817700ea00dc190815e807b10ac58480cd05dd00de54e84ed024a0194172812300aa2c2401b8069007a0d7a034c071084e033458f4037953a048c276812505ca00dc07e95650ebe1d5c0808b2300e2109c58f87cd163900de54e84ed024a0b9401b96892ac900de54e84ed01f6015458482e5017202dc044884b093e128c07f803716620e6411987aa80ab2a7409184ed024a0b9404680550e2e577c0ab87b709461d8cab280ff016e01a43e68036811b17940928149153a048c276806505ca577c01ec0fb0f6e1d8cab28bef017202dc00f8453007901a654e812309da049417280552bbe1edc3b19565016e10940344055817a019407e808d1f123c649a78fc680a3007c33d404d803e014403282f905ee22d4a27950d00a2007c03288b5289e4e9c463868b0d1e1c6442b82f9009a0392028c01f0e321b1c460858f02de1b62026c01f0716155c36f8165118e1b7462c8013121a064420d888a803f069c338830f01b205fc311804d017e0364124801f018e068c33884b509620e2c5a082bf046a088c5b6404d8352188431181a708220dd4054401f8c4649dc06c81a3002a0154028804d01a21b3c00f86410cce50e40d5401f8e32007c117867c803f034400f833f0d72004c06c86212b8a02ec258896281774e9c06c80d1003e004c19f95c50ce20044310862306ea02ec0128015035205ec11380a902b20b7419d817503b212c40a540d1809a014402a80150c42188c0d68667035e103c068811e835f1c6406c8013002a0154028804d035a199c36d868d0d860fca0d6c0d903461c6409f86db0d1206ae2258406818f06ac0738623034e199c0d580c7082219c40d6822b070506b644581a70356104434686230cce031c38c821b01921b0a0d5c1a70ce2199c0c193a701b2188c31080d1023e069ca1e80c91782050a0d3c7dd01b3188431181a701b21b449d3812f03a22b6c09781d1033f10ac06f40d98c42188c06c84d101a203aa06cc6b70da2163497886b70e320ddc32086d10356188c06c96af0c420d8c2d088232cc60924208858d0d9a068c9d381ad05ce22440d7832f033d06be5298b8b28d6128c81f41ad817a0f3c3cc93270a7506ae9d3895e8353188431181a789a2039a0d1c1a31756069621580a4834729649d3812f014a2abc0d186210c461d3c268858d0822019c49341a38d6e59b45ca414f8526053a0cdc01719d506660e783b6832b005c3264191802e24aa0c7c017097904d600b8134831b01942c14189802e31220c3c0171995))) (q (ReplayFast.packedGroup 6 0x260a18faf0a0e001c04784bb0a66326a003c92907fa100c3ce4001a74e02f40038037274e04bc00482d107760fc40004009800e00dc0bf93a7025e000c219800100163eba003c00704561f9496d803b0566008a003c22b274e000c00388d302b634841188039046600b441b88252c9e53dc41d86552bdd001e38e8511039203249d38d2100060024229932f28b61b0c003400987a6050a001c003007e04fc38e8065099a047c11580230566343c94793a50d1a168402b40038e3a019426680090a22047c2ba966d0242055403086bd00aa000c9d285e10dcd00fe38e8065001214440e4811f007e007c02682d7031a108201fc065099a00240b693a7009602f40118235043e293c5e24009801205ba003c41f00750016314969f24a100061188037000208643bc4001800a00dc05980430c2e01040338001077605a432a85e90c8a482a000c005006e010c059861700ce00041f48006800300140218659006e02cc30b80670776195c9098041007e0db40a987d5020a0424083876d248200043cb860f045643ec6a8893a80cf019c32b8659032e1da48fd406780ce19541fd91f280cf065c3b491ee808700dc3bc40078cae196466e8367246204a4927400580f6001c02180050ed1010e03d8007006e08c405983fb2111001603d8037000a001c043844d070202cca1a91870d5a50d403d8007025e06842048f708083030c0da80990cae412a01bc23300d601b403383bf045620ec1de8c0729ee20947d78143096a00dc32a88370016189c0378041006a0f6c1ef84f71dea00e46718425027617a40218123205501be03383bf045620ec1de8c0729ee103408d8043053a02543b692871d3e15348e9404387fa0fec16188031f4500de1df8067104a08ac41d8569077a301ca7b8037148a4eec08d8043053901b603584b500b21334031406b80ce0efc5e280092c9d019e04583bd01b60434015404b823e08c411380231a1e01940c387f2805b002c36693a707a6004e05e8fae80171b44366801f09ea4e9c41a800b061e4fb4a2e83e12626004c93c804a801703140054003800600b2031c00300d50186001816680b7000c5d5405580060562029c0031611013e0018ada8093000c0874041800604ca01ec00306a100ee001888a806f000c0894035800634ea018c003021500ae00180ea804b000c4174023800602a200ec0031569006e001804e8033000c52e401780062eca007c003177d00360018bb88017000c36686d109ea20d41178509161210ac03b40098b1e04d2002c467000d000e1498475004a00140b88349000a11d400c8131079605c4b6380bd0e4e144c0e283c900120334012809f0006002c18e8cf300a600ec23a8053002e0a3400185091f120fa47c0812903361dfc006823d1dea235a005c7270302001428981c508ea00640b8813107960024012809f002e0a3400185e50d56053413d8d0306363bd409e84e924aa19a455982290dde002c0a8807304d2008a005c1d1036a194c19a40058016019c0058019019a09fc002809d07890016019800b08ea00140338008800b000c2f280050a8e00d4122801b000a11d400c807b001e0f140058025002e0a347b68fa3003a1aac1f48f9c803b005c7d180030bca3d44456876f24fa145403e84908037000c002854708ea01ec007800b002e0a342f280f108062bb48ba801b0d56221ca6e8dfd00e21dbc17688848037005c1f59204800b11d400c807b001e0f140058017051a006c00284032155001600b828d08ea0064005807b001e0f1400d80f10062000c2f29537000a2aca00dc003002e179444e8f231e6a3ca41b994850ace018430a881f1e024a1c67d839f1e5611dc3558f1f03ee17dc9918f2d0bfa07b4790400f801609fc066809c801700ac00d800b003a003a015c01b001600ac23a8233001208a400180170bca033c17d82bb16fe008e87584031e75006e005802b08ea08cc00482290032009417d826b0576006c00180170bca033c0e88b7f004618a48764023a0be224c37580228057006425a809f08ea009439381810ba20c8417d88fb07560aa408c81eb063646fc3a94023a0be438c45d83b921c1007600c84af05f60b2c15d8475004a39fc1a48233001208a400180170bca1c9c48381eb030218a4350934f0ba62acc0cc925516fe00ac265824521e9003e17d82bb08fa015423a8233001208a4172849f004a027c0968017051a000c2f288a5143e07340e381d3001e0c841a494d706c208dc3d7878d003618a40ae8ab30e4e4ecc9ea80ef01e22dfc0c0934f09764d9c7a38b4d0081006e0b18348801f015423a8233001208a41728025013e005c14680030bca0c6c1548361019e1ecc5bf87f521aa43ac82f8035294a100c3b6876f07ae1e5493e88df108e521455b847b1609002e25a80188013006401280091b1a002a004c0250016009400c80090e4e060402d8017051a241caf281eb001e01f4257801b1a060a5c2658cd88037127c03e80130036008c9cc84e70642007414b828302d604dc034847d0b8e2984ab58cd8803b132c00e400b91f60d2400540098032005c1e583c5032603b4004401d803a0fa477340258bca017c073809f025a0a3401e93a700920c0401b818503124ecc01281c7114900de38d80a1274e0c04abd812f025a0fbc3a784f507b601b403180370019) (q (ReplayFast.packedGroup 5 0x1400c801100160004007801d0666004c3db8763016a02ac02d40138002003c008938500390046018802b1b1a11f43e6835d000a0122003c12f000d002e00d800588560294002800101450016002847d012e163c25a8d8d0122037c097802b0b561f3482684a301250016215800b0126000405180590b56001405286512d3e1284ad340058002028c2d58651093e029404884eb2d3e001403a850500524f5408b400b885600ac3e6809680131fc44028020800f013c07a800e8007000402c82f900064b6c00486670c7a4bb4978934f029e12d424a82a70196023c0034009a5da0be400192db096a12540f88729054e00040ca800906ee19dc2ae8e870422255c10a8289044e038401e8011002a0ed40a58faf015a062a004c00105f21ca400186ff005e19da001d2db12d60be414480010012000c03e88d30dbe0e2c17a82f080130be428c92f0800725ac96d82f925da0a9c000800300160094004400b81922ba42b7946f1bba1c2410d400985f24bb497880cb000201644b58651001203fc7cc8fa31e6a35d47e5400992d6000c06481110e520be411592ed25e2032c246800100b24b6c0a782a70ca213dc22186750cce1b0c7d74003800201642a582f925da4bc4065896b05120a9c11a8ca3004a000c1fe829d0089000e7d18f791e6a39d40b08f1880031c749d3800300124b6c0bf8513025e071c0098001003e4fb4a2f855b0c26002c31580c1020618143778081004610ac02740238aa60972000c02d00460024009871d0a26071c9d3812f02fe1f9496d8001000600cc3818c59006a1264031849d016234f40978d8f010a029c07880de806b04a401a86ef299a4d5c223403588fa129c00cc01908560242019c00900261c7428981c902fe00cc094841f005500ce0118009274e04bc96d8033255a293c17d849c8067008c69e800900261c7428981c9274e000c097802b083e05f40538033009d008e004805100464e9c05e8009025e1f9400080030e3a2dbc1c284f3045200cc02781b5014e114466e8cdb1d1616447884033825e00cc21580df014d00ce0978451033e16a2011c009274e1c743f285130392004c028812f017a0e1402d93270002000c11480350856011c20f80df1d263f8482b8feb106a07cc3bf4013a74e000c0008009002602f409780330796008a019c8370f06140c232846908063c2a004c00100064e9c00493270066059401b812f24aa1094215804701be3a4c818883920ad00de097804f00a607cc104802a80134e9c097802d0006004c22980bd001212bc0184013a74e000c01b800b002500de9d38003017a050a016c1a500b5008e02d842b00b9) (ReplayFast.packedGroup 1 0x5806900060004002800f00b65a7c97684dd25b6127c23e87290056017c3e68017000e18dc9ea800d0d0610c401386a900120fec3f684728017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36432 : (runProg 6 (evenMask 217) (s36432,get4 s36432 0) p36432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,Z7109,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4863 u36 36),Z7772,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5735 u106 106),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u113 Z2943 113),(R Z6590 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z4022 u106 106),Z7232,(R (R Z164 u20 20) u36 36)⟩,⟨Z1167,(R (R Z5019 u36 36) u76 76),Z1167,Z1167⟩,⟨Z2214,Z5962,Z2214,Z2214⟩,⟨Z3124,Z6736,Z3124,Z3124⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4402 u26 26) u90 90),Z7423,(R u88 Z396 88)⟩,⟨Z1464,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6130,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z6884,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,Z4676,Z7666,Z693⟩,⟨Z1712,(R (R Z5531 u26 26) u90 90),Z1712,Z1712⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6338 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3517,Z6984,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3794,Z7129,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),Z4901,Z7808,(R u84 Z951 84)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5773 u36 36) u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2992,Z6654,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),(R Z4116 u76 76),Z7253,(R u65 Z225 65)⟩,⟨Z1254,(R (R Z5078 u36 36) u86 86),Z1254,Z1254⟩,⟨Z2245,Z6011,Z2245,Z2245⟩,⟨Z3188,Z6762,Z3188,Z3188⟩⟩,⟨⟨Z459,Z4464,Z7462,Z459⟩,⟨Z1500,(R (R Z5366 u86 86) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6167,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z6904,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z715,(R (R Z4741 u36 36) u76 76),Z7691,Z715⟩,⟨Z1796,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6450,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R Z7006 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,Z7159,(R u1 Z44 1)⟩,⟨Z1038,(R (R Z4944 u76 76) u86 86),(R Z7841 u116 116),Z1038⟩,⟨(R Z2130 u106 106),Z5825,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6687,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4172,Z7286,(R Z294 u86 86)⟩,⟨Z1355,(R Z5138 u36 36),Z1355,Z1355⟩,⟨Z2318,Z6043,Z2318,Z2318⟩,⟨Z3214,Z6827,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4532,Z7587,(R u79 Z550 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5406 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6219,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),(R Z4788 u86 86),(R Z7724 u116 116),(R u15 Z739 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5586 u26 26) u90 90),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6514,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3637,Z7029,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,Z7186,(R u1 Z92 1)⟩,⟨Z1094,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1094,Z1094⟩,⟨Z2148,Z5856,Z2148,Z2148⟩,⟨Z3095,Z6716,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z340 79),(R Z4302 u86 86),Z7343,(R u79 Z340 79)⟩,⟨Z1392,Z5171,Z1392,Z1392⟩,⟨Z2354,Z6086,Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z6857,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4622 u106 106),Z7642,(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5489 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2593 u116 116),Z6278,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3455,Z6960,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4821 u26 26) u90 90),Z7747,(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),Z5686,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z6554,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3696,Z7051,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3737,Z7114,(R u1 Z8 1)⟩,⟨(R Z887 u20 20),Z4877,Z7785,(R Z887 u20 20)⟩,⟨(R u38 Z1943 38),Z5750,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2953 113),Z6598,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4040,Z7236,(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5033 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z6740,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4416 u26 26) u90 90),Z7432,(R u1 Z415 1)⟩,⟨Z1479,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1479,Z1479⟩,⟨(R u112 Z2496 112),Z6138,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6890,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z697,Z4692,Z7677,Z697⟩,⟨Z1754,(R (R Z5536 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2701 49),Z6406,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3531,Z6990,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R Z7134 u116 116),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4908 u76 76),(R Z7812 u116 116),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z2040 40),(R Z5780 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6663 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4132,Z7261,(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R (R Z5103 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6018 u116 116),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3198,Z6785,Z3198,Z3198⟩⟩,⟨⟨(R Z484 u26 26),Z4484,Z7477,(R Z484 u26 26)⟩,⟨Z1508,(R Z5372 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2529 113),Z6186,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6908,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z719,(R Z4748 u76 76),Z7695,Z719⟩,⟨Z1800,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1800,Z1800⟩,⟨(R u38 Z2761 38),Z6462,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3595,Z7011,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7163,(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),(R Z4953 u76 76),(R Z7847 u116 116),(R Z1070 u86 86)⟩,⟨Z2135,Z5830,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6695,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4256 u86 86),(R Z7290 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1369,(R Z5149 u36 36),Z1369,Z1369⟩,⟨Z2328,Z6058,Z2328,Z2328⟩,⟨Z3218,Z6833,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z557 79),Z4548,Z7611,(R u79 Z557 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5420 u26 26) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z6227,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z6933,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R Z4793 u86 86),Z7728,(R u79 Z744 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5598 u36 36),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6522 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,Z7033,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,Z7193,(R u65 Z116 65)⟩,⟨(R Z1102 u24 24),(R (R Z4984 u76 76) u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2152,Z5872,Z2152,Z2152⟩,⟨Z3101,Z6722,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z346 79),Z4340,(R Z7350 u116 116),(R u79 Z346 79)⟩,⟨Z1401,Z5178,Z1401,Z1401⟩,⟨Z2358,Z6094,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6870,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4640,Z7648,(R u79 Z648 79)⟩,⟨(R u88 Z1643 88),(R (R Z5509 u26 26) u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z6971,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),Z4827,Z7757,(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z5710 u36 36) u106 106),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u40 Z2871 40),Z6562,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3704,Z7062,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,Z7118,(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4883 u106 106),(R Z7794 u116 116),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 Z1983 40),(R Z5763 u36 36),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2965,Z6611,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7240,(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5039 u76 76) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2230,Z5990,Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z6745 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4423,Z7440,(R u65 Z440 65)⟩,⟨Z1490,(R Z5341 u86 86),Z1490,Z1490⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6150,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),Z6895,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,Z4724,Z7681,Z706⟩,⟨(R Z1762 u106 106),(R (R Z5541 u26 26) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2727 113),Z6418,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,Z6995,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,Z7143,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4915 u76 76),(R Z7816 u116 116),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2084,(R Z5787 u36 36),Z2084,Z2084⟩,⟨Z3018,Z6671,Z3018,Z3018⟩⟩,⟨⟨Z247,Z4142,(R Z7269 u116 116),Z247⟩,⟨(R Z1282 u90 90),(R (R Z5109 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u112 Z2274 112),Z6026,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3202,Z6807,Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4508,Z7484,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1515,(R (R Z5377 u36 36) u86 86),Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z6198,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,Z6913,Z3322,Z3322⟩⟩,⟨⟨Z723,Z4757,Z7706,Z723⟩,⟨Z1813,(R (R Z5572 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u38 Z2773 38),(R Z6482 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3615,Z7015,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7167 u116 116),(R u65 Z69 65)⟩,⟨Z1075,(R (R (R Z4967 u26 26) u76 76) u90 90),Z7851,Z1075⟩,⟨Z2140,Z5837,Z2140,Z2140⟩,⟨Z3071,(R Z6703 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z315 15),(R Z4262 u86 86),Z7299,(R u15 Z315 15)⟩,⟨Z1377,(R Z5154 u36 36),Z1377,Z1377⟩,⟨Z2339,Z6066,Z2339,Z2339⟩,⟨Z3222,Z6837,Z3222,Z3222⟩⟩,⟨⟨Z580,(R (R Z4562 u36 36) u106 106),Z7632,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5430 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6242,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,Z6937,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),(R Z4803 u36 36),Z7732,(R u79 Z749 79)⟩,⟨(R u38 Z1874 38),(R Z5616 u36 36),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2834 127),Z6534,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3651,Z7038,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,Z7198,(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R Z5006 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2156,Z5923,Z2156,Z2156⟩,⟨Z3113,Z6727,Z3113,Z3113⟩⟩,⟨⟨(R u40 Z366 40),Z4368,Z7360,(R u40 Z366 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5313 u26 26) u86 86) u90 90),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u38 Z2368 38),Z6102,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3244 63),Z6876,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4648,Z7654,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5515 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4849 u36 36),Z7761,(R u112 (R u79 Z794 79) 112)⟩,⟨(R u38 Z1931 38),(R Z5715 u36 36),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u88 Z2889 88),Z6570,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3716,Z7071,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,Z7124,(R u65 Z23 65)⟩,⟨(R Z939 u20 20),(R Z4888 u106 106),Z7804,(R Z939 u20 20)⟩,⟨Z2022,(R (R Z5768 u36 36) u106 106),Z2022,Z2022⟩,⟨(R Z2987 u26 26),Z6622,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4090 u76 76),Z7246,(R u1 Z201 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5054 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2238 u111 111),Z5998,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3166 127),Z6753,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4444 u106 106),Z7451,(R u65 Z449 65)⟩,⟨Z1495,(R (R Z5353 u36 36) u86 86),Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z6158 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z6899,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z711,(R (R Z4735 u76 76) u86 86),(R Z7685 u116 116),Z711⟩,⟨(R Z1786 u36 36),(R (R (R Z5546 u26 26) u36 36) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6434,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z6999,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R Z7149 u116 116),(R u1 Z40 1)⟩,⟨Z1025,(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R Z7837 u116 116),Z1025⟩,⟨Z2108,(R Z5820 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6679 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z267 38),Z4158,Z7281,(R u38 Z267 38)⟩,⟨Z1287,(R (R Z5114 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨Z3210,Z6821,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z518 15),Z4522,Z7488,(R u15 Z518 15)⟩,⟨Z1529,(R (R Z5390 u86 86) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6210,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,Z6917,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),Z4762,Z7711,(R u15 Z731 15)⟩,⟨Z1846,(R (R Z5578 u26 26) u90 90),Z1846,Z1846⟩,⟨(R Z2800 u102 102),Z6495,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3619,Z7025,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7171 u116 116),Z88⟩,⟨Z1084,(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),Z1084,Z1084⟩,⟨Z2144,(R Z5842 u106 106),Z2144,Z2144⟩,⟨Z3091,Z6711,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z328 79),(R Z4271 u86 86),Z7333,(R u79 Z328 79)⟩,⟨Z1387,Z5166,Z1387,Z1387⟩,⟨(R Z2345 u111 111),Z6078,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3226,Z6846,Z3226,Z3226⟩⟩,⟨⟨Z590,(R Z4580 u36 36),Z7637,Z590⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),Z6255,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3437,(R Z6943 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4816 u26 26) u36 36) u90 90),Z7743,(R (R u79 Z757 79) u111 111)⟩,⟨Z1917,(R Z5653 u36 36),Z1917,Z1917⟩,⟨(R u127 Z2846 127),Z6546,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,Z7045,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z139,Z4002,Z7226,Z139⟩,⟨(R u88 Z1158 88),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2191,Z5955,Z2191,Z2191⟩,⟨Z3120,Z6731,Z3120,Z3120⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4384 u26 26) u36 36) u90 90),Z7394,(R u88 Z385 88)⟩,⟨(R u84 Z1438 84),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2384,Z6118,Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z6880,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,(R Z4664 u106 106),Z7662,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5522 u26 26) u36 36) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),Z6319,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4858,(R Z7766 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5727,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u49 Z2920 49),Z6582,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3725,Z7081,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,Z7110,(R u1 Z4 1)⟩,⟨Z864,(R Z4866 u36 36),(R Z7773 u116 116),Z864⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5736 u106 106),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u113 Z2946 113),(R Z6591 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4024 u106 106),Z7233,(R (R Z165 u20 20) u36 36)⟩,⟨Z1171,(R (R Z5020 u36 36) u76 76),Z1171,Z1171⟩,⟨Z2217,Z5963,Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z6737,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4404 u26 26) u90 90),Z7424,(R Z401 u104 104)⟩,⟨Z1465,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z6885,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,Z4684,Z7673,Z694⟩,⟨(R u38 Z1729 38),(R (R (R Z5532 u26 26) u36 36) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6342,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3521,Z6986,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,Z7131,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z4903,(R Z7809 u116 116),(R u84 Z952 84)⟩,⟨(R Z2029 u111 111),(R Z5774 u36 36),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3002,Z6655,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z226 65),(R Z4120 u76 76),(R Z7254 u116 116),(R u65 Z226 65)⟩,⟨(R Z1256 u26 26),(R (R Z5081 u86 86) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2246,Z6013,Z2246,Z2246⟩,⟨Z3194,Z6763,Z3194,Z3194⟩⟩,⟨⟨Z472,Z4468,Z7463,Z472⟩,⟨Z1502,(R Z5367 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z6170,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6905,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z716,(R Z4743 u76 76),Z7692,Z716⟩,⟨Z1797,(R (R Z5563 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2750,Z6454,Z2750,Z2750⟩,⟨Z3585,Z7007,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z7160 u116 116),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z4949 u76 76) u86 86),Z7842,Z1046⟩,⟨(R Z2131 u106 106),Z5826,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6690 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4180,(R Z7287 u116 116),(R Z295 u102 102)⟩,⟨Z1356,(R Z5141 u106 106),Z1356,Z1356⟩,⟨Z2319,Z6050,Z2319,Z2319⟩,⟨Z3215,Z6829,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4534,Z7596,(R u79 Z551 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5416 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),(R Z6222 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z6929 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4789 u36 36) u86 86),Z7725,(R u15 Z741 15)⟩,⟨(R Z1866 u104 104),Z5587,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6515,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3639,Z7030,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,Z7190,(R u1 Z101 1)⟩,⟨Z1095,(R Z4979 u76 76),Z1095,Z1095⟩,⟨Z2149,Z5860,Z2149,Z2149⟩,⟨Z3096,Z6719,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4314 u26 26) u90 90),Z7344,(R u79 Z341 79)⟩,⟨Z1393,(R Z5172 u106 106),Z1393,Z1393⟩,⟨Z2355,Z6087,Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R Z6860 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4624 u106 106),Z7644,(R u79 Z645 79)⟩,⟨Z1629,(R Z5491 u106 106),Z1629,Z1629⟩,⟨Z2594,(R Z6282 u116 116),Z2594,Z2594⟩,⟨Z3456,(R Z6968 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4823 u26 26) u90 90),Z7754,(R u15 Z763 15)⟩,⟨Z1923,(R Z5687 u106 106),Z1923,Z1923⟩,⟨Z2855,Z6555,Z2855,Z2855⟩,⟨Z3697,Z7052,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R Z7115 u116 116),(R u1 Z9 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4878,Z7790,(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1944 38),Z5752,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2955 113),Z6599,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4044,Z7237,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5034 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨(R u127 Z3152 127),Z6742,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4418 u26 26) u90 90),Z7434,(R u1 Z426 1)⟩,⟨Z1480,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1480,Z1480⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6139,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3264,Z6891,Z3264,Z3264⟩⟩,⟨⟨Z702,Z4700,Z7678,Z702⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5537 u26 26) u90 90),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3533,Z6991,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,Z7135,(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4910 u76 76),Z7813,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5781 u36 36),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6666,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4134 u26 26) u90 90),Z7263,(R u65 Z237 65)⟩,⟨Z1273,(R (R Z5104 u26 26) u90 90),Z1273,Z1273⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z6019 u116 116),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3199,Z6789,Z3199,Z3199⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4488 u106 106),Z7478,(R (R Z506 u76 76) u90 90)⟩,⟨Z1509,(R (R Z5374 u36 36) u86 86),Z1509,Z1509⟩,⟨(R u113 Z2530 113),Z6190,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨Z720,(R Z4749 u76 76),Z7696,Z720⟩,⟨Z1808,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1808,Z1808⟩,⟨(R u38 Z2767 38),Z6470,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3602,Z7012,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7164 u116 116),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R Z4954 u76 76),Z7848,(R Z1071 u86 86)⟩,⟨Z2137,Z5831,Z2137,Z2137⟩,⟨(R u127 Z3062 127),Z6698,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z7291 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1370,(R (R Z5150 u36 36) u106 106),Z1370,Z1370⟩,⟨Z2329,Z6059,Z2329,Z2329⟩,⟨Z3219,Z6834,Z3219,Z3219⟩⟩,⟨⟨(R Z562 u76 76),Z4550,Z7626,(R Z562 u76 76)⟩,⟨Z1553,(R (R (R Z5421 u26 26) u36 36) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z6230,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z6934,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),(R Z4794 u86 86),Z7729,(R u79 Z745 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5600,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2824 63),(R Z6523 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3645,(R Z7034 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7194,(R u65 Z117 65)⟩,⟨Z1129,(R (R Z5002 u36 36) u76 76),Z1129,Z1129⟩,⟨Z2153,Z5879,Z2153,Z2153⟩,⟨Z3107,Z6723,Z3107,Z3107⟩⟩,⟨⟨Z349,(R Z4344 u106 106),Z7351,Z349⟩,⟨Z1404,Z5180,Z1404,Z1404⟩,⟨(R u38 Z2365 38),Z6095,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3238 63),Z6872,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4642,(R Z7649 u116 116),(R u79 Z656 79)⟩,⟨(R u88 Z1646 88),(R (R Z5510 u26 26) u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2607 49),Z6298,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,Z6972,Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4836,Z7758,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5711 u36 36),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u40 Z2873 40),Z6563,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3706,Z7066,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7120,(R u65 Z20 65)⟩,⟨Z917,(R Z4884 u106 106),(R Z7795 u116 116),Z917⟩,⟨Z2015,(R Z5765 u36 36),Z2015,Z2015⟩,⟨Z2968,Z6615,Z2968,Z2968⟩⟩,⟨⟨(R Z189 u76 76),(R Z4072 u76 76),Z7243,(R Z189 u76 76)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5040 u76 76) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2235,Z5991,Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6746,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R Z7441 u116 116),(R u65 Z441 65)⟩,⟨Z1491,(R (R Z5342 u36 36) u86 86),Z1491,Z1491⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6151,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3269 63),Z6896,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z707,Z4728,(R Z7682 u116 116),Z707⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5543 u26 26) u36 36) u90 90),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z6419,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,Z6996,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7144,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4919 u76 76),Z7817,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2104,(R Z5788 u36 36),Z2104,Z2104⟩,⟨(R u63 Z3019 63),Z6674,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z261,Z4146,Z7270,Z261⟩,⟨(R Z1283 u90 90),(R (R Z5110 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2276,Z6027,Z2276,Z2276⟩,⟨Z3203,Z6817,Z3203,Z3203⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4512,Z7485,(R (R Z510 u90 90) u106 106)⟩,⟨Z1516,(R (R Z5379 u36 36) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6199,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z6914 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),(R Z4758 u36 36),Z7708,(R u15 Z726 15)⟩,⟨Z1814,(R (R Z5574 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2775,Z6486,Z2775,Z2775⟩,⟨Z3616,Z7022,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7168,(R u65 Z70 65)⟩,⟨Z1081,(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z7852 u116 116),Z1081⟩,⟨Z2141,(R Z5838 u106 106),Z2141,Z2141⟩,⟨Z3085,(R Z6706 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z317 15),(R Z4263 u86 86),Z7305,(R u15 Z317 15)⟩,⟨Z1381,(R Z5155 u36 36),Z1381,Z1381⟩,⟨(R Z2342 u111 111),Z6067,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3223,Z6838,Z3223,Z3223⟩⟩,⟨⟨Z581,(R (R Z4564 u36 36) u106 106),Z7633,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5431,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6246,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z6938,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4813 u26 26) u90 90),Z7739,(R u79 Z751 79)⟩,⟨Z1897,Z5627,Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,Z7041,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R Z7199 u116 116),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R Z5009 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2157,(R Z5943 u116 116),Z2157,Z2157⟩,⟨Z3116,(R Z6728 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4370 u26 26) u90 90),Z7361,(R Z374 u24 24)⟩,⟨(R u84 Z1425 84),(R Z5314 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2371 u48 48),Z6103,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3247 63),Z6877,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4650 u106 106),Z7655,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5519 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6311,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z6977,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4851,Z7762,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1932 38),(R Z5716 u36 36),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u88 Z2900 88),Z6571,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3718,Z7074,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7125 u116 116),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z4889,(R Z7805 u116 116),(R Z940 u20 20)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5769 u36 36) u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2989 u26 26),Z6623,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4092 u76 76),Z7247,(R u1 Z206 1)⟩,⟨Z1235,(R Z5073 u86 86),Z1235,Z1235⟩,⟨(R Z2240 u111 111),Z5999,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3175,Z6754,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),Z4448,Z7452,(R u65 Z450 65)⟩,⟨Z1496,(R Z5355 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2518 49),(R Z6159 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z6900,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z712,(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z7686 u116 116),Z712⟩,⟨(R Z1787 u36 36),(R (R (R Z5548 u26 26) u36 36) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6438 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,Z7000,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,Z7150,(R u1 Z41 1)⟩,⟨Z1026,(R (R Z4939 u76 76) u86 86),Z7838,Z1026⟩,⟨Z2109,(R Z5821 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z6682,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z268,Z4160,Z7282,Z268⟩,⟨Z1341,Z5116,Z1341,Z1341⟩,⟨Z2300,Z6035,Z2300,Z2300⟩,⟨Z3211,Z6824,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z519 15),Z4524,Z7573,(R u15 Z519 15)⟩,⟨Z1530,(R Z5396 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6211,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z6921,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z733 15),Z4766,(R Z7720 u116 116),(R u15 Z733 15)⟩,⟨Z1848,(R (R Z5579 u26 26) u90 90),Z1848,Z1848⟩,⟨(R Z2801 u86 86),Z6498,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,Z7172,(R u1 Z89 1)⟩,⟨Z1085,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1085,Z1085⟩,⟨Z2145,(R Z5851 u106 106),Z2145,Z2145⟩,⟨Z3092,Z6713,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4274 u36 36) u86 86),Z7334,(R u79 Z331 79)⟩,⟨Z1388,Z5167,Z1388,Z1388⟩,⟨(R Z2347 u111 111),Z6079,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3227,Z6847,Z3227,Z3227⟩⟩,⟨⟨Z618,(R Z4584 u36 36),Z7638,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5466 u36 36) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6258,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,Z6944,Z3451,Z3451⟩⟩,⟨⟨Z758,(R (R Z4818 u26 26) u90 90),Z7744,Z758⟩,⟨(R Z1918 u102 102),Z5655,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3691,Z7047,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4006,Z7227,Z141⟩,⟨(R u88 Z1159 88),(R (R Z5015 u36 36) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2210,Z5957,Z2210,Z2210⟩,⟨(R Z3121 u116 116),Z6732,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z390,(R (R Z4390 u26 26) u90 90),(R Z7396 u116 116),Z390⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5328 u26 26) u86 86) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2390 112),Z6122,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3252 127),(R Z6881 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R Z4668 u106 106),Z7663,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),Z6326,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3500,Z6981,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4860 u36 36),(R Z7767 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5730,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u49 Z2921 49),Z6583,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3726,Z7106,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7112,(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4867 u36 36),Z7774,(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 Z1941 38),(R Z5737 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2947 113),Z6594,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4030,Z7234,(R (R Z166 u20 20) u36 36)⟩,⟨Z1174,(R Z5030 u76 76),Z1174,Z1174⟩,⟨Z2218,Z5966,Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z6738,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R (R Z4410 u26 26) u90 90),Z7426,Z406⟩,⟨Z1471,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1471,Z1471⟩,⟨(R u112 Z2492 112),Z6134,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3259 127),Z6886,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4688,Z7674,Z695⟩,⟨(R u38 Z1730 38),(R (R Z5534 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6346,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3527,Z6987,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7132,(R u65 Z29 65)⟩,⟨Z969,(R (R Z4905 u76 76) u86 86),Z7810,Z969⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5777 u36 36),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z3012 u106 106),Z6659,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u86 86),Z7255,(R u65 Z227 65)⟩,⟨(R Z1257 u26 26),(R Z5086 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2252,Z6014,Z2252,Z2252⟩,⟨Z3195,Z6768,Z3195,Z3195⟩⟩,⟨⟨(R Z480 u26 26),Z4470,(R Z7465 u116 116),(R Z480 u26 26)⟩,⟨Z1503,(R Z5370 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z6174,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z6906,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z717,(R (R Z4744 u76 76) u106 106),Z7693,Z717⟩,⟨Z1798,(R (R Z5564 u26 26) u90 90),Z1798,Z1798⟩,⟨Z2753,Z6455,Z2753,Z2753⟩,⟨Z3591,Z7008,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7161,(R u65 Z62 65)⟩,⟨Z1048,(R (R Z4950 u76 76) u86 86),Z7844,Z1048⟩,⟨(R Z2133 u106 106),Z5827,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6691 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4184,Z7288,(R (R Z296 u86 86) u102 102)⟩,⟨Z1364,Z5142,Z1364,Z1364⟩,⟨Z2326,Z6051,Z2326,Z2326⟩,⟨Z3216,Z6830,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),Z4536,Z7604,(R u79 Z555 79)⟩,⟨(R Z1550 u86 86),(R Z5417 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),(R Z6223 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,Z6930,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4791 u86 86),Z7726,(R u79 Z742 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5596,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2806,Z6518,Z2806,Z2806⟩,⟨Z3641,(R Z7031 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7191,(R u1 Z104 1)⟩,⟨Z1096,(R (R Z4981 u36 36) u76 76),Z1096,Z1096⟩,⟨Z2150,Z5861,Z2150,Z2150⟩,⟨Z3097,Z6720,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4315 u26 26) u90 90),Z7345,(R u79 Z343 79)⟩,⟨Z1394,(R Z5175 u106 106),Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R Z6090 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3234 63),Z6861,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4628,Z7646,(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5492 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),Z6286,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,Z6969,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4824 u26 26) u90 90),Z7755,(R u15 Z764 15)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5688 u106 106),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2859,(R Z6558 u116 116),Z2859,Z2859⟩,⟨Z3699,Z7057,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7116,(R u1 Z12 1)⟩,⟨(R Z889 u26 26),Z4881,Z7792,(R Z889 u26 26)⟩,⟨Z1977,(R (R Z5761 u36 36) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6607,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4046,Z7238,(R u84 Z179 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5035 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2225,Z5986,Z2225,Z2225⟩,⟨(R u127 Z3153 127),Z6743,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4419 u26 26) u90 90),Z7436,(R u65 Z434 65)⟩,⟨Z1481,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1481,Z1481⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6146,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3265 63),Z6892,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,Z4704,(R Z7679 u116 116),Z704⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5539 u26 26) u90 90),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),Z6411,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z6992,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,Z7136,(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R (R Z4911 u36 36) u76 76),Z7814,(R u84 Z1004 84)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R Z5782 u36 36),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6667,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4138,Z7266,(R u65 Z238 65)⟩,⟨Z1274,(R (R (R Z5105 u26 26) u36 36) u90 90),Z1274,Z1274⟩,⟨(R (R Z2267 u36 36) u48 48),Z6022,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3200,Z6791,Z3200,Z3200⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4496,Z7481,(R (R Z507 u76 76) u106 106)⟩,⟨Z1510,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6194,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z6911,Z3318,Z3318⟩⟩,⟨⟨Z721,(R Z4752 u86 86),Z7701,Z721⟩,⟨Z1809,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1809,Z1809⟩,⟨Z2768,Z6474,Z2768,Z2768⟩,⟨Z3613,(R Z7013 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,Z7165,(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R (R Z4959 u76 76) u106 106),(R Z7849 u116 116),(R Z1072 u86 86)⟩,⟨Z2138,Z5835,Z2138,Z2138⟩,⟨(R u127 Z3063 127),Z6699,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,(R (R (R Z4259 u26 26) u86 86) u90 90),Z7292,Z300⟩,⟨Z1371,(R Z5151 u36 36),Z1371,Z1371⟩,⟨Z2330,Z6062,Z2330,Z2330⟩,⟨Z3220,Z6835,Z3220,Z3220⟩⟩,⟨⟨Z568,Z4552,Z7629,Z568⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6231,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,Z6935,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),(R Z4797 u86 86),(R Z7730 u116 116),(R u79 Z747 79)⟩,⟨Z1871,(R Z5601 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6526,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,(R Z7035 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7196,(R u65 Z118 65)⟩,⟨Z1148,(R Z5004 u76 76),Z1148,Z1148⟩,⟨Z2154,Z5887,Z2154,Z2154⟩,⟨Z3109,Z6725,Z3109,Z3109⟩⟩,⟨⟨Z353,Z4360,Z7352,Z353⟩,⟨Z1413,Z5181,Z1413,Z1413⟩,⟨(R u38 Z2366 38),Z6098,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3239 63),Z6873,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4644,Z7650,(R u79 Z657 79)⟩,⟨Z1655,(R (R (R Z5511 u26 26) u36 36) u90 90),Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z6302,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z6973,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z792 79),Z4838,Z7759,(R u79 Z792 79)⟩,⟨(R u38 Z1929 38),(R Z5712 u36 36),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u40 Z2876 40),Z6566,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3707,Z7067,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7122,(R u65 Z21 65)⟩,⟨Z934,(R Z4886 u106 106),Z7796,Z934⟩,⟨Z2016,(R Z5766 u36 36),Z2016,Z2016⟩,⟨Z2971,(R Z6618 u116 116),Z2971,Z2971⟩⟩,⟨⟨Z194,(R Z4080 u76 76),Z7244,Z194⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5042 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2236 u111 111),Z5994,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3164 127),Z6747,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4428,Z7442,(R u65 Z446 65)⟩,⟨Z1492,(R Z5349 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2509 49),Z6154,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z6897,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,Z4732,Z7683,Z708⟩,⟨Z1765,(R (R (R (R Z5544 u26 26) u36 36) u90 90) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6426,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,Z6997,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7146,(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4920 u76 76),Z7835,(R (R u84 Z1020 84) u116 116)⟩,⟨Z2105,(R Z5817 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3023 63),Z6675,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4148,Z7271,(R u38 Z262 38)⟩,⟨(R Z1285 u90 90),(R (R Z5112 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u112 Z2285 112),Z6030,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,Z6818,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4514 u36 36),(R Z7486 u116 116),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1520,(R (R Z5380 u36 36) u86 86),Z1520,Z1520⟩,⟨(R u113 Z2535 113),Z6202,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z6915,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),Z4760,(R Z7709 u116 116),(R u15 Z728 15)⟩,⟨Z1815,(R (R Z5575 u26 26) u90 90),Z1815,Z1815⟩,⟨Z2781,Z6490,Z2781,Z2781⟩,⟨Z3617,Z7023,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,Z7169,(R u65 Z71 65)⟩,⟨Z1082,(R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90),Z1082,Z1082⟩,⟨Z2142,(R Z5840 u106 106),Z2142,Z2142⟩,⟨Z3086,(R Z6707 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z318 15),(R Z4266 u86 86),Z7321,(R u15 Z318 15)⟩,⟨Z1382,(R Z5156 u36 36),Z1382,Z1382⟩,⟨(R Z2343 u111 111),Z6070,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3224,Z6842,Z3224,Z3224⟩⟩,⟨⟨Z585,(R Z4568 u36 36),Z7634,Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5432,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6250,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,Z6940,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4814 u26 26) u90 90),Z7740,(R u79 Z752 79)⟩,⟨Z1911,Z5630,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6538,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3663,Z7042,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3986 u86 86),Z7200,(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z5011 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2158,Z5947,Z2158,Z2158⟩,⟨(R Z3118 u116 116),Z6729,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z380,(R (R Z4374 u26 26) u90 90),Z7369,Z380⟩,⟨Z1427,(R Z5316 u86 86),Z1427,Z1427⟩,⟨(R u112 Z2377 112),Z6106,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3248 127),(R Z6878 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z4652 u106 106),Z7658,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5520 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6314,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z6978,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4853,Z7764,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1933 38),(R Z5725 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6578,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3719,Z7078,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7126,(R u65 Z25 65)⟩,⟨(R Z941 u20 20),Z4892,Z7806,(R Z941 u20 20)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5771 u36 36) u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2990 u26 26),Z6626,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4098 u76 76),Z7249,(R u1 Z213 1)⟩,⟨Z1247,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1247,Z1247⟩,⟨(R Z2241 u111 111),Z6006,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3177,Z6756,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),Z4452,Z7453,(R u65 Z452 65)⟩,⟨Z1497,(R (R Z5363 u36 36) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2522 49),Z6163,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6901,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z713,(R Z4738 u76 76),Z7687,Z713⟩,⟨(R Z1788 u36 36),(R (R (R Z5549 u26 26) u36 36) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6442,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7001,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z7151,(R u1 Z42 1)⟩,⟨Z1027,(R (R Z4941 u76 76) u86 86),Z7839,Z1027⟩,⟨Z2121,(R Z5822 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6683,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z275,(R Z4164 u106 106),(R Z7284 u116 116),Z275⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨Z2312,Z6038,Z2312,Z2312⟩,⟨Z3212,Z6825,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z530 15),(R Z4528 u106 106),(R Z7575 u116 116),(R u15 Z530 15)⟩,⟨Z1536,(R (R Z5398 u86 86) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z6214,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z6922,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4785 u26 26) u86 86) u90 90),Z7721,(R u15 Z734 15)⟩,⟨Z1853,(R (R Z5584 u26 26) u90 90),Z1853,Z1853⟩,⟨(R (R Z2802 u86 86) u102 102),Z6503,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3632,Z7027,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,Z7173,(R u1 Z90 1)⟩,⟨Z1086,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1086,Z1086⟩,⟨Z2146,Z5854,Z2146,Z2146⟩,⟨Z3093,Z6714,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4288 u86 86) u106 106),Z7338,(R u79 Z334 79)⟩,⟨Z1389,Z5169,Z1389,Z1389⟩,⟨Z2348,Z6082,Z2348,Z2348⟩,⟨Z3228,Z6852,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),(R Z4586 u36 36),(R Z7640 u116 116),(R u15 Z621 15)⟩,⟨Z1606,(R Z5481 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2576 113),Z6270,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3452,Z6945,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4819 u26 26) u90 90) u106 106),(R Z7745 u116 116),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),Z5662,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),Z6550,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3692,Z7048,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z146,Z4008,Z7228,Z146⟩,⟨(R u88 Z1161 88),(R (R Z5016 u36 36) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2211,Z5958,Z2211,Z2211⟩,⟨(R Z3122 u116 116),Z6733,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7397,(R u88 Z391 88)⟩,⟨Z1447,(R (R (R Z5329 u26 26) u86 86) u90 90),Z1447,Z1447⟩,⟨(R (R Z2399 u102 102) u106 106),Z6126,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z6882 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4672 u106 106),(R Z7664 u116 116),Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5529 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),Z6330,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3503,Z6982,Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4861 u36 36) u106 106),Z7768,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5731,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2932 49),Z6586,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3727,Z7107,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7113,(R u1 Z6 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4876 u106 106),Z7775,(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z1942 38),Z5738,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2952 113),Z6595,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4038,(R Z7235 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨Z1181,(R Z5031 u76 76),Z1181,Z1181⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨(R u63 Z3140 63),Z6739,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4414 u26 26) u90 90),Z7429,(R u1 Z414 1)⟩,⟨Z1478,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1478,Z1478⟩,⟨(R u112 Z2493 112),Z6135,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3261 127),Z6889,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,Z4690,Z7676,Z696⟩,⟨(R Z1736 u36 36),(R (R (R Z5535 u26 26) u90 90) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6402,Z2700,Z2700⟩,⟨Z3528,(R Z6989 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,Z7133,(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z4907 u26 26) u76 76) u90 90),Z7811,(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5778 u36 36),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z3013 u90 90),(R Z6662 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4127 u86 86),Z7256,(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R (R Z5102 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2258,Z6015,Z2258,Z2258⟩,⟨Z3196,Z6782,Z3196,Z3196⟩⟩,⟨⟨(R Z483 u26 26),Z4472,Z7467,(R Z483 u26 26)⟩,⟨Z1504,(R Z5371 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6182,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6907,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z718,(R Z4745 u76 76),(R Z7694 u116 116),Z718⟩,⟨Z1799,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1799,Z1799⟩,⟨(R u38 Z2756 38),Z6458,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3593,Z7010,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,Z7162,(R u65 Z63 65)⟩,⟨Z1065,(R (R Z4951 u76 76) u86 86),(R Z7846 u116 116),Z1065⟩,⟨(R Z2134 u106 106),Z5829,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6694,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4188,Z7289,(R (R Z297 u86 86) u102 102)⟩,⟨Z1366,Z5146,Z1366,Z1366⟩,⟨Z2327,Z6054,Z2327,Z2327⟩,⟨Z3217,Z6831,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),Z4544,(R Z7609 u116 116),(R u79 Z556 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5419 u26 26) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),Z6226,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,Z6931,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4792 u86 86) u106 106),(R Z7727 u116 116),(R u79 Z743 79)⟩,⟨(R Z1868 u116 116),Z5597,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z2814 63),Z6519,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7032,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,Z7192,(R u65 Z115 65)⟩,⟨(R Z1100 u24 24),(R Z4983 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2151,Z5862,Z2151,Z2151⟩,⟨Z3100,Z6721,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z344 79),Z4328,Z7348,(R u79 Z344 79)⟩,⟨Z1400,(R Z5177 u106 106),Z1400,Z1400⟩,⟨(R u38 Z2357 38),(R Z6091 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3235 63),Z6862,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4630,Z7647,(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5506,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6287,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z6970,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4825 u26 26) u90 90),(R Z7756 u116 116),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5709 u36 36),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2860,(R Z6559 u116 116),Z2860,Z2860⟩,⟨Z3703,Z7058,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,Z7117,(R u1 Z18 1)⟩,⟨(R u84 Z906 84),Z4882,Z7793,(R u84 Z906 84)⟩,⟨(R u40 Z1978 40),(R Z5762 u36 36),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2958 113),Z6610,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4052 u76 76),Z7239,(R u84 Z183 84)⟩,⟨(R u88 Z1218 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2229,Z5987,Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z6744,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4422,Z7439,(R u65 Z437 65)⟩,⟨Z1482,(R Z5340 u86 86),Z1482,Z1482⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6147,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3266 63),Z6893,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,Z4708,Z7680,Z705⟩,⟨(R Z1761 u102 102),(R (R Z5540 u26 26) u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2719 49),Z6414,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,Z6993,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3814,Z7137,Z35⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4913 u76 76),(R Z7815 u116 116),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2083,(R Z5786 u36 36),Z2083,Z2083⟩,⟨(R (R Z3017 u90 90) u106 106),Z6670,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4140,Z7268,(R u65 Z239 65)⟩,⟨Z1280,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1280,Z1280⟩,⟨(R u112 Z2273 112),Z6023,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3201,Z6792,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4504,(R Z7483 u116 116),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1514,(R (R Z5376 u36 36) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2532 113),Z6195,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨Z722,(R (R Z4754 u26 26) u90 90),Z7703,Z722⟩,⟨Z1812,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1812,Z1812⟩,⟨(R u38 Z2769 38),Z6478,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3614,Z7014,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7166,(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z7850 u116 116),(R Z1074 u86 86)⟩,⟨Z2139,Z5836,Z2139,Z2139⟩,⟨Z3068,(R Z6702 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4260 u26 26) u86 86) u90 90),Z7296,(R u15 Z308 15)⟩,⟨Z1375,(R Z5152 u36 36),Z1375,Z1375⟩,⟨Z2338,Z6063,Z2338,Z2338⟩,⟨Z3221,(R Z6836 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z579,(R Z4558 u36 36),(R Z7631 u116 116),Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5428 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6234,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,Z6936,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R Z4798 u86 86),(R Z7731 u116 116),(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),(R Z5615 u36 36),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2829,Z6530,Z2829,Z2829⟩,⟨Z3649,Z7036,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3974 u76 76),Z7197,(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R (R Z5005 u76 76) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2155,Z5915,Z2155,Z2155⟩,⟨Z3110,Z6726,Z3110,Z3110⟩⟩,⟨⟨(R u40 Z360 40),Z4364,Z7356,(R u40 Z360 40)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5192,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2367,Z6099,Z2367,Z2367⟩,⟨(R u63 Z3242 63),Z6874,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4646,Z7651,(R u79 Z658 79)⟩,⟨Z1659,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6306,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4848,(R Z7760 u116 116),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u38 Z1930 38),(R Z5714 u36 36),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2881 u24 24),Z6567,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3710,Z7070,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7123,(R u65 Z22 65)⟩,⟨Z935,(R Z4887 u106 106),Z7803,Z935⟩,⟨Z2019,(R Z5767 u36 36),Z2019,Z2019⟩,⟨Z2977,(R Z6619 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4084 u36 36) u76 76),(R Z7245 u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),(R Z5045 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2237 u111 111),Z5995,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3165 127),Z6749,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4440,Z7445,(R u65 Z447 65)⟩,⟨Z1494,(R Z5350 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z6898 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R Z4733 u76 76),Z7684,Z710⟩,⟨Z1782,(R (R (R Z5545 u26 26) u36 36) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2733 113),Z6430,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z6998 u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z7148,(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4937 u76 76) u86 86),Z7836,Z1023⟩,⟨Z2107,(R Z5818 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6678 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4152 u36 36),Z7279,(R u38 Z263 38)⟩,⟨(R Z1286 u90 90),(R (R Z5113 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6031,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3209,Z6819,Z3209,Z3209⟩⟩,⟨⟨Z512,(R Z4516 u36 36),(R Z7487 u116 116),Z512⟩,⟨(R Z1525 u26 26),(R (R Z5381 u36 36) u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2536 113),Z6203,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z6916,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),(R Z4761 u106 106),Z7710,(R u15 Z730 15)⟩,⟨Z1817,(R (R Z5576 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2790,Z6494,Z2790,Z2790⟩,⟨Z3618,(R Z7024 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3874,(R Z7170 u116 116),Z87⟩,⟨Z1083,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1083,Z1083⟩,⟨Z2143,(R Z5841 u106 106),Z2143,Z2143⟩,⟨Z3087,Z6710,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),(R Z4270 u86 86),Z7331,(R u15 Z320 15)⟩,⟨Z1383,(R Z5165 u106 106),Z1383,Z1383⟩,⟨(R Z2344 u111 111),Z6071,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3225,Z6844,Z3225,Z3225⟩⟩,⟨⟨Z588,(R Z4570 u36 36),Z7635,Z588⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5443,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6254,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,Z6941,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4815 u26 26) u90 90),Z7742,(R u79 Z754 79)⟩,⟨Z1912,(R Z5636 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z6539,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3689,Z7043,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3994 u26 26) u90 90),Z7201,(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R (R Z5013 u36 36) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R Z3119 u116 116),Z6730,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4378 u26 26) u90 90),Z7387,(R u88 Z382 88)⟩,⟨(R u84 Z1429 84),(R (R Z5317 u36 36) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2378 112),Z6110,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3249 127),Z6879,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4656 u106 106),Z7659,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5521 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6318,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z6979 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4857,Z7765,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1934 38),Z5726,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2912,Z6579,Z2912,Z2912⟩,⟨Z3722,Z7080,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,Z7127,(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z4893,Z7807,(R u84 Z948 84)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5772 u36 36) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2991 u26 26),Z6627,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4100 u76 76),Z7251,(R u65 Z221 65)⟩,⟨Z1248,(R Z5077 u86 86),Z1248,Z1248⟩,⟨Z2242,Z6007,Z2242,Z2242⟩,⟨Z3182,Z6760,Z3182,Z3182⟩⟩,⟨⟨Z455,Z4458,Z7459,Z455⟩,⟨Z1499,(R Z5365 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6166,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z6902,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z714,(R Z4740 u76 76),Z7689,Z714⟩,⟨(R Z1789 u36 36),(R (R (R Z5550 u26 26) u36 36) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6446,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7005,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,Z7158,(R u1 Z43 1)⟩,⟨Z1037,(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z7840 u116 116),Z1037⟩,⟨Z2122,Z5823,Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6686,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z284,Z4168,Z7285,Z284⟩,⟨Z1344,(R Z5128 u36 36),Z1344,Z1344⟩,⟨Z2316,Z6042,Z2316,Z2316⟩,⟨Z3213,(R Z6826 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z531 15),Z4530,Z7577,(R u15 Z531 15)⟩,⟨Z1542,(R (R Z5402 u86 86) u106 106),Z1542,Z1542⟩,⟨Z2541,Z6218,Z2541,Z2541⟩,⟨Z3357,Z6924,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),(R Z4786 u86 86),Z7722,(R u15 Z737 15)⟩,⟨Z1859,(R (R Z5585 u26 26) u90 90),Z1859,Z1859⟩,⟨(R (R Z2803 u86 86) u102 102),Z6510,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3633,(R Z7028 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,Z7177,(R u1 Z91 1)⟩,⟨Z1093,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1093,Z1093⟩,⟨Z2147,Z5855,Z2147,Z2147⟩,⟨Z3094,Z6715,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z335 79),(R Z4294 u86 86),Z7341,(R u79 Z335 79)⟩,⟨Z1390,Z5170,Z1390,Z1390⟩,⟨(R u38 Z2353 38),Z6083,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3229,Z6855,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),(R Z4588 u36 36),Z7641,(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R Z5488 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2577 113),Z6274,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3454,Z6959,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4820 u26 26) u90 90),Z7746,(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),(R (R Z5665 u36 36) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z6551,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3694,Z7049,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4018,Z7230,(R Z163 u36 36)⟩,⟨(R u88 Z1162 88),(R (R Z5018 u36 36) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2212,Z5959,Z2212,Z2212⟩,⟨(R Z3123 u116 116),Z6735,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4400 u26 26) u90 90),Z7422,(R u88 Z393 88)⟩,⟨Z1452,(R (R (R (R Z5330 u26 26) u36 36) u86 86) u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6127,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z6883,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4674,Z7665,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5530 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6334,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3505,Z6983,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4862 u36 36),Z7770,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5732 u106 106),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2940 113),Z6587,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3729,Z7108,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36432 ok36432)
