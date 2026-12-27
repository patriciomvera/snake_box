import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s34953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 936839987327270950) (lf 57349)) (node (lf 1269911) (lf 1135012667535654936) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 136351656640566) (lf 13893165191) (lf 13893165191)) (node (lf 16175194319) (lf 1004423674591936554) (lf 16175194319) (lf 16175194319))) (node (node (lf 9740061028098951421956) (lf 548888) (lf 945864778902454320) (lf 9740061028098951421956)) (node (lf 12416524425) (lf 7084387479601361141788) (lf 12416524425) (lf 12416524425)) (node (lf 50033618231379) (lf 117661971955796) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147497) (lf 122609103093820) (lf 8121147497) (lf 8121147497))) (node (node (lf 44531361898505) (lf 7084333429808762830864) (lf 990899677141106756) (lf 44531361898505)) (node (lf 11363464596172608782356) (lf 113260972589096) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510256153) (lf 74773166424072) (lf 6510256153) (lf 6510256153)) (node (lf 2105473) (lf 630578717843881992) (lf 2105473) (lf 2105473))) (node (node (lf 12282159239) (lf 927827290380009496) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 9298140893534214635566) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 122605479002132) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 76969840869388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3514795) (lf 990883184466690086) (lf 1597575)) (node (lf 4362346521) (lf 1135023662652096536) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 12483035194) (lf 50033081278475) (lf 50033081278475)) (node (lf 111225898279995991999184944) (lf 114355585286192) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10403029131) (lf 14362001443) (lf 1062970465587003440) (lf 10403029131)) (node (lf 1400973) (lf 116558702215196) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 16643981408) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 945863680263340100) (lf 16980599003) (lf 16980599003))) (node (node (lf 114909770817673) (lf 1134986279256490000) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669491) (lf 1134999473396383784) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 945830694914506760) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952513) (lf 7231871349203642138632) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959644179) (lf 92365419511832) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810909) (lf 1135007169977434164) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 936830092729516052) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 8707809035685718540300) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 8707854088174666743850) (lf 10000375941)) (node (lf 30239724199943) (lf 6715371533333206204444) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 117660629778496) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056435) (lf 1004410480989077554) (lf 2056435) (lf 2056435))) (node (node (lf 1206980094170578948) (lf 9663873040) (lf 936849882932019256) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 9298122869240100470812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 981901273442500692) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599021) (lf 1004423676470984774) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161191059) (lf 9150449830861283524624) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 102266258800686) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 122604942131212) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 990866690986606600) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 102258474123288) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 786484) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181262891) (lf 860285396503117862) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 936830091722620948) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 108856349261872) (lf 11208351879)) (node (lf 1035927981128999046) (lf 8855220867485170778140) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532684431) (lf 9298122889031309770816) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 891817741928415288) (lf 2023543) (lf 2023543))) (node (node (lf 5301723143) (lf 8043483056850111528976) (lf 945870276460675132) (lf 5301723143)) (node (lf 32439150206995) (lf 11274715176) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426781003847) (lf 122604942254092) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138689183988937637950) (lf 114356189388880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 117108525670547) (lf 8855401004873196158992) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 119858445107246) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 8707773004689676255240) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084564) (lf 864793387331960856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459221260487139394) (lf 1135024762163740724) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639371844329750628) (lf 91266445205542) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211591) (lf 81370840268820) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3342681) (lf 6789203551122010554406) (lf 548869)) (node (lf 1237135) (lf 14630469656) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1116992771199860790) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 1062972119015325738) (lf 16040911055) (lf 16040911055))) (node (node (lf 92918464454789) (lf 756690501989851164) (lf 936859778536783920) (lf 92918464454789)) (node (lf 10994736881380318601250) (lf 837755299040804892) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020456222141603906) (lf 136353669906516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259417144) (lf 12818645052) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 44533509398541) (lf 783705506442493968) (lf 8707854109065387671632) (lf 44533509398541)) (node (lf 1387141674337476628) (lf 11275075624) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1549291054145634328) (lf 860288693024784392) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658067521) (lf 630578721601978376) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301641) (lf 85768349646872) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372998078618) (lf 9150666020136072118318) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 860288693830090772) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 1062926485121531916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873778601320824964) (lf 3228003) (lf 93462515286058) (lf 873778601320824964)) (node (lf 6510092321) (lf 1117010363385823256) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 7896161328929044070458) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 141303419347153) (lf 122610311200816) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624270987) (lf 16643981347) (lf 8707691962986127622194) (lf 13624270987)) (node (lf 15839084684) (lf 131951865233436) (lf 15839084684) (lf 15839084684)) (node (lf 8929206032956583854226) (lf 138555109113976) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846250203) (lf 107764958167108) (lf 16846250203) (lf 16846250203))) (node (node (lf 936836693155233932) (lf 8855256889685120040976) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 11677368366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 105012488110088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 747672311913824264) (lf 3195139) (lf 3195139))) (node (node (lf 10537361547) (lf 95661001654296) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 1080966172666970164) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1004418175557320724) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 747678906030800916) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 97863514603568) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7822176177757792567324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100948774286038799349235726) (lf 136352327729216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 1004418177570586674) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 1080943082922508304) (lf 1062950674377441336) (lf 10537246859)) (node (lf 35737416622097) (lf 1134992876326617116) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916741) (lf 981902372954128470) (lf 14295916741) (lf 14295916741)) (node (lf 17249050845) (lf 1062972120894373958) (lf 17249050845) (lf 17249050845))) (node (node (lf 14161240211) (lf 117657408552976) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 9150422825756193669166) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492372788973043740) (lf 828739303625916428) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3244301) (lf 801715507442368520) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 117653515960344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 954876376337989684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 105014501015590) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 1062930883168043028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 120952453562416) (lf 13356032135)) (node (lf 26940786663433) (lf 837755296490618908) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125265038) (lf 1116998268757999680) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 936849883938816056) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745239183) (lf 9297861653864642740240) (lf 990907372917112892) (lf 11745239183)) (node (lf 133603213631667) (lf 1134999473396023336) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 860264503768612872) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105567) (lf 115461539561554) (lf 2105567) (lf 2105567))) (node (node (lf 116558232961156) (lf 1080943082923098128) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 138550143057966) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 105012756545548) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 990866691792273416) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 102261024309272) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 1135039055815114804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 105014769352746) (lf 16175177963) (lf 16175177963)) (node (lf 3342663) (lf 8117504222524730900500) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3244381) (lf 990883183661121574) (lf 155659)) (node (lf 1826959) (lf 16912449560) (lf 1826959) (lf 1826959)) (node (lf 14027382921) (lf 105565599039546) (lf 14027382921) (lf 14027382921)) (node (lf 1974385) (lf 122607894986800) (lf 1974385) (lf 1974385))) (node (node (lf 756683911430455428) (lf 11274616867) (lf 945870276460675120) (lf 756683911430455428)) (node (lf 11745452171) (lf 105563585773596) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 131955757547606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056315) (lf 129757338239036) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072136) (lf 819734300642934800) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424767508519) (lf 7896161319033439420456) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 122604673794056) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 666607515668217864) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677893641) (lf 92362466721816) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026781) (lf 864791188308672564) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 882810540257738772) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 8707691942095406694412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 93465468076074) (lf 4630585349)) (node (lf 105563922071696) (lf 1135026961187029016) (lf 105563922071696) (lf 105563922071696)) (node (lf 129206509461643) (lf 963872581281824826) (lf 129206509461643) (lf 129206509461643)) (node (lf 1153054011731837136) (lf 129755190755376) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7453250302387237781643) (lf 131954482479200) (lf 1062947375842558002) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 7896161312436369653788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933445) (lf 981897974907617358) (lf 5704933445) (lf 5704933445)) (node (lf 2072701) (lf 1062957271447494724) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 837748701971038224) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1135002771930906670) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1062924286098661384) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293443) (lf 8707628889501600137224) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 11677319192) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 105559559241780) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 81370840555540) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178809) (lf 765693304540315668) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 891813885987192880) (lf 4764803079)) (node (lf 100616656707719) (lf 9150341751067296202780) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 7896161332227578953792) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712098005) (lf 1062954527366152242) (lf 16712098005) (lf 16712098005))) (node (node (lf 10537246853) (lf 6420169578360718196752) (lf 1062950674377801784) (lf 10537246853)) (node (lf 62126769446953) (lf 783718697629237288) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 9150666042126304673878) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056891) (lf 111063493050442) (lf 1056891) (lf 1056891))) (node (node (lf 29139004497941) (lf 136349106503696) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 7896071250339426730030) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 882810539720867852) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375377) (lf 828737105206640648) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230805) (lf 136347495333912) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 963886874261880884) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 1004411579695415334) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 828743702276407316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164743) (lf 3506559) (lf 909834881834975280) (lf 22541666164743)) (node (lf 57727112241161) (lf 963856087936040988) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412305) (lf 9298276011418640646208) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130775) (lf 101162049855544) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 92368640737296) (lf 129749620686908) (lf 11745222791)) (node (lf 133053390700723) (lf 102265856147496) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798001593970114710) (lf 1004384089891045384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 1062972121699680338) (lf 2056415) (lf 2056415))) (node (node (lf 1677910035) (lf 9298275985030361579536) (lf 1677910035) (lf 1677910035)) (node (lf 67624059232307) (lf 954858784957300782) (lf 67624059232307) (lf 67624059232307)) (node (lf 106390194929471084095471648) (lf 1062926485121916940) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522845) (lf 666609714691473420) (lf 3522845) (lf 3522845))) (node (node (lf 778267) (lf 12885426200) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 8855301946572114755638) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 860288695306485802) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 990873288862040084) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8707745999584586399782) (lf 1204357)) (node (lf 2214830097) (lf 963886874261880856) (lf 2214830097) (lf 2214830097)) (node (lf 13960265864) (lf 9150449853951027707962) (lf 13960265864) (lf 13960265864)) (node (lf 62129722695729) (lf 107758515421232) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885787659) (lf 12885426211) (lf 990907372917112880) (lf 2885787659)) (node (lf 15771984011) (lf 8855301932278463594524) (lf 15771984011) (lf 15771984011)) (node (lf 133605361361107) (lf 131956025983066) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332443) (lf 909834883244310596) (lf 8255332443) (lf 8255332443))) (node (node (lf 114908697059465) (lf 954842291477315600) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 9298122875837170237480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 891787499385962504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050865) (lf 6272640657369000624136) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 11274616856) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 981884780365135924) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 891794096455729172) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 76972793757708) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 1062942977796046890) (lf 9463472261)) (node (lf 1384581) (lf 1117024657037197336) (lf 1384581) (lf 1384581)) (node (lf 1053955576127045770) (lf 9298239979323086733370) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896979) (lf 105015306321970) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887580933094851559428) (lf 79168327057424) (lf 8707854092572713254962) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 9150539909450900865052) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 8043744303011894837332) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227553852) (lf 936857580520210502) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5570453523) (lf 7822284257551779889168) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 8855256906177794457646) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 860278797688422412) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 882780298319101960) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 1080959575597105176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221944865) (lf 13825065012) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925227) (lf 860280998456541222) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 81367887380500) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 990893079265738800) (lf 9597689991)) (node (lf 127005875298439) (lf 7084333436405832597532) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967695) (lf 9298113881832055013440) (lf 131405666967695) (lf 131405666967695)) (node (lf 16913465586) (lf 122607895019576) (lf 16913465586) (lf 16913465586))) (node (node (lf 1140973575) (lf 85771570872336) (lf 990900775847247932) (lf 1140973575)) (node (lf 11216124826914795094032) (lf 8855220874082240544808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 9298239996915272777818) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 945870277333106768) (lf 1007727) (lf 1007727))) (node (node (lf 83417800140907063963435012) (lf 954842292282884112) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 9298023799943902789678) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 1004411577950584844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 74773770502152) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682637) (lf 954863182198259736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 1135023662652096564) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 1004418176765280294) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260741) (lf 909808493555843092) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 4496719896) (lf 107759119401008) (lf 9739988966106397196292)) (node (lf 57728185999369) (lf 1134992876326256668) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027448465) (lf 13825212494) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 107764957872188) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 9150341744470226436112) (lf 936856481612562500) (lf 1187857)) (node (lf 33538930286643) (lf 7896071247040891846696) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120967255) (lf 765686709819359240) (lf 8120967255) (lf 8120967255)) (node (lf 2023615) (lf 129755190755432) (lf 2023615) (lf 2023615))) (node (node (lf 3691175955) (lf 819740897712504856) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 9150548926545760272430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 1004393986301149204) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 747674507984289804) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 981890277923356696) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 117659958689846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960527) (lf 882798991828877354) (lf 7449960527) (lf 7449960527)) (node (lf 3490127) (lf 91263492030502) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 990883183661023270) (lf 90117)) (node (lf 1269903) (lf 13825064984) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 138550679928886) (lf 15503909063) (lf 15503909063)) (node (lf 16175194287) (lf 105014769811498) (lf 16175194287) (lf 16175194287))) (node (node (lf 92918464454791) (lf 1597464) (lf 990900775847247920) (lf 92918464454791)) (node (lf 101166412513416) (lf 102265050841116) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026200147) (lf 119860995244116) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528440295481) (lf 122609640030268) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 18143082815497) (lf 95667175669776) (lf 8707854102468317904964) (lf 18143082815497)) (node (lf 1387141674337476658) (lf 116559507521576) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 8120868889) (lf 122604673695752) (lf 8120868889) (lf 8120868889)) (node (lf 8658067577) (lf 6789032397843495747592) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642887) (lf 954848888546885656) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 1080959575597514798) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 860285395295158292) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 882782497342357516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3539297) (lf 8707854085975643488294) (lf 1204363)) (node (lf 6509830169) (lf 981902372551442456) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 131953878499386) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991998988336) (lf 115461539381296) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11476770955) (lf 14362894422) (lf 129749620686896) (lf 11476770955)) (node (lf 1941675) (lf 117658213859356) (lf 1941675) (lf 1941675)) (node (lf 8929206034056162730178) (lf 16912449632) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980598971) (lf 1004418178778546244) (lf 16980598971) (lf 16980598971))) (node (node (lf 720655664502898824) (lf 7084369458605781860368) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 819750793317351470) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1004418174752014344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1157563659344281792) (lf 7453232278088559411208) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3959644171) (lf 1080956277062172696) (lf 3959644171) (lf 3959644171)) (node (lf 11658630518499585720348) (lf 864793387331960884) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040911015) (lf 1004417076045676564) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 990868890815528972) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155205) (lf 3342701) (lf 1062942977796407338) (lf 1155205)) (node (lf 56628540203047) (lf 6862945485923151052828) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028331806795) (lf 119859653066816) (lf 61028331806795) (lf 61028331806795)) (node (lf 1990867) (lf 1004411580500721714) (lf 1990867) (lf 1990867))) (node (node (lf 1206980094371930116) (lf 954842291477086224) (lf 945857082320977976) (lf 1206980094371930116)) (node (lf 35737416622121) (lf 981870487116922908) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 1080980466318442580) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599005) (lf 108864469794886) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013723795) (lf 9298023783451228373008) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 8043618181331607306286) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839366271999406669852) (lf 801717705861644300) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326217) (lf 74773770403848) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 105557411659800) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268019740704) (lf 16107044916) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 945837291111579668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 111055640952880) (lf 13355835527)) (node (lf 1035927981531652230) (lf 9150368772665060474908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297862) (lf 8855419045659984740416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 891813887665029176) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 702640713149677584) (lf 990906273405468732) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 954855485616848936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 122606687084582) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105595) (lf 122609505992784) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670533) (lf 9150548910053085855760) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184553) (lf 11677728814) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 936823496263729160) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489084556) (lf 12482723864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1459212463387459588) (lf 119853210615860) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441600868458) (lf 122606687420454) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227975) (lf 1062930883168141332) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90119) (lf 3359067) (lf 828753594928267302) (lf 90119)) (node (lf 1564823) (lf 786456) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 1135007169977778230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 105015306240048) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731907717) (lf 756690503801831452) (lf 990902974870536240) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 8855274910680699322396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 138552693194836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130745) (lf 6980100156) (lf 16712130745) (lf 16712130745))) (node (node (lf 44533509398537) (lf 8855220860888101011472) (lf 1062970465587101788) (lf 44533509398537)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (node (lf 1549304248285167640) (lf 828737104602660872) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658034801) (lf 6124985639985762959368) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677910025) (lf 1116978477548142616) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998013082) (lf 9298239972726016966702) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 828743701672427540) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 828739301277106188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3309923) (lf 882798990016774186) (lf 1089541)) (node (lf 10805813393) (lf 1135024762163740696) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 954865382027067450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837136) (lf 12818645040) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11476885643) (lf 16643981379) (lf 936846584397135922) (lf 11476885643)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 954876377143345230) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 107759119622212) (lf 16846250171) (lf 16846250171))) (node (node (lf 936836693155233928) (lf 9150404794865009737744) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 954858784151732270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 74773770788872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 8707610875103090622472) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 819750793317302296) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 1135009369000722484) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 990873288258060308) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424567) (lf 747678908983590932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3441009) (lf 1062947375842476080) (lf 1613957)) (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 138551351017536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 1004423675128807474) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 1116971880478343184) (lf 7748515317645549535288) (lf 86321394720901)) (node (lf 62126769446959) (lf 9150666010240467468316) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 1080981565830070358) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224653533) (lf 1004417079669555274) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161436819) (lf 119856431841296) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 9297996778346138517550) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441811996) (lf 1004403881369075724) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3260685) (lf 8707664918298619166728) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736280076) (lf 119852807651352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 963883575726948404) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040943819) (lf 122606687060006) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 828743699323617300) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 6979813424) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 864776894657495068) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092016033906830) (lf 1135012667535917120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 945860937456959544) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 6420223621556246741008) (lf 1062964968028782652) (lf 13892722831)) (node (lf 133602945163411) (lf 7084369471799921393704) (lf 133602945163411) (lf 133602945163411)) (node (lf 999917328870719638) (lf 630578720997998600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105535) (lf 115455701016658) (lf 2105535) (lf 2105535))) (node (node (lf 954848892909928580) (lf 1116971880478933008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261800) (lf 927837187193028654) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827031) (lf 76972794044428) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 8707854069482969071624) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 1080966172666970136) (lf 778273) (lf 778273)) (node (lf 14295801989) (lf 102266795671606) (lf 14295801989) (lf 14295801989)) (node (lf 16980484331) (lf 122606955397162) (lf 16980484331) (lf 16980484331)) (node (lf 3162443) (lf 936830093333495828) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 91266444918822) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 954876376337989656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027366537) (lf 7822284280641524072506) (lf 14027366537) (lf 14027366537)) (node (lf 62129856946281) (lf 12818284592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 11274838056) (lf 990906273405468720) (lf 1138699)) (node (lf 15772016811) (lf 7822284264148849655836) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 136353804124246) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615731) (lf 891820484734795844) (lf 8389615731) (lf 8389615731))) (node (node (lf 82209907429036952849055752) (lf 837748699420852240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424767508503) (lf 954855486422417448) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626072694859) (lf 882810539452432392) (lf 67626072694859) (lf 67626072694859)) (node (lf 8657969217) (lf 8117233999950018412552) (lf 8657969217) (lf 8657969217))) (node (node (lf 3825410069) (lf 819747494782369816) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311931) (lf 12214255668) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 882786897200971796) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 882782497342455820) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1062942977795948586) (lf 1409392645)) (node (lf 319523) (lf 131948912312344) (lf 319523) (lf 319523)) (node (lf 129207314768011) (lf 9298122885732774887482) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541456) (lf 129757338239024) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1155085) (lf 702640708586242064) (lf 8117450195821876772914) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 8043735265026314502172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933397) (lf 1117005965339394126) (lf 5704933397) (lf 5704933397)) (node (lf 68727732019293) (lf 1062972120760156228) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5570207763) (lf 8855274904083629555728) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 6863008546213539004462) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 1062972116733624328) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 801715503818473480) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 927837185984806936) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 1080969471201902644) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 122605479460884) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277113) (lf 8707628896098669903892) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764852231) (lf 3539313) (lf 909828284765110320) (lf 4764852231)) (node (lf 127005875314855) (lf 9297915703657241051164) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300559) (lf 954868680561950784) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980533461) (lf 1062972119552196658) (lf 16980533461) (lf 16980533461))) (node (node (lf 702640716170477700) (lf 702640710196887568) (lf 990899676335603772) (lf 702640716170477700)) (node (lf 62125695639569) (lf 7084333443002902364200) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832803989) (lf 9298276023513268551766) (lf 14832803989) (lf 14832803989)) (node (lf 1056887) (lf 122609103339594) (lf 1056887) (lf 1056887))) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 864786792409727022) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053717661) (lf 882782499154460684) (lf 139103053717661) (lf 139103053717661)) (node (lf 3457297) (lf 882780298319200264) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 138546787024920) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 981901273039798324) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 909832139229970470) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 8707691946493453205524) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 936856480001851440) (lf 13745036271621)) (node (lf 31339370061833) (lf 981870486713958428) (lf 31339370061833) (lf 31339370061833)) (node (lf 62127843434513) (lf 116562057658446) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130743) (lf 122607895380024) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 7822176171160722800656) (lf 8707755023276515573828) (lf 13892706439)) (node (lf 133053122240658) (lf 7822257249148155150376) (lf 133053122240658) (lf 133053122240658)) (node (lf 6510272597) (lf 860278797419986952) (lf 6510272597) (lf 6510272597)) (node (lf 2056383) (lf 120953259155548) (lf 2056383) (lf 2056383))) (node (node (lf 1677910023) (lf 756690501989793816) (lf 1677910023) (lf 1677910023)) (node (lf 33539064422427) (lf 8855392014166615818286) (lf 33539064422427) (lf 33539064422427)) (node (lf 843877) (lf 1062972117002059788) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8117234002149041668108) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 927847081589604376) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 9150449851752004452406) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211047) (lf 105014769451050) (lf 7584211047) (lf 7584211047)) (node (lf 3342667) (lf 8707854076080038838292) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 8707773021182350671910) (lf 1597573)) (node (lf 4362346525) (lf 981901273039798296) (lf 4362346525) (lf 4362346525)) (node (lf 13960249480) (lf 9298023806540972556346) (lf 13960249480) (lf 13960249480)) (node (lf 62129722499121) (lf 122608700391472) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033271307) (lf 12885450816) (lf 115455700910128) (lf 5033271307)) (node (lf 102816082649227) (lf 9150449837458353291292) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410819158163) (lf 136354072559706) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255135803) (lf 1004413780731969604) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520417976457) (lf 963849490866274320) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 981877084186689576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1004411577682149384) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050817) (lf 747672308155727880) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946378259) (lf 954855485616750616) (lf 1946378259) (lf 1946378259)) (node (lf 35738221977629) (lf 100062001020980) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3326257) (lf 1062926485121630220) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 8117450191423830261802) (lf 10000343173)) (node (lf 1376388) (lf 1135043453861691416) (lf 1376388) (lf 1376388)) (node (lf 1053962173196812426) (lf 9298276008120105762874) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 97862910705714) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 819734300642705424) (lf 1062947375842918450) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820741) (lf 963886874932985940) (lf 6241820741) (lf 6241820741)) (node (lf 14020102025499227422780) (lf 945864779774967878) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10134659219) (lf 7896071233846752313360) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 9150404811357684154414) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 1004393985764278284) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 909801896485978120) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1116988373152940056) (lf 1286173) (lf 1286173)) (node (lf 70922862567473) (lf 14227767348) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976939) (lf 1004396186532397094) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 882786895388868628) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 101162049536048) (lf 10134560903)) (node (lf 819750800968704134) (lf 95667980976156) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532717255) (lf 963875879816708160) (lf 131405532717255) (lf 131405532717255)) (node (lf 16644980948) (lf 882810542673657912) (lf 16644980948) (lf 16644980948))) (node (node (lf 3154255887) (lf 7600761199080276983824) (lf 1062958370958917692) (lf 3154255887)) (node (lf 11216124835161333628944) (lf 819747494782468136) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5839151175) (lf 1117024657037197408) (lf 5839151175) (lf 5839151175)) (node (lf 1007711) (lf 1004418179583852624) (lf 1007711) (lf 1007711))) (node (node (lf 83418980732527781374738436) (lf 8855391997673941401616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94300641405253634983526424) (lf 113261375242286) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138553297944732) (lf 909804096918732812) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195157) (lf 1062924286098374664) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 100062001020952) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 981902372551442484) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 990896932522786854) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 936830091722719252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061023700435124228) (lf 105557411520536) (lf 1062957271447273520) (lf 9740061023700435124228)) (node (lf 12416524455) (lf 7084369465202851627036) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 131955220676686) (lf 16174948497) (lf 16174948497)) (node (lf 16577781943) (lf 107758515421244) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 783705503489703952) (lf 8707800059272789360708) (lf 9346855575561)) (node (lf 31339638579221) (lf 864783493874843688) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510272537) (lf 1004396184519131144) (lf 6510272537) (lf 6510272537)) (node (lf 1958111) (lf 129757338239080) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 837755296490422296) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 9298122879135705120814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 860280997248581652) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 747674510937079820) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 105559559241752) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 119858981978166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 1004410480452206634) (lf 7449731119) (lf 7449731119)) (node (lf 3539279) (lf 882796790993518630) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 91266444820518) (lf 155653)) (node (lf 1564827) (lf 14227767320) (lf 1564827) (lf 1564827)) (node (lf 14430036103) (lf 963870382258569270) (lf 14430036103) (lf 14430036103)) (node (lf 16040943823) (lf 122606955855914) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731907719) (lf 116553869975576) (lf 108858631045168) (lf 9731907719)) (node (lf 1400875) (lf 7822257242551085383708) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 14227865684) (lf 63228026216531) (lf 63228026216531)) (node (lf 8658034793) (lf 120959097602108) (lf 8658034793) (lf 8658034793))) (node (node (lf 26939175837705) (lf 7822203192758487072784) (lf 1062957271447568452) (lf 26939175837705)) (node (lf 11363464596172608782356) (lf 117659019165736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8120967193) (lf 860285394489851912) (lf 8120967193) (lf 8120967193)) (node (lf 8658067569) (lf 630578718649188360) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429905047) (lf 963856087935844376) (lf 14429905047) (lf 14429905047)) (node (lf 855786745484361882) (lf 1116988373153349678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 801722103908155412) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 990868890009862156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1062940778773151782) (lf 1597579)) (node (lf 4362346513) (lf 117654187327512) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 136351925076026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225898279995991730552880) (lf 122609640030256) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13624254603) (lf 786467) (lf 828760191998033970) (lf 13624254603)) (node (lf 15906201741) (lf 119857237147676) (lf 15906201741) (lf 15906201741)) (node (lf 8043744303020015894674) (lf 136355548954736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315739) (lf 990899676537126980) (lf 16846315739) (lf 16846315739))) (node (node (lf 7674566190327676371080) (lf 100065222246416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669463) (lf 837765192095268910) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 990866691188293640) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 7748380183268449107976) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 1116985074618007576) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 12482723892) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 945860935041040404) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 8707854071681992327180) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 828760191729549360) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 7084306414808068325404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 12885688384) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990835) (lf 1004413779524010034) (lf 1990835) (lf 1990835))) (node (node (lf 86321394720907) (lf 963849490866044944) (lf 990893079265771576) (lf 86321394720907)) (node (lf 26941189333009) (lf 1080949679992864796) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832804051) (lf 1135023662652194900) (lf 14832804051) (lf 14832804051)) (node (lf 139105067180253) (lf 122608834904134) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161207443) (lf 113259361976336) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 837765194645454894) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726983196) (lf 1004400582834143244) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3178765) (lf 1062924286098276360) (lf 3178765) (lf 3178765))) (node (node (lf 85835946946058649289785356) (lf 426008) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115624272032) (lf 16643981364) (lf 106115624272032) (lf 106115624272032)) (node (lf 16846266603) (lf 860288695038050342) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 990873288056373268) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 114354578489392) (lf 11208417415)) (node (lf 1384489) (lf 9297942725255005323292) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 9298140903429819285568) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 1004411580903374904) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 8855139796094808195088) (lf 114356189265980) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 92365419610152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 122608834625599) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105591) (lf 990907373118521426) (lf 2105591) (lf 2105591))) (node (node (lf 85771907383428) (lf 9298122862643030704144) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897448) (lf 131953073193006) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 8707800026287440527368) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 954865381221548056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1459221259480481796) (lf 131948912312372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517284) (lf 1062954526560845862) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260743) (lf 8707745989688981749780) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 828753597881057318) (lf 155655)) (node (lf 1826967) (lf 16107044888) (lf 1826967) (lf 1826967)) (node (lf 14027382981) (lf 9150666024534118629430) (lf 14027382981) (lf 14027382981)) (node (lf 16040714415) (lf 122607492284464) (lf 16040714415) (lf 16040714415))) (node (node (lf 11342520453) (lf 92362466721827) (lf 111057654333488) (lf 11342520453)) (node (lf 10994736881380117200906) (lf 9150422815860589019164) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 119861129461846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249018041) (lf 14966128700) (lf 17249018041) (lf 17249018041))) (node (node (lf 82209907429028706310520840) (lf 9150368766067990708240) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772796967) (lf 136350717116456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956272664) (lf 1004403881100640264) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8658034785) (lf 666607514862911496) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214797333) (lf 1134992876326060056) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 9298276001523035996206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 133056612319426) (lf 1004403881905946644) (lf 133056612319426) (lf 133056612319426)) (node (lf 3309867) (lf 7674674273965792755724) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3342691) (lf 891806189405732906) (lf 872488965)) (node (lf 12953329821) (lf 119853210615832) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 9150539925943575281722) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 6980100144) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 16644595832) (lf 990889780730888242) (lf 13624369291)) (node (lf 26941189349415) (lf 138548935098396) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 963883576398102606) (lf 1744981) (lf 1744981)) (node (lf 16846119099) (lf 122608700686404) (lf 16846119099) (lf 16846119099))) (node (node (lf 936836693155217544) (lf 102264245534736) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651826838) (lf 95663954493486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 122604674154504) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 765686706665242632) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 837765192095219736) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 12885426228) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 1004423673115541524) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 8707610881700160389140) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3457393) (lf 101159096746032) (lf 1105927)) (node (lf 96218610196615) (lf 756690505747988508) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 927847082797678656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 105015306682418) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940485) (lf 1134986279256260624) (lf 8117450199120411656248) (lf 9731940485)) (node (lf 62125695688721) (lf 9298239962830412316700) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916693) (lf 1117010363385905238) (lf 14295916693) (lf 14295916693)) (node (lf 16980484317) (lf 1004418179181199434) (lf 16980484317) (lf 16980484317))) (node (node (lf 7748434236364146507923) (lf 9664462864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 105564793733166) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766869) (lf 105012756185100) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293453) (lf 828737102253850632) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736230924) (lf 6442876952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 981897974504865844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 882810541465698342) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 7231952420594004721684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3383707) (lf 129749620326448) (lf 1122313)) (node (lf 31338833174537) (lf 10469408796) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 9150666030031676768320) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 1004423675531460664) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 756683905725431824) (lf 120953259130940) (lf 11745222795)) (node (lf 133603213598867) (lf 100066832859176) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951382) (lf 1004379691844468744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 122609640210514) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747780) (lf 1134986279256850448) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 8855364992568851546158) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 122604942589964) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 1062924286098735112) (lf 3440925) (lf 3440925))) (node (node (lf 221207) (lf 1116994970222805016) (lf 221207) (lf 221207)) (node (lf 116561454579844) (lf 105565330604086) (lf 116561454579844) (lf 116561454579844)) (node (lf 16980517101) (lf 860285396771553322) (lf 16980517101) (lf 16980517101)) (node (lf 3244363) (lf 8707800032884510294036) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1062940778772791334) (lf 1106053)) (node (lf 1318945) (lf 1117005965339246616) (lf 1318945) (lf 1318945)) (node (lf 13960265924) (lf 864793389479493690) (lf 13960265924) (lf 13960265924)) (node (lf 62129856946225) (lf 14965768240) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1006739467) (lf 107214061436974) (lf 114356189265968) (lf 1006739467)) (node (lf 12550758539) (lf 8043645193033766928412) (lf 12550758539) (lf 12550758539)) (node (lf 133605092925651) (lf 138552827412566) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615707) (lf 1004411581708681284) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 864770297587728400) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 963862685677174824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033349713947) (lf 882780300131205128) (lf 50033349713947) (lf 50033349713947)) (node (lf 8657838145) (lf 666607518621007880) (lf 8657838145) (lf 8657838145))) (node (node (lf 3825410057) (lf 837761893560287256) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504349) (lf 954863182198259764) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 1004410478975811604) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 936825693676208140) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 828755793951522858) (lf 4630618117)) (node (lf 352291) (lf 136347495694360) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 1080966172667281466) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663525072) (lf 860288695843356722) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 15944059559947) (lf 756683904919994384) (lf 8707746006181656166450) (lf 15944059559947)) (node (lf 96218744414351) (lf 954848889352650780) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 1135020364117311566) (lf 51132995625029) (lf 51132995625029)) (node (lf 68726792364093) (lf 909835982755938374) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422773267) (lf 9150422809263519252496) (lf 3422773267) (lf 3422773267)) (node (lf 31339772813353) (lf 7084369475098456277038) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605909) (lf 666609717040283660) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326211) (lf 828737101985349640) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 963865983540641816) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 1116998268757737524) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044840) (lf 1062930883168428052) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309881) (lf 801722100888240148) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 936849882931986480) (lf 4764917767)) (node (lf 100617059360903) (lf 783712100559470620) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 8855392024062220468288) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980582613) (lf 105015708975160) (lf 16980582613) (lf 16980582613))) (node (node (lf 1171471) (lf 6715317483540607893520) (lf 1062957271447273532) (lf 1171471)) (node (lf 62126769446929) (lf 95668786282536) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295802005) (lf 1080983764853325914) (lf 14295802005) (lf 14295802005)) (node (lf 1056863) (lf 1062960569982378058) (lf 1056863) (lf 1056863))) (node (node (lf 46732801155093) (lf 8855364976076177129488) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023593) (lf 8855301942174068244526) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553297944788) (lf 1004410478438940684) (lf 138553297944788) (lf 138553297944788)) (node (lf 3490065) (lf 936823494652952584) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 864791188308672536) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 116554675683380) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 1004413778718703654) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 882786895388966932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541129293829) (lf 107212048171024) (lf 945863679390810160) (lf 22541129293829)) (node (lf 57728186064937) (lf 85768349843484) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192721) (lf 117661569302606) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880279) (lf 1062954527768805432) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 756683908678221840) (lf 8117477227315245695044) (lf 13892968591)) (node (lf 133053390676114) (lf 837761896110571560) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120885333) (lf 747672311309844488) (lf 8120885333) (lf 8120885333)) (node (lf 2023663) (lf 122610311299164) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 783712100156669976) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232299) (lf 963865984212058158) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 860278798225293332) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 8707529812508821061644) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614215221262) (lf 954868679756480536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 9298023804341949300790) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211023) (lf 122606955495466) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 1062930883168501780) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 8707800042780114944038) (lf 1138823)) (node (lf 6509830173) (lf 116554675683352) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 116560715481146) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 122608834625584) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033517067) (lf 14227767331) (lf 1062964968028782640) (lf 5033517067)) (node (lf 129205167022219) (lf 9298023790048298139676) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 138553095848026) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 936856481008582724) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697043081) (lf 79171280076816) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 9298140890235679752232) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 1004413776705437704) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018097) (lf 6789149491433807593480) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959660571) (lf 963862685005709336) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311925) (lf 1080963973643681844) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 909808494965243924) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 8707745985290935238668) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122437) (lf 3195245) (lf 8707746001783609655338) (lf 1122437)) (node (lf 1368103) (lf 6420223628153316507676) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 113262583201856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 882810542271004722) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206973497100812292) (lf 837748699420622864) (lf 882806686598266936) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 963856088607408156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820693) (lf 8855401042256591503444) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672121417788) (lf 1004418178912763974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10403094675) (lf 864770299735310352) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 9297978763947629002798) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 1004396184787566604) (lf 53332555767837) (lf 53332555767837)) (node (lf 3227913) (lf 936823494652854280) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 1135002771930857496) (lf 33537050976269) (lf 33537050976269)) (node (lf 96716463925156082222497824) (lf 14362001460) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742795) (lf 105014500917286) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 891794094777827348) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 1062950674377408560) (lf 11208302727)) (node (lf 1035927981531660455) (lf 8043564128240474112028) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113813078204559) (lf 8855401031261475225664) (lf 113813078204559) (lf 113813078204559)) (node (lf 16913416404) (lf 882806688410271800) (lf 16913416404) (lf 16913416404))) (node (node (lf 5301739535) (lf 7822122127965194256400) (lf 990902974870536252) (lf 5301739535)) (node (lf 1466419) (lf 837761893560385576) (lf 1466419) (lf 1466419)) (node (lf 5839151127) (lf 1135039055815114848) (lf 5839151127) (lf 5839151127)) (node (lf 974959) (lf 990906273606893648) (lf 974959) (lf 974959))) (node (node (lf 83418980840614172431630340) (lf 9298113855443775946768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719529) (lf 116559910174766) (lf 106115288719529) (lf 106115288719529)) (node (lf 138553297895580) (lf 1004413776973873164) (lf 138553297895580) (lf 138553297895580)) (node (lf 3277077) (lf 882780300735184904) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 1080963973643681816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728707) (lf 117654187327540) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1004423674323501094) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 945837291111677972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098481635332) (lf 105557613084696) (lf 909835981346619440) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 100066027552796) (lf 11342766217) (lf 11342766217)) (node (lf 131955422773392) (lf 136353267253326) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577650871) (lf 122608700391484) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854093) (lf 6715398548333900709904) (lf 8117513256112264724548) (lf 26939175854093)) (node (lf 33538661834773) (lf 8855301938875533361192) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120885273) (lf 74771018940424) (lf 8120885273) (lf 8120885273)) (node (lf 1958079) (lf 5460866824533992112136) (lf 1958079) (lf 1958079))) (node (node (lf 12282159251) (lf 864776894657298456) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 981880382721572910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 105013292957716) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 8707610877302113878028) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 1080969471201902616) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 12214599734) (lf 14430101703) (lf 14430101703)) (node (lf 16175194347) (lf 1004413778987139114) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 891803990382477350) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 1062940778772693030) (lf 286725)) (node (lf 1826971) (lf 14362001432) (lf 1826971) (lf 1826971)) (node (lf 15503777927) (lf 1080963973644025910) (lf 15503777927) (lf 15503777927)) (node (lf 16040943791) (lf 1062954526829281322) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520455) (lf 136352529055768) (lf 1062958370958917680) (lf 11342520455)) (node (lf 10994520702000933650442) (lf 8043618171436002656284) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618214931) (lf 131955623329876) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121032761) (lf 122610311200828) (lf 8121032761) (lf 8121032761))) (node (node (lf 44531361882121) (lf 7895990169053459496976) (lf 8707809073069113884752) (lf 44531361882121)) (node (lf 1387141674136125460) (lf 119858042454056) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1549304248956272724) (lf 1004400582565707784) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658067553) (lf 8117197971152999383048) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910037) (lf 981870486713761816) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078634) (lf 1135002771931267118) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 1004400583371014164) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 76972793659404) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3195235) (lf 828755793683021866) (lf 1597587)) (node (lf 6509830161) (lf 1080981565829988376) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 138550948364346) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192107217) (lf 120952655151152) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476787339) (lf 1597536) (lf 828760194950823986) (lf 11476787339)) (node (lf 1941645) (lf 10469769244) (lf 1941645) (lf 1941645)) (node (lf 8929188018558074372242) (lf 138554572243056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315707) (lf 1004423676336767044) (lf 16846315707) (lf 16846315707))) (node (node (lf 936828446616682632) (lf 819734303461523472) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 864786790262145070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1004423672310235144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 8117315064743311228936) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 1134999473395925016) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 102261024309300) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 747678905225494548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1220741) (lf 3375473) (lf 936846584397054000) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 92369446043676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 131954281152576) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 936846585403932722) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 79171279847440) (lf 101162049568824) (lf 9731940491)) (node (lf 62125695688745) (lf 1116978477548699676) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 9298239993616737894484) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249050861) (lf 1062958370959122502) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013756563) (lf 116557896908816) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 8855274920576303972398) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492374438441861148) (lf 860288693293219852) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3195149) (lf 801715504489578504) (lf 3195149) (lf 3195149))) (node (node (lf 85837127537679366701088780) (lf 113254932578328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441922744) (lf 16912449588) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 81370840170516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 115454224334896) (lf 13355901063)) (node (lf 31339370061863) (lf 819740897712701468) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297806) (lf 1080969471202164800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896951) (lf 1004413779926663224) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956871) (lf 9150287701274697891856) (lf 1062963868517138492) (lf 9731956871)) (node (lf 102816619585683) (lf 1080956277062271016) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 14966128703) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105583) (lf 1004423677276291154) (lf 2105583) (lf 2105583))) (node (node (lf 116558702747794) (lf 8855419019271705673744) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 136351119769646) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 1004423672578670604) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 8707809033486695284744) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489035404) (lf 963872580610506776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 138546787385396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868452) (lf 1062972118746890278) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293511) (lf 8707773011286746021908) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3178845) (lf 882796790993616934) (lf 286727)) (node (lf 1564815) (lf 16643981336) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 9298276005921082507318) (lf 13356277897) (lf 13356277897)) (node (lf 8855513644349823500462) (lf 105015708942384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11342585993) (lf 92363473453096) (lf 1062960569982206000) (lf 11342585993)) (node (lf 12550791339) (lf 9297996768450533867548) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 14362083414) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200477880) (lf 129755190755388) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 82209907429036952849072140) (lf 9297942718657935556624) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 138549740404776) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 105012487749640) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 6789068426640514777096) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 783718697226534936) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026805) (lf 837769590141796404) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 122605479100436) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 828739304229896204) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 990885382684278826) (lf 1409359877)) (node (lf 12953329809) (lf 1117012562409111576) (lf 12953329809) (lf 12953329809)) (node (lf 120410416439435) (lf 9298113878533520130106) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507124990160) (lf 129749620351024) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13624500363) (lf 1117010368419266646) (lf 97863514685490) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 927827291588378652) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6241820755) (lf 9298122896727891165262) (lf 6241820755) (lf 6241820755)) (node (lf 9298289549712696230074) (lf 1062957277017636932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1204243) (lf 7896044212248988041232) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1080959575597154350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 1062954524547579912) (lf 53332555817045) (lf 53332555817045)) (node (lf 3285391) (lf 765686710423339016) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 864786790262095896) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 954868679756480564) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 105013293416468) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 765693303735009300) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 882806686598234160) (lf 2617319431)) (node (lf 127005338443943) (lf 8855193845887406506012) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 9150512907644345892928) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980582643) (lf 122607492726834) (lf 16980582643) (lf 16980582643))) (node (node (lf 10537279629) (lf 6198808649475800924176) (lf 8117513249515194957880) (lf 10537279629)) (node (lf 35737416572945) (lf 9298275991627431346204) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832804037) (lf 1135024762163822678) (lf 14832804037) (lf 14832804037)) (node (lf 1153060609606910172) (lf 1004423676739420234) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 7822284274044454305838) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733455517) (lf 122604942229516) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326221) (lf 7674674271766769500168) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 131948911951896) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 113256140750900) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 1004410480183771174) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 7748461254658811691028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541129293831) (lf 3408255) (lf 891820483057057840) (lf 22541129293831)) (node (lf 57728185999399) (lf 954848888547082268) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 9298239982621621616704) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 105015709335608) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 7084306408210998558736) (lf 1062970465587003452) (lf 13892706443)) (node (lf 102266796662930) (lf 9150404808059149271080) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553853078) (lf 666607518017028104) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056431) (lf 1062964968028889170) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 9150666003643397701648) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 9150512897748741242926) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321745) (lf 1062954524816015372) (lf 6510321745) (lf 6510321745)) (node (lf 3490077) (lf 666609713886167052) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 1135009369000722456) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 864791190456238134) (lf 1630279) (lf 1630279)) (node (lf 138554573168874) (lf 1004400584847409194) (lf 138554573168874) (lf 138554573168874)) (node (lf 3260747) (lf 8707809040083765051412) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 882796793409601574) (lf 1138821)) (node (lf 2214830105) (lf 1135020364117164056) (lf 2214830105) (lf 2214830105)) (node (lf 13289160840) (lf 8855301948771138011194) (lf 13289160840) (lf 13289160840)) (node (lf 62129722695761) (lf 107764957872176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812045835) (lf 102259078152244) (lf 1062963868517138480) (lf 1812045835)) (node (lf 15772115115) (lf 864776896805077020) (lf 15772115115) (lf 15772115115)) (node (lf 118211795902611) (lf 14630518874) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615675) (lf 909834889686761540) (lf 8389615675) (lf 8389615675))) (node (node (lf 114908697059469) (lf 9664102416) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855654) (lf 9150548923247225389096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 1004410478170505224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050873) (lf 8707529810309797806088) (lf 17249050873) (lf 17249050873))) (node (node (lf 84626873552489231146975240) (lf 864783491727163416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860085) (lf 963870381587218484) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 891817739512496148) (lf 7449944167) (lf 7449944167)) (node (lf 3211569) (lf 990868890009960460) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 990885382684377130) (lf 4630683653)) (node (lf 417827) (lf 138546787385368) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 1135009369001033786) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 1004403883919212594) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559941) (lf 783705503086870544) (lf 8707800049377184710706) (lf 15944059559941)) (node (lf 131403384971431) (lf 8855392004271011168284) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 9150666037728258162766) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227553884) (lf 1004413780866187334) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5570256915) (lf 105562780467216) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813337) (lf 819750796135940142) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 1004384090159480844) (lf 51133398294557) (lf 51133398294557)) (node (lf 3350935) (lf 74770817613832) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 95663954444312) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010417) (lf 1135012667535654964) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282196226605860028456) (lf 1062972117538930708) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359035) (lf 828743699055116308) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 945857082320945200) (lf 4765048839)) (node (lf 127005875364007) (lf 6862972507520915324956) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 9150539929242110165056) (lf 114912858267791) (lf 114912858267791)) (node (lf 138555110080724) (lf 101161445589048) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 1140973579) (lf 7084252365015470014480) (lf 936857579513495612) (lf 1140973579)) (node (lf 11215908654132681310224) (lf 783718700582027304) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990909030104334484) (lf 1117012562409160794) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007735) (lf 1062972121162809418) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 9150512881256066826256) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 9150449847353957941294) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510666338460) (lf 891789698409218060) (lf 121510666338460) (lf 121510666338460)) (node (lf 3522833) (lf 990866690986704904) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682645) (lf 12214255640) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 1080980466318344244) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1004417077253636134) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 891794094777925652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666230281) (lf 3489947672) (lf 990899676335603760) (lf 22541666230281)) (node (lf 57727649128457) (lf 1080949679992504348) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948559) (lf 119860592590926) (lf 16174948559) (lf 16174948559)) (node (lf 16577880247) (lf 1062972119954849848) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 8855193839290336739344) (lf 8707773037675025088580) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 105564391079976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5839167513) (lf 1004393985495842824) (lf 5839167513) (lf 5839167513)) (node (lf 2023647) (lf 1062972122370768988) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 85765396856856) (lf 5838675991) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 8855401021365870575662) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 747678908379611156) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 747674507178983436) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 963875879145439256) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 116560447045686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 828753594659766310) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 8707809049979369701414) (lf 1204359)) (node (lf 2214797329) (lf 1080980466318344216) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 117660227125306) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991999184976) (lf 122609103093808) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9597722763) (lf 14227767363) (lf 120953259130928) (lf 9597722763)) (node (lf 1053944579064422538) (lf 113260167282716) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 16107044960) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 945863686705791044) (lf 16980599019) (lf 16980599019))) (node (node (lf 114909770817677) (lf 1080943082922737680) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957911) (lf 1116985074618466344) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 936823495659749384) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 747672308961034248) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 981877083783626776) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 1116992771199516724) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 1004413777510744084) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 8707800028486463782924) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 8707809052178392956970) (lf 13221568645)) (node (lf 30239724216359) (lf 756690502795198492) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 882803389875388466) (lf 2023667) (lf 2023667))) (node (node (lf 1206980094371930122) (lf 864770297587499024) (lf 909828284765143096) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 9150548916650155622428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704818709) (lf 9150548947436481200212) (lf 5704818709) (lf 5704818709)) (node (lf 14020102025498287898684) (lf 990900776048754758) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12013707411) (lf 8855301925681393827856) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 7084387489496965791790) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 105012756086796) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 945830694041813000) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 100059182432280) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 14630469684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 122606686961702) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 909808493555744788) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 107756703416368) (lf 13355786375)) (node (lf 1035923583082487942) (lf 783712103512260636) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405532717199) (lf 9150548936441364922432) (lf 131405532717199) (lf 131405532717199)) (node (lf 16913465556) (lf 1004410481391730744) (lf 16913465556) (lf 16913465556))) (node (node (lf 5301723147) (lf 7895909104260166680592) (lf 1062960569982206012) (lf 5301723147)) (node (lf 32439284441139) (lf 864783491727261736) (lf 32439284441139) (lf 32439284441139)) (node (lf 7986667591) (lf 9298276037806919712880) (lf 7986667591) (lf 7986667591)) (node (lf 909407) (lf 1004423677142073424) (lf 909407) (lf 909407))) (node (node (lf 83418980840616371454885892) (lf 963849491537641488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136902151184567) (lf 117659421818926) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 936825694683004940) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 8707745983091911983112) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 1116992771199516696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1080981565829988404) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 105014501376038) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 990873288056471572) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061028098951421958) (lf 286744) (lf 936857579513495600) (lf 9740061028098951421958)) (node (lf 101716168335497) (lf 9297978754052024352796) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 138552290541646) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 122608834625596) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 6862972500923845558288) (lf 8707809066472044118084) (lf 26939175854089)) (node (lf 33538930286613) (lf 9150449844055423057960) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967253) (lf 105012487651336) (lf 8120967253) (lf 8120967253)) (node (lf 9445859000902036996286) (lf 6124949611188743929864) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642899) (lf 10469212184) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 8855419035764380090414) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 81370236190740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 828739301008605196) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 1116998268757737496) (lf 1826977) (lf 1826977)) (node (lf 15503843527) (lf 131953610063926) (lf 15503843527) (lf 15503843527)) (node (lf 16175194343) (lf 1004418177033715754) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 909818389160394790) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p34953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489600f8090a4471b9c2e186cea4430174130521f8ad215ac251521d8b4e168c37f521b851e0e1a171c23705c530b61668b5695732ae4616839118ad129e1ee8141094d48663518388a3271c648c943c98e360f2290bc3dd094d485603e916f906e1d0640a87408f2345bc3c8521381b60aca1c5c3af071548461d786a30715483e38186ba857f0ecc15f520d875a08b41e2520b8b2216ca143c23501320a1a904c2bb240f182c303858ca40b136c28543e3879e0f8a901c23501320a32900c41b082e115420551ff866e47f619c8a0ea3f716441f351f9a3f23cd40838f7ea3f304240858f02973f3edc0c88f3493a344dc4e88bb517220d5c5cf4bb5867a0d145da49d1a26e27444df833f138547de0238164a3eb1bb48f9c6e30d1d47c664c8ca70a62327a7bdc27704d23dea8f7cf2b1e8a09ac7b651ed8e0a1aea8f5cffb04e241e28f4c03507d1479e1d786410c8a0e1a8f2c235013a0a321f4c59307d1478e2c985bf079e08d404c8035051a1e1c1f447db902a1f6a8f0c04b04751d7e40a875ea3bf1f743b0c7c30ec147762c085830d5d45162d491448f17055c0e447538e361b3a0bcc475044e1c442b085f70756036c1b68817103a21b442787730f2221ac3a9884d23b60acc08781110c461894142859d009e026401685bf0b1e0a343c6878b102a215439888290f02004c2bf824702f2199c0fa86e103321a441c551db8bee0eac16680db0561212643188651091476638d83caa3af1c241df51d58ac21c4423a85708e6708bc1e54061819e032439980610051474e1e7859307c947468d787170dfd473e1ec856d0ad6102a3cec09d051504b642e879c824f04b40fd8126a39b06447dd51cb808e08ea480c2c705a224028e4c58d0c9e17ba8e3c14b09550c661d48318a38b1cec3ea51c389e6470627d8a04a32f0e948cb51bf80620f928dec3d900c603d420551bb80524534175832aa373029421b51b788ea11bc4a251b58f8a46ce4368790838f15842b881c7236320643b5c8650ed546be34f869d0b1946b611780e9025546ae2e5860ea353029421c43cd875a1c7c1af83cca34f173c21a86a50b1946961d683cca3471a842a886ce8a33067c28c51a18bee0b1c31244678ada03d4233519f814a10ea8cec6a50932149a8cdc5610452465c2b891998f9a207e410881ea32f08a41e151958d3606941bd51938bfa1bfa8c8c569075e1ab437f518f8c9a052c179518d81d2462e1178122a313144464641e78c7e1634337865a83cb07940fb81e6a30f0d4c1a08beca30b167c02b83f88e77217c39d5183808205928c0c7270fa545fe2de85e0a2fb16fc2f0517987ca45de2f291618fae20fe42a883e8f0f45843c351758cfa061419547eb8fd6458642e87d2a22b192c35682f4a05719f40c284ec8ebb21143ae480d83ea203443287749f7b1fac42e87448fe3180431847df83f607e415f86f50659179e30182be82db1a84293416782da00640b345e387b61f7a2bac5e70aea178a31ac77d02c918be31786e70c691f862de85e48fbf174c0578438820304047c147858d560e1a3bec13d0276084a03ac0ff00ea1f7c017877d00560a9c8388fc88efb00c4080472ba2c21df2080c2a720f501d607f80db020201d406e80f901aa1cac8bc44678c1a119a15ec3b305791dfe2b6860d08d51cce0e781d50192084c09d80d30052073c0ea91148e5700bc3c287330efe0a847e08faf0fe21e24206872b1f7a1f848ba477f805641c2399c031005e3eec018802b0542385c70d902b0fe21e24395877f0fc245dc8ba8ffb0e6641bc0e781d501920f640348213027600a28b9c56d08cd1e168b9803120f11cde39b8784a2e700bc0159172a2f71e0c3f3c8150fcd45e607f87dea2d345a43c3516f90da211a8b3c85d0fd51f7e016802f005645bc1eb916707d91c9e39387dea2ef001c000859d0489458642e882ea0e30f5c8b0480190ba1e1a3f8c007000616fc1454733806200ac0038003054e0a8483d902b0b7e0a2c3c687330fe2034c0048003014a109c838472f8e5e20028bac0090002166c1fb48318e5620c28b9c3d707da13547e351718e561f828b7c031005a3e0a8b6d15f0f1945ae3f5916990ba20ea8b3c4d51edd45962f285e10e0a18928b1c85f0efd458626a83ec85730ecc15c515f8e661fc28aec77f10be1e228adc85d0ef945663be885d0f611e7e3cf915790aa1e2a8aac59d0b65454e40e9151909e1d4a8a7c17f030600a28a6c18102fa00a28a5c56901d6039c014849b0a4e14942e7843887970eb41e551498d4206b4293514781b60b24088514580d209828a1c22d079545063db886d10c10f061d283c0a27f04fc179513d8106022401451398dd61b9c14882bca26f44dc89c913b86a20ce44ea5139a26e2fcc19b89fea26f0d2c199834913bd44d628084ff09e628a2899c4af0976432a898c13f225f1914179512d83f208040f1512b941e44a665084fb1925449e0fd820303c5449618e8366a247160c1748262a2431a1c0ca8a0ea23f1bac37182950715447637586e303560e2288dc13f0052162c17a48ff85aa23fa85dd0bb05f2446688c861b0c2e41aa88cd06d0c3a43c285dd1192096187485d51198c36185c824511780c244560328212921b0b2c16a890ca22701141f65111808205aa887c3cf097e0f8a886c229077d) (ReplayFast.packedGroup 6 0x7bc93752098e2248248ea483d906220f294fd1db0ea346cc3a8529d8526175294dc089019a049a94cd14d06594a5e071844ca52b1ab42955293819a031c01452918a5614a4249855ca51f1a5c29f8707251b206442286baa51711d416a9262a4c317d493052898592036c94252878082034a942c3c124d6043a941c9d50c654a0635381af05da0e3293fc0e910d30a3c15e47758ed61dd23b8c77110d149f60478126a4f7017412f5279a41215c293bc1ad0a5149d60db86ad0a5149ce0a981c8a4e30ff423486f509dd49be1be8285057949b638983c0a4d71d543e6526981d20af2933c7150781499601e823aa4c71c541e09199a33215c2930c0dd0895497e426862490a71f3c42947678ece1f3292ec57124b7207c42852598c060af292bc60d057949562fd82b2a45b1cbc3ec521b8d2a145a909c8451059482635e91fb908a20628ebd1d522a604423bcc7db0ef11dee3c7877aa37f016402d8212a37707d441551a7821e188c3ab8852a3370ff4277519381ba04428bcc47b0c5d452e30182ba8f7f1efc41151478296193417a510f9e8a164c79c510d802a007c0b54bb588da02cc0934179875e05e2030c04100c12bfe072914a93bf0f6c9164993846a2bfa480c3b1237521ce1e7917890e30ecc90441c7843a071a437c3a5233521b601891fa90d71a7c8c948658756484a431c3b32435217e19b8bb490bb264c4ef485985a6240242ac3a523ad0fa61e783e8909f0f3c8df479d8b821e7228cc5630a311f7e0fe87de90430f6c8d343c3874a0f0a158c3ab05610a2611a8288851b08d4146428b846a0a2a215c3d30855205611291468ae315842b843f387a20fca1fcc3d107f10c6e1d4831a848f08cc123424584660912124c23304910ace1d582b2855f0eac157442787a6109a18bc3a9062d0c561d4831486f30e9c1bc42e5846e0b923fcc3a522190efe1d283be877b0e941de43e5879e0f923e8c037221d0f861e783e0891b0f5424643f587a20fd21fbc3d107ed0fee1e883fa89130f54244449187aa1242245c3d50915112e2b3844a8eef1f443bb47cf8fa21f3a3dfc7d10f7d1ebe3e887ae8f2b1f443ca47578fa21d5a0fac82103e91dbe410876e8f8720843fc475590421d523b3c8210ecd004e3e180128f371f0c3cd474f8f861d3a3a1c7c30e851cc640a87308e9b20543a6484d909e21323fbc84f0fed1e9642c87a4908b219443147b990ca1ee23d1c8650f4520a643688288e6b21b439a480b90da202a3fac86d0fe91ede43687b68f4f21b43d34813908a204a403c845100d1ece42287b29023215440847ed90aa1fb23ccc8550f311d2642a8748900b217c402479790be1e5a412c85d10491c9642e87248ffb21743fe46e190e61b82416c86f0dc120ae43886e0905321ac370457f905215fa413c8270afd2096412857e8ef720b42bf4779905615fa0fac77903e91dde3bd81f48ee71ddc0fa47358ee607d2009c73500251cc639880128e5b1cb400947298e52004a392c7250025494e10e85610ae22064432886324a31a5c35d40498092134626883ec86ef0e9c1bb437b874e0dea1bec3a706f9145e2b185168893159c224444d8ace1132212c3d3084910a61e9842888470f4c211448f87aa123a91ec569247928961d78a2482db15a40b64bf384fa2fca1e4c3ad0791488e3779222a2270f5c889522987ae48a290cc3af2431489e1ee9226a3ab089c8ea51978e2a465a8f2c5c123c946e61ed91b8a38f19348e3519f87b6467a8cac3a7232946a61ed91a8a30b0f448c2519d8ad246722f3c3b30bcd1e161d78784a29315448a442bb87660aea160c3b3058111ae2b6846aa49f0f6c88945238ad2148a1f6c3d707d910f61ed843c886f0f6c21b443587b610d2232c56d08c9118e2b6846288d315b4234432987620ca2196c3b106590cbe1d8832e89470f74251438d875e0e321c3c3af070d0e161d7838489570f7425544a587ba1292278c56b09e113be2b584ee89db15ac276432787620c9a195c3b1065544e60769138a2870ebc8a1440b87b2102a21cc3db087110ee1ed843a89530f7425444e98ad613a2275c56b09d50f1e1d683c6878b0eb41e2452b8ad214aa293c5690a4d14962b485248a5315a4294523987b248e290fc3dd243d493611691d8a05715ac8155175876245d2838c04920e1489601d922502c91d9642c8764a49705040b547758eea07d2924c03707cd491e0af91df07cd49162c186588f5721643d552438c0618b2920c1ab03b948fe11683caa47b06d40b6523b80ba01a420b523980d216a4205523781e203b401443e7879e0f9a91acfc520d206f47c2511f8366447a575c21d104607243b8c7d10ee12896351838689eb140c27f84f5144927562ff85fd0b19215e42c8856932727545758997067e264a575c357068a2baa4eac35906860d544ea5233819e0792631cc6318a93c1e7ac8f09037a3c52631cc5d0902318a77ed2331e0e07040e18efc9e0f3c4c0de8f06a4673c4478281bf1ead2bbe1e7803702ba477c1f349df95de277a918c1a901920772917c56b0cf2100c277522d882e106c227840a87130ebc1c44bf3807a01740484aff8b7e02642bf828b105a1e3e3e1878e95df2bfc1a9833d15dd2bfe57f834117e548ae78f8f0b037a3bfa914c04b07d9277e4ef89a5067627fa913c1410951)) (q (ReplayFast.packedGroup 6 0x29fe6e483b1075e4d0c6e08a7f1bb64f2c6dc8dd309a64f349e84dd3875e0ecc2dc85bd053e02bc6e953d1808e0ebc1d9865d0b0e0a7c9e7c02302d14f3635885e520e2164c6e653cb86de4f262df920294ff02cc2eb86f3075e1bac0fe8205076214b40e186b503c61b3c53f8a8f05be29e29e3cdd30ba60a7a9e2c3b127870eb41b353c183b644429dfc643277b1b3432e53bb8c322ecc9dccb2f0592247a534ca6b14d20e4c53c53b78cfe0d9a9dac59b00a20fe29d9c59b24154ec631e813909194ebe01d93ad899a4e860a0816886830d041d883b3075a4e829d1cdc906de36e29d0d3a117222b6c9d18b2286830ec41d6836506814eae01f83eca753190c9134341a7420eb46e293a906760d044e153a993220cf456f53a787624e961d68364a7434e846e083b1075a472c6ba82fb06ca37129d1c2c31b794e861d783b105de006411d539f87620ecc02e825aa69f17dc9a7539d873a21529cdc3a70d2e20a29ccc7a70f894e5e389822505aa4a129cac71d0c5919263258648a727199416f8339062d4e4634b86bca65300a491b9328a71f194c903538d857a0afc149824f0b194b4607192d0a71711f420d53898dca1bd4316538788ee18ba946c5310d2a1c1c10e92b707424a329c2c1b70d5a149a9c1c0e501ce00a29c0d26b07854dfe0ce937d8d2e0dea9bdc67b065d4de638385310ae14bde113847125ed05ee335817b06354dde117937586c64dc29b9c53f039547ee3d587ba8d7f47ec35f53718e3e46929b7c53119354db663f846f194d4dae8a784eea6d314e429b8cc4a6cf0d140ba8665063532ee27e850319754d961d386970bea20a29b1c18509e12636298898c834f069c0ee53618a0a44aa0a2c149028a084a9afc4f913094d7624984e8a6b7284429f897ea6b305d40bb8bf8a6af08841ce870906920efa97fc0f30c024bfa9aac1ab07154d2e3718632996f25042388c4e996711bc63e495792ae336c4b78471196d255e4ab847508e632ca4abc96b08de255a9a3c60d01ea11a299bc17b266d4c4e98983e4a68b023c09552678452499a970d2e112a14ce60d59218a5c3328423a8ca4a5af191432d5209844a476c38991b30f8a0f0a3c5c19f0a6e1e2a8b2c82925c122ae10c84750e2214f496b4773a2a6043a3b6c1ab25d509560788255057d03fe24984ec81fb06741d3821901fe071407e81050ed31dcc3b2819681ff1db43b487650e6a03fc0cb45f38be606c4177457fa68e32942bf8c489153013c12346938c1a4ce230ac209065d17ce8c7934505e115fe2bf8ca1044e4d2c29685f28aff30942bf852d194217ce298853b193632240d683cb0dc6149c249912a8aff2f146508697074e22ac454870503761584113847523aa482440b8819103a176c2ec87b7108a21341e583c50d261b9c2bf85f322ca036c9378b668aff475440c88450d26205c3db8697241217642ed8561074e22ac454870505a60b3430a8b0d10520d742bf8c00a68f31249a38950a6a707249a8c1ed032d4d360a8821703914d1e6529347269a2aaa9a7c2cd0c454d369a4821926971c1445488ab194211d48ea92b516ce46840bc5347a68e3292995d32b03914d26650853f15554d1e6508475184a1c149298aaaa22b0bd488a864d0a4d4d1632585268fef1fdc40e519585be46529a1c13f05dd4d060c284ee8f5f1ebc3704b6f81ba036c5b752798e0e49e299fc2bf049a09541b4533da46e0afa99dc5f124dd4ce607a82bea66f19ac18c5335803e0592999c7770ff54cc60d88212a65f0d748d2932d8dca1b9c992532b8ede1ef2929c53f24a54ca614882bca64f08f414282baa63f080c294457f85be19a41bc857f22ae4c7c1bd48279062209a991c24b05760ae437a93228c2b1b6430a9208a64b092c15f932384120cb2990c49320554c7e0d1828aa2cb20748a888170f6e0444087802d0182068c04c837c8be71d143a68825108217cc8b285991051495e07a92568d271a4c8f6531d87ca4c6e05e93198e9e1f7298bc28d009e4c56398878ca62716cc988c8310fa94c360f2912703c64c34092530f8de61b3a986c03b010a4b9a985c6ab052e0e2a984c03b237e00a2983c2030255498e1149262a60b04fc0b45303836e0e22980c5870cb54bc614a92f0a5ff100423452fd87824bee0e592f98ede1f3297bc0dd021d4ad695a828f079607dc0fd92b0a5eb1bbc43452f383f60f2a978c2e700514bbe13e82b8a5db069c0d4913ca5d308ac06792e8a5d70a3c90852e9811e048a956c19d25594b9e0d381a900514ab61cc92aca5cb08bc8ec52e3835a078a970c8470c454b7e0d59210a5bb069c0b081e0a5b71b9437686cea5b31d3c42152d7a342475296ac7190bda18b2969c6750dfd4b462fd844a8c93192437f52cf845a4b3639083caa59717ec15852c98dce0afa959c1ab25654b1e01a80c0a58b174414f52c38d560e2a8d3c0db0bee469a960c63f0cb54afe14788690406484295ec39f0e120f0295dc219256e4a3e1cc928ea5731c642f69242a56f14fc3838570a56b0a3c37186e70716080c43451a1903a21348a8881723660b4c06d85f723422194138811082f30b340bc52b3851e4ac643492af8dde0e2a956c69706f94aae295918f07114aa63908632a54f1af4952c8450f8d4a8e125832d0412179a950c0c10b6620c43a3526f81aa) (q (ReplayFast.packedGroup 6 0x912a06c09b281951463dc837a8e971d743a5544f8dea18aaa26c48d001a0fe2a25d3d10911511e23f852d288d51263508522a88f148ca22c5111905510e2e38438a88328142828c84a87f174c21d543d813602f2a1dc0970e4950e62aa81ad0ab950de2aa855d286b06b429554338b7a185c2f054318b3601441fb542f863a0982a16c59d115150ae2cd85b28e53458c3945429863a0bca9b1c67d26c5509e205805f08351e6614a81b307090b6612282d90f321e02a12d22d07cd489e28d9226a5fb086c97e5423827218f42475421859a091242dc7cf10b5507e905941d906e1f6c1f047c185ca04b43e0541b8e1e0f0aa0cc3af07620eb45c78b910722299aa0bc3b3075a0bfc1db8b26a82b006401180d2a8270f9c8b085e0a8230ebc1d89342a81f12e41f3540d8a2210a2a05c0c10a721f82a04c07b22de16c2a03c6870b6550160c9815c99d333a4018802d1aa133a6689803519d1500e2cd85b092ab18cc094861d02122552a00c78d0e9a37329ffc2cd05aa26ba9fec6430b19376e04c809b1bee4f8c74b425b80620f9c8e2807a8127096c6ed80928ef717043bd91e4a7f709e401887dd0faa1d0c418807d068a482a9cfc74300f91e1e3c383e492670ebc1d8891f12660b7c4944ddb9bb609f49cf53f98b0217ba9fbc1390e491e46166934f0f2221925a7c2d5059a2d3a9fac5c72351195e36686569bb7376c20b53f38d1e19629f8c5870cb14fbe3a280b8a7db190c0a084cd242d4fae26d83f8a7d3005400f81688ef31de41f353e7875e0ec45d58e3ca7cb026405e53e3875e0ecc9e9c5d3015e0a7a694c6190b61342641385b285ef16fc412425b81260ec41d98d0904b61be46ed820b09de0bdc694912b8cfe39869ef8c8f26c2281a694c6f91bb6082c27786eb1a5209fc347912a9a130bdc049805d1a124e9c694c27b1a1334a437583b10df20eb43478d090d0e39826cbc109129d109e2e0842685ef024c6cb82f69dd30b541668b4c9d8709ec8e54e61941e369642f8c009b2f41c491484c91bb61bac1d886f9075a365c0c889f113ae36944cc827b1cc23ba434791211d853ba66ed8d9703220eb44f883b113ae36944cc84db1dd24f4c8904da584ca0cec9d38e609b2f369426d8d96a7c324dc48182cb129d4f7e26c912b09f213f450542f781260ebc1d883b327c24f7c1f680150032098c2c182f6a7bf1be40498ddb041613bc50383af07624f7c649865105e14f8637c80931bb6082c2778a0703221be40498ddb041613bc1d88bf9075e307c8388bbd05be360a9efc6f90126376c10584ef27bb141464753db891a16cc41887fea7b30ebc1d88baaa7ab0fe42bd848ca7a71bac37c827b0d1d4f4639787e49cd70e449314e619cc2136c73553bb89fa14144af496392c6232c27d896aa7734edc2d953a38d1e27426f2c56701c607d26efc19100f9376e1d883b31b9316a403482629b8b171c8cf4dc1803a034a6dec44f0bc536e62cd83f29aeb146c8cf4d39813a17042144cf38136030253fc4cf2225177e2e385ee868320fc2ef40938dd60ec437c83ad0682024c6de8a7f1aea34e40168cf30502371434791369aeb36f453f809300060ebc1d882a7054237946dc8dc90b7e376c6ba93431b820dbc14688011bbe20ec9e64a7f8dfa1bac1d98ddf277629fc9d18de50c5a18649dc53a381260d041538d39005a372467983b70502371253fd3bb075e1bf437583b107660eb45938ba3122a0b345d9862d14fe4e8c9a18dc0a777377c1d786fd0dd60ec41d693d3268637049dd8ba327463794316861917654e8e15193a2a7770d0410781fd27760a9c09182811b920edc6e253bb87620ebc9e993431b82377c37e86eb1bca18b430c8ba927764f4415093a2a7770ec49dd8b9ca7a7377c04983410dfa1bac1d883ad1aea29fc0178de50c5a33cc30c8b9d05022ecc9ddd3d31b89024e1d786fd0dd60eb40498d7514fe37946e48ddb1b7a4f546ef862d277618645d98ba9019e0e4453b53bb9b7a024c6ba8dc91bb629fc6f286fd0dd60ecc1d68ddf0c5a4eea9ebcbb305922cba9eaca7f27a237146de8de50dfa1bac1d883ad1bbe18b430c8b9d17664f4e19e89cea7a334e46de8de506821bf410786eb03fa0a0467981231bbe18b40828619123d4f362c793c78c32178253fca7f054e34e46ba83af03fa08141d68dc903ba06f45348ddb875e0ec46ed4a7f9aea0ebc1d88dc914fe376e17e8dc1175719141784a7f854e34e46ba8dc9037a07f410281dd075a29ac1538d7503fa08141d98dc914fe077452a85ed1b7a0b2c53b4a7f837a0a9c69c428987222eaa049c3b1075e4d0c6e083b314fe4f3414481670376376c6dc82a11a720304049809b278d376e6e481bb1bca1bcc1d786eb06de373469c81db1bb61b3c35a8c269b9b02640604289a79a379425684d51b9a0fa43e987d7100220fc14453cd854e34e41518db9013236f46e48a7f06821bac37c80c1017a070c0828ddb19e6134c36682810d1e197a53fc3b1075e4d0c6e081fd040a372453f8de505460a9c6dc8d3906de4f346ed81e303862a0a9e6c3af075a1b346138ba51ba70e746084a7f8e9e210c3a28801051337241d883af268637041d68a7f1a720a846de8db906de16fc1448dd32796376c35a8c1b059615d29e5c4d303b6059a6e9c3af075a1ac42ba82cb1821) (ReplayFast.packedGroup 6 0xf8c3ee874f0136144477684cd1b6614660df80c0831b3b4ca51805f1ada3b4c5188e05013208d4a5d8ead006a0f3c55884ad0fa2339c2af88a11dea134c6d9818d030e04cca328efb07d21f4c3ee87250e9e026401a91e3018202f40d2869b0a32036440648a180be35b45188e05013252ec7568035156212b41f187dd0e9e22846d988a51df6164c2df80c10a7221ca452c05f1ada28c4702809929763ab401a85690ada171c21e80c1002e008c0dd81649143017c6b694bb1d5a00d4221c1bf1b9910862b4856d2371017e55884211dea3a3402f94870ada15a48dc8ed30aa652ec75684d31b6600dc2628eed095a1f44673856b0abe3b8c6468c95114231d43e985150885017e2b685691562108477a91b91da61f442698db3032234b4a5d8ead006e131477683cf095a13ec26d94b31d8a3bec02f91cf0b2616f42ca83e7114a325c3e9848510493a3655887d11d1a19549ef921e9d1b1084a4f8ef48a9715a4366855a88432ac425685690ada3b8c3e987fd0842152c74684cd00823bb426d8ec5292a0592746cee30fba1d8429694bb1d5a2ac4256856b0ad236cc26b803707ba471c72781311d1a0704a3a454b8fa2108427d8ee30fb2204c2968ab1095a07fc10381bb0a86152c0f08ab10ad213347768e8d0a221ad47698dc51df5108677187d30ffa459c55884ad0ad210842668eed297a3714769851109161224008857d085152f677d852d0de21ba42b58e8d0d9e1ad464a4ee3a9763ab455884ad07c2164c1538efa884315a429694bb1562135c2b586430956007c3e88db3032234b401c81931ce61c9c210811d0122104413f8ec5230a378a210c5690a5a52ec55884d70ad6190c25580231b660f748e38e4f026208dc7568037079e1bec108820d0dee15b4771856f195a332420a9239284e378c1978581180a10f476984210e4a090415f8b74a9772ac42648eed0fa213546d981911a5a103c76284db099e3bd42b584131dc64d862b78c8e95634d84756907107da011455854b98ad632ee2828cba956335b474694711dda1f442b581ff040e36cc0ee81bd09662ac2a37ca7f03fe081c2b4907128dd4d86a388eed09624d82558cab109f62ad21fbc0570b3e0fda9b0d3611909110e34a870709f6088c3fe83d50266061c24680df0c721ddc41186e108864de29b0c7d109f615ac640521f8ad64d82252c4a5243e007c2c191cea6c34d8464753dd89fa4f72a5bc05f239d52d62649470a9671bec3748eed09ae136c3668ec500be473c2c084110c6617baa58c56f088231e2a57cbc114da14cc5df54ad8d9a15a42698554a95702cca54c1ff040e15a4a3754a7899651b2a52c13302b5528e776856b0ad215b421b84350046161c25554a18d6219625c0c2cb1701527e2b4855aa8ef1ba437b868e946315a42b684e3815e174c21e44e18c8a0bd2223c4e309c2111c22291ba8fa351dc3588a310ad215542ad84ad0376133c26984c51d5a36cc77680370fa204cc8ef5477a93e51dc508865527bd527ea3b85691412281424094711dd94fce2b4856d086e005c1f640e188de283206fc0df01c21c92518ca3127e5520e16a9482a93b4a9435c549b820a22caa4cc56b0ad251aaa4ac023003e04fc8e78e4f0b02508c21e85111da5524e197836694631bc437481ff040e1b3c51882a703c528c6a4986e9146251dc106856b03fe1bdc2b681670caa133477684db1d8a48e48fb813f065e0f2c1b354939d1a3bd40ff82071b6607840e0897ea7e73bd49f98a0b292314c450853f38ad22822518d3f3138926364c69491145a14fc51854918a6614e451b53f3a926525410686e90dee5244a4c832b0c8a4fcaa4cce732262393c17c8e8ca26f469489b5493a926525673994951d19525e19589d0a92b0bfc17c8db328e6393aa49c6f10dd207fc10381e3054e1b3aa48c1ff040e0782965c0e32595523e2b58569191a14c464a548d837e2a8a92dd25b0ae1477e8ef815aa917142440287d4a91315ac4a4856b0ada521c2388c74a90f15ac64754858e921cf2a41c7130bea0894239925fa4be0f0aa40c71108ea475492dd25b0c4951fe98c943c8e5b1d24396525fa4be1f2aa3bc56b140d455695286ba9a7b35b42c8947728f651fc8aa86871a9652041f387d322b6472c76182810546350469d8ced1a7a167402782ad048952060188ced283b0a048e55155a8ee51fca3d8d6d0b2250748aa547f895a12c4a368d62a8f709948e55479828212aaa3bcd371ada12fca3b867f006e16441f387d510624554132926519da09dc6a054779a6e00dc2c884bf07ce1f743b083df28f251dc5e254799a6e00dc2c884bf07ce1f743b083df1a6e51e4a3f94779a9e34dca3d9476a8ff15ac0ae850528fb13f45ee547b9a6e15ac2b482fd1a8a191432c86cd09ae052c25554798ad615a409781330262358c6a2864d095551de32f865b0d9a190c3228d671ac635140e0813328eb0bf40af546d8ad615a4a365473827e47daa38c643243d51be0ee8556a8db0504252546b87ba471aa34c30b05c550862d8942100f5519e6ac92391a7551962b4856d28c7171c21a51558b2215ac2b693b31ab248e48aa8d3aa8c31ab40db838aa8bf16f4a09c593282526364c3898d1311517638e868ea8b74c442d854598b22515e343826f0b65515613b8d28a7774eec4b1545380ae)))) (q (q (ReplayFast.packedGroup 6 0x1c02f86fb0de21ba40ff82070c5a20ec3e8877b1ace3bdc150861907963a1c1c58c6f18720e3c5f447d18df6084437481ff0ad2336430c8d7305420f2c15e8b8118c91dee41d856b0ad237ac30c8d7309060a842108e911c123b5c6d9823507a60f748e394a70fa2394c759863706de16443bd4deb8ad247c241dc5690ada35047198e290542163c70a8deb107646e470f483b8b7e1f8404e883b1002459c8f2842906de144470694991c4936ce76b85111de136b66d689551b6e017c37d86f10dd215a43678d810c5a18648f84955800e25541538d3692ab0a9c69e90711aa9001e003946512a934ce262947092ab001c5188954997b21cc3588d3292ab02cc15445dda622482a16cc2ad05b11346011816a890715ac2b6859d0b36368a009c02302c9002609f8164800f004c2ee8955295a017c37d86e90c5a00d40158d9f1b66001c2688ea2800f01242c780350012000c003856b1d36386c55885bd0c324f1c41d9167104a10a4242848309a632f24b3c56b0ad2259a6d9c4d11d6534ce2b485550ab612b40dd8c5787ce2f7e98c80c092ab004c2ee8955295a367c02f86e903fe1bdc7198ed71de2026c02384d323963a441e583ed1d662f7c69982811cee1a3c25883b70d0e315a5efc591020a4c724aac5dd0026017c37d86e90bae18b4269858f1b3e37f44aa8bdf0c32011c1f68db307ca386a4aac5bd0136163c71293c710821d344aa80c097bf16f404d858f0dd215ac0ff85691bde0f2c70a8c630bc220ec42091670e9a10a4060839b17ae12045ef4def8b7a026c2c78569278e21043a68dee9bfb367c05982110dd215ac0ff85691d9a387c30c91cb07963a0463183b71cce0a040918d1d020a259a6f7c0c10376155a6d9c5bd013615a43ee87d70e9e36ca3c7c78f0fa936ce41f80c10bca06ec35885589b53167402782710489259e4ad8967090225826d1cec92472379a6cfc4c728d925560dd81668bbb004c6cf85dd1b52368c2208da30166017c37d82110dd207fc2b689551b0136a605994a91af2026c2b58db30cfe13146d484db243e281a6d9cd95006a017c2c883e50faa20c43ee874f1ada15b42d786111b3711f407c80bc9af3133ca3745dd816608440ff8d9b0bba36542078cf1081a368c09281071182522427d894c8bbb004ca55805f1b3e00d42c88013095a0f9c6d986b10bba1b346db45dd8fae20fc2c885bd1af217726d9c013016607fc103856903ba156a6bcc6191b0135b62b5856d0b3a166c6bc92391b3534b6999844a956715f42bc944c956315ac2b6859d0b362a1e6e792391d2922961329264914348e420b47f39b9648e473f47d18ad615a4a3c43f18ad615b42ce859b031b377491c8ec08027004c0c6907111421fcc1f88ea6890f15ac2b692391bba10440278d2687e300d402f859128e23b9c04d83d30ad615a42b688a51902320c639889d07ce1214243841f0fa61c94412804d07e21f42452d47109623b9a3f9c8a1114a12ec05987f2914b51c405986f103fe081c2b48ea30a22511c64b853d03c62a92450d47101663b347678e9b096a1fce0ff82070ad2320c642853303c62a820c6d471016607fc10385691b5a367c0ef8da90a2206342578ab2831b367c6d694711b52144437894470ad214f464b401380be12b40098dad1b3e026c0c68db70fe613246ca8591006a0f9c3ee874f0182070c6c747f39b5a02cc0ff820703be36a428886f10dd207fc10385690546363c1c583cb03862a1c54a838f14e51e3e41885ae831b026c256805f0b1e16f40c68da90992365401a83e70fa61f743eb91670e9e20fc450418d8b7a017ca069167107616f42c793c71b01004e02f84ad09aa13340c688a5013208d43c78ee71d9e3a9c1ea85c10b2200d41f387d30fba20043fe8ab119ce392c09c863d091a004c41284db009a1f462ca91cf1d811e3e02f84ad09aa13340c688a5013208d40598207042202c4378878f1d9a3a6c2c8803507ce1f4c3ee87fd0fe615f469687d11c8934b62668ecd07aa12b42b5856d0272508c246801309b6013475b83d9247237540278d1d007610440148ecb02c24f7c2b78655154e14e465147f38ffa20041ea8099046a2ac46738e45027218f42468013104a136c0268595239e3ada3c7c5c11a5a3a8c288940d0fe61fbc3c7872f284639045588ce69a5b17042c8803507ce1f4c4009167281a2ac46738e491d060dbc8f24ce78c8a2f6e09f82f495630db490148a58de2081c6fd8dfd1bfe38042c880350a220f9c3e987fd284637bc3e8c645027e0e2c17a418d899a1354256856b0ad20a8c3e888a51d463a6c0c68ea6914b017c2c783cf23d21f5c41f88a51d9e16f49e38e28914b0f3c8f487d7107e1f743a787d322ce00d402f858f114a017c37d86f10dd21b3c740862d1c3e1ad430c8ca6914b026c2de88a18852026ca0547d18ad615a476b8ef71de206362888c8d192e13ec504405f8fa22294450818d29763ab402f8d6d006a2ac425687d1099a134c7768ef507c61f4c3ee87d90ffa1d3c40980c10a86004427d848a914b0634a5d8ead00be35b401a8ab1095a06ec4528db3099a47dc776813f1c9e0f8c9169422914b06343e8856b0ad205445ed84fb17c5063655887d1031a3bd426988a19b66064c0c88e731a5a20361409264831b52ec756805f1ada00d455884ad031a) (ReplayFast.packedGroup 6 0x105c20a83f10ad215b408e847d0aae18440dd83b9031a00dc1f387dd0faa1d8441885af297234cc0ad81331bb112962fc8d3b094a29fc6ee44a58bf234ec02283ed0886375406f84a519ee037c2b58569077206442648dd909b6144451145f98886375406f81ff040e02cc003814f1af237740ef84a5037e17e2221c44328ca379c2c787f3099e4fca3f9ca311b7651946f385bf084234ec04c8007006632f46e74443884234ec0038ddd146236ec0c687f31b9e164401b83e708421f7469d874f08851fce0a78ddd03fe081c2108d3b03be06fc26e8dd7082617e667b854b832225fa26ec56f154d12962b684132962375a0c6c4b3031a12b4a3884bf1d450636256922881bf137406f8591150e012c1f680df0b222a1c2c78ce1077222945c0856b0ada133c0c68191005e17e43ad91e1054e1cec1328b6d010204145cc40df894a037c25688a517020ee401783f10ad615b426781910a9648e476085f90eb620c48f0826504f616cc3438b7e8a9722945c083b901be12940c884cf095a00bc6ee85f90eb61cec8f08dd1114a2e041dc8191094a00bc1328081081a375c0858b98894b2a1c1e780df095a22945c0886d0fba1d841dc8b95005e12940c8815a894b22945c083b901be2a1c1e784ad10da1f743b0856d0ad6129491c87f30faa20c401783f1037605442fc8ddd0a963384a2a8b988fe712b45ca819115dd17e65ca815b03821fca26ecab10771037e91480df094b229420b40df877222945c083f1094a2e5c1ea8ab109ba012c06f44dd87722ac42528b9707aa22945c083f107da037e543886d0fa61f743b083d5172a2e040178a290ad6157c2b4856d0322286450e8a13143622140ad848509ba037c412841b033e087420f85f908da34b2252c56b0ad21292670c56b0ada368a5ccc56b0ada387491c8dbe950f15ac2b68a86972b04cc0988ce1172e19345cc4ab1895a12cc55848a5914a2e52670c56b0ad204bc09984ab172d22962b5856d247210446eb88a50c3a36fa452c56d0ad648e42078dcf077212fc2c8803707ce1f5441883f1114a16c2631c133096650121f8c5950b3a166c1f88b81296e16742cd83f117022e566e8848384fa49921f8c59b0b2a0fc41328277088e473c70e4447802a08ea1f8c4470b3616741f88b9909060ee417e8dca890716742cd83f11732120c5bf856d0ad648e4036827b13d7478420b4483888e0bec1dc43f18b36167437486f707e22dfc347912087e307fc1dc859d0b3652645cb813303220fc422385950df61bc4374820718c62e5402182a70476120c150827b1b7e0f2c316838b0c3227f41c789ea972b00bc0a781ff040e2db40ee81bd12e6056c13d875b1ba21cec5ca4c638b3a166c3f9c56b0ada1fca5ccc56b0ada2e625a1c27b23c12ac6a388b96945315ac2b68ce52472338a223c3f11452166c2ce85730af616542b5856918c62e5c1ee91c7088e51c426486431ada2ac42558037025e007c1f38aef239e1f4c0c88dd11a36390c0968b4298c728a42ce8c6319c20ee4025823b04f606441408cf699c3318c1f88a290b3616742ca8ce117020ee4025823b04f604cc01782651ba205745ca8d378e761d6a670ca290b3616742078dd104fe47825a1d4691685318e1f885730af62ac46318ce109a635b4099803715de0f9c3e987dd0ffa1d84246815f09fa06ec2b48bc50caa156a670cc6308fe135c66cc14f0771318e55883f118c60ee21a0c3410fad318e2b9857b026600dc57783e70fa61ff424684fb17a90fc62cd859d095a51c41f88b9709622ac21f8c4ad0b361674a388b97096612bc00383f114fe2db2514ca2907712e6672192391b8528a62cd859d16fe064c37b86e90d1e1a1c2b593df14512e5e2b5856d1bb248e475e4b95a39e013403e4b818ad615b468d923919ed2dfe2b5856d1cca48e46e34b6d8ad615b4a334b4384fe48824b3d15b0e71255611a82ad0f3920ee25a94448fa315ac3bdc51328fa2732289c4f90a0a2722223c4cd28d90eee18e82f087730eec02f83b9054e36dc37d86f10dd207fc10382a11b1e36041e5862d071618646238c23071e2f0a1ddc77b0772076c2b4855709a61dea1dcc77b000e34dc4aa8d5910761f446b98d9f1ac6338402f86fb04221ba42b581ff0abe15a42b691cb09a63b0c1408d4f0796350431682bf02460aa430c8c6312ce28c41dc83bb059235745b68b7716fe1454289844692ab20ec3e88d731b3e358c02f86fb04221ba42b581ff0ad215b491c84d323960a041e58d410c5a0afc091861918c6259c1648b7716e612045bf483b841a1bdc6a5883b065a34ec6cf8d630ad615a426991311a9e351417c830d17322e5c2408b94907715b42b592391ab21f446b9805f107609f48e5483b9a82166c2c78d9f1ac633b40289455105e1c9c9f547d19a7a01246aa42f7846a163c17b477b8de21ba44aa86cf1b5a2554003805f0df61bc410886e9040e15a43bd87d117020a8431682bd0716339c761883b1dee379c7198e911c12394c156836f168614c45a2483b840e1bc41c582110df60af441d8e291c963a1c7008ddd187318641b782ad168d20ee10886fb057a15a435a8e151b9620ec6fa4b819ace35cc35a8d4e90770ab430c8b7f0a622e0a3e8c6e903fe4694a3b87d11cee39b435a8e588fa3083437b86590c8a525a3bdcdad12aa)) (q (ReplayFast.packedGroup 6 0x2dfa8a4c71523321fe289ace53280544860a38212a01b06dc0d784a89fd706141964f518b3e514a4b3c9671b513c7610d839f10a93bee7ad81911fc53bd60a881969de3086429f8ce51dda206c40c81050eca1dac9a94eed8a7e33948d881cc9dc71c1c6d14edba47246f415c4ed799b628e4668c4fb19a124ae0d7913c922324ac48888b9067222ea488c34506a22442495c92b178a0cdc4654c0d981a2f145ce8345139d3036606835106722772606cc0d066e28e2032c06504c13b4e7698f5104d63c72769c27704d24032766c49700513b2e0db838c9d9301a412f4ec5809e3822736c0ed1cd91cae2ce8da90e5616c2739c70f044239ca75ecebd146613fc50f4ebd8a0a140c661457f8afe337a75bc50517893ab630c90fa9d373a6c30e861b1fe93a6e7f686191fd53a5637386f50d1d3a4616e83029d1b48ec1304e7f8f061f9c8c24e73a6ce4e641df43f98fa61c9c1fc4e6d81460ae2733c59d0b61399610481229ca745bc03d4e4f845e4692722c60d08f9390e23c812a9c6709dc8f740c384960cb205fc0c3000602fa704c0311c11387601a947f19c5382603d8e05a38a213a6ffc0e9057137f640e884d0c3d37d66fa8dfd06960d2451c4dfd978a0d5c4e74df598da2ecc1a889fc9bdf0adc3074deb83ee080c0914955855a25548ae8da89bcf00c40278da912ce01ea6f2c22b03b9378e22891a89bbb463c2764dd9a8b60f926ebc22b0245375602787d30fba1f548ad87431062508257fc20315fd37462c893129b9f481c9c64dcb8dde4d2a6e3c0f1267d370e16691a692030894942458b8b162402439c59310e536fe01b940e9b7700d41f24db78b1e51523c8c5f70f2136ce10e93729b5b08949444da3872e494a34cc4f50d31152e113854a839714cc0e54d9f8b2249226cdc59d28b136062c987e09ae7163ca194d6d875637926aec53326d1356616a92089a8b089c9454d3d898a4efa69dc7212349286e0c08a1a9a5b09c4a164d1b87324dfa67bc21b2579339610e92b699c70f3c8f4486d879e21b23cec2350f391fe638a87f899c313349d44ccd88ee4bfa65ec5692291003e0078de2997316444274c8d960211c45844c75813216fc1454b99897e0f9a5cbc51b087505ae3be816a972b08ac9864b818cfa4d02558c54f15612dfe332831896db0a3ca304ab38ae21fdc2264ab189262a1a0ecc0230032047c0ec80d2950f06b42934a29840207e40ef4a2380c6084a50dc2510659112606e84710891284e11580e7042527d62ce8244914b192417a48858ada03ac109486f8436089411088b2904b20944378baf02a227d2437c15702a6270a412c97d14d6055454947f3871e0e4453a4773871e0e445384699a26a28d489a84f719991a1616f83048c73174c0578551087517e6302858c8b5f1bbc8b9454b859a036c23a877323a9146638a886e89bb037423985f50899110e2b49330888308b48d241cb833e08740e54007888652d400384411af23b9a220c00701be110c26d8d79290e0ee42b585f90ad615b463a86fb0dd23b7c220846f1d9e3244a32862a800f037c28c84430ad607fc103852d000e136c83881df09ba323c2b585690a66323226ec56b1545001e2968519088652d40ff82071ac6001c0a781df037e13742a58d2289bb104c26e8eda8a33110ca5a80df0ada108453f85190c723b342d7841329623b6a2d7c443296a037c53f85190c7216bc1dc804507da15a4691819114124f7c5058655292116be1dc856b0d0a16bc691468588261a1476d4639a96a29fc28c83b9084215ac2b484db0c72104c34291891d951a162b593608c7315ac31c85af1a3918e62b58569231114661dc84210ad63b9c76784db0a3217e62098d270b5f064450345198ad615b476f844118e914562ee83e6894b190c255444585a60442221c0df07de105c241800e8177191432c40918086015613d823a801f037c1f783f10ad615a42218dd5094a373c20a84170b2217e4256800f07ba471c6e1805507ce1f743b0874f099a0ee469986431bba12ac00c84450262007c28a8d3b013606fc05d815b01f2024228ac569001e15ac1ee91c71b8617e425680df094a373c2c8805507ce13341dc86430956007c09883f107de105420b8d33088a00646ee87dd0ec20474048815b0382372a048c59109fa02441329312888b00646ee84ad07ce1f743a787610fa61c9c1fc800b001a013422285191a7650540dd815b032602441408dc6888b37742b581ff040e047469d81df2919015601b83b8801f17e425684a51b9e164406f83f11bb2136c00787ff0e5e45c43ec83f900a700041f3400f81be376426d85f9095a110c6ea800f1a76001c099848d091618e434c851501be110c6ea83f1094a373c2c8800700660f943e9872707e611141fc805300aa1f5441887dd0e9e026c1f7841519c615b46cd856b191e0fc42af861108f616bc4a48685044e46ea007c0df07de129420a8417023a136c2fc84ad1b9e16442218dd519c60f441f8856b0abe15b41f087d30faa1c9c8b3883107f20fcc559800f001601540298445104a10a431c86990a2a11f44a48c8f0c22089c2d781f50d0a20aa2fcc4a51b9e110c6ea80df0ad615a43f98d3b0bf2377425d94711bb2136c2888cb88fe7037c2b58007031a1fcca388dd88fe7136c64045f9894a373c2c880df07de) (q (ReplayFast.packedGroup 6 0x2f92a6ec2cd08ea298c8f18b8ca9b750548c154d985962342a6bc3fd17014c361ab82c9261953560a584a892835354a6b894106a222faa6bc3490696232aa6acbc5122a0d5c45c54cfa99e2fc2a69ca99059a2962a68cc6f059a2d62491c475188d23f649188fd1251533e1668b34a97b1c1c55953ffa7fe0e741cf88d2a7ff23a41cd8920a7af0b24112858512ea0e7c4de4d1b804a034a636c2c9167123f616588fc98bb317447d4c67a7ae0b541668b2698bb247c165891496ef0b7c68d4b51970a0b3466d496f96ca0b246234963a776258c51984f91189258648689091277141445b490792c224ec483490992de24224b0c961059a0b2462e496f92de0b54a67496196a20b545bb4909921225a249dc93b05962582616c9fb059226da5c4cb85059231a24ffc9ff059226ea4b7cc6705922e0a486c96f121a31b41648b88921b2434616496fa97a25ba464ca3913760b3446548b791924ffc45f82cb116d533e1668b52919327f446482c9137128ce4db8a33059a231aa43d4cf0592521c59654cf923a0e6c471490992120b2c49e54bd921a25029ccc6f5273217e2a5ccb75170a13ec5bc4b758a0a13f45ba54b3a28e339c26b54ab880201aaa51d1a503f20cb26e0c0151b814af637786f52579524e16f932aa8fb1c0c6355479872a30620a4c08f029151c614a80b0925706cc495546fa192186486352f98e260efa890c28104fa0cb276bc0ab297d393e30d910a99a740ac1b345858e1e0efa0a4c6e70e6605242c28627293d28ae9a48ca88b0b0524a4f81490b861bbc37a84790b0a183c2d0946f22420a8c6f58e650716528c8a384f119a10c560ba831482931b9c3998149024e503c94d91790dea33449b484ef09da10149498497144f0fb420d41498dce45e437a84790b0a289c7278cd102923994277823928e20a0a0a4c6fd0df61bd406680c7022e047c8a7936b042613b420281492525289e23c86e7047209ec3998a2a93cf3b5c4f38a27146528ae8bc85850ee21bd46688367170240ac0c285a1080a524c8d594b9228e052ca5e9293005237ac05849e78a0a13f4665451389f2144c51589e71b46261255fc4fb157e478c6694cd1a8f2334497c8a2729553346a3c947d19a252caa3cd47925f252ac27c89f7059626d297cc50509fa4be2a3cd47d296613eca3c54cd8b42102aa65d0e70c324392a64c2cb16cd531e2a6865aa98b531429554b9a5e252e4a5f4f639ec6187430c8f649ec73d8c30d8f6c8b1316245d98c17072a2a62a62c52909361572a61c0e700d551c603494710b420f6430791ab2472173481591750296451c9499383005206cc0585121822e047c89054c184520874111897ca243031c06686fd0df61bd41b3827b296e45341979121252552fe2e6829ea97b524c11c82e7270552ee11580cf024552e601182f49ccb07e473254b781ce060403554b3a96628e2a5ac01d002a09448a6806aa927524c14154b393fe0b2c4dd54b1859626c2a55ca33295627ea632ca9d0a663192a56c7a30f8d52ae16589b6a953286c2c5536ba6d24daa547c38f07360e74547540f83f2503aa53c9fb042e2a5aa51c36704f60cbaa4fc2a7024d153637786e70a9a1b3aa3ccb790596317a97cd47916e9480690085a1082d07361cd942125f20732a4bcc47188a11bc61e4eed843a3bb2a4ac539192d52462c98e08838b086c1cd942125f2071297dc21b07364beca10548d87360e3c5464a8b87360e3c52b45898b1229dc1c88ba88b130e6c1c78a8a8b0b16142c44acd959a5226165948787360e745324acd87360e7456654718dfa1bbc37d86e728e151fe2e58438a8fb336c63482cb170951e666582cb18b551de050809f0425323664688f0a8eb0b7c99b5471a43a098aa37c5a3050551b6205841890c319944304a1989f22862a34c98902ae2732983c1f7260d519e26b94598c861962766c3dd1d994e46966864503ee48628a0d141272151560cf81f49c8703ac0478e4283931a5429c819f0391514e2818c84977f14c45df544d868a2c8aa23c53918852b8e0a98ae2944f13e4513538d8a9e4e32a22d427082950ce11f817aa85b1f0c3e6542184360e6c1df47718b06161c30741c983921dc4907540f841204aa9f5c6ef0dea0ba49f5832ea81b0e5407e540b892a13b2a02c1f707954a262a09288a7e713a426484168b13162430753eb84020e329efc3fd09d12ed60368bb4a78f023c14153bf865e4ea68a3902a90c34e6c34b839910c21aea995cd1b07320674995539987fa4cca2fcc6090bf14dfe0c2937f26c53fbe7f784b11fc94e3624c8a86a6ff1934197537384960d847f5536987ba0f642745361830a0cbc815932f87ba19342c647df86ba4cbc12587dea6a7190c276534b8816019c19753418816105a99fc6430cb54cce24a84e8a663163498ec49520554c4e07b8212a61b0d2c4d452ff86922f128ccc4ef233213a295ec52b040213c2524c15514914ade0aa815314a94a2e34a819f25131aec942c7710391494e34b8378a4431414586521f8aa249da396c72d018148264a691f18a0a23028f1c15123c547be011801f01ed47a60c2832ea3c70e8477651cf8a0a22d235fc53f19ca0e8435f4aeb95d615c28e3c223043e23d258bc4fb162d46c604d8728a34f0ea433587af02f522161158884a33305fc254518982ea) (ReplayFast.packedGroup 6 0x1af694286bc96a303a497447bf99ca1efc9564b4f871e30ea566c1b129892afe6598ca4945f53844a849ff90ea2b341d094d293f32dfc47ec1ed06f521d65bc82d529a1072e47e88e483930e5c608414983921b9c91f8148839321d40e48149039617b415486ef0ea618042ff85fd0bc627e4a5f8b4f004a155c329858c93f31b9c1e581f7078e0d749c889ff2432009c1794149829227e455f88c093ff17b42ff85fd145e16324fcc9f913fe53825a7c1cb0bda1bbc15494c71dae190c29549ff93fe298e2828c44945f1b9c37786cf0ca61914981855693ff0b242828b6293f305244a88505129927ce1648a54937b05d4a06496386a22eb24accf8d020a3d3a49dc94307422452458c0bb071107260e486e70dea0f2c32f81f90cb2502c73041c9829222c44ac8c2d029221d430088b112b224ec6028b8916e631141a8821f0afe0b24a438cdf26ae297c5b587c90f9a140c0a887650f862dc40e48b7d0926258c084810b26a207124b1c5f1089a112c1f7841d25792566377814910ea180445885f112b21c344b189bd13fe27cc4be89c301ba11c46d18ce5251a278440b89f90fea06dc225841d145d28ce02b8246945f13e494889f693ff4c3416493d712ea26cc3e68471103e33924b1c5f1029221d430088b10a0a2566a608bc513fe298c5c68b6f02a20e84383853f12b2313c65b8ab31de20fbc4e884fb1702317a4acc53f0e0e0e840a88349039a042477848b19282255c49e896b118e2474471886f27fe22c42c24957918214144a8493b98d60b245c3490d8a8249ca47ed4d911ad23260a88175068a0b7c0ce940d23121b6ca2887a891631f240a887a5061122568a092ac90eb232443a81cb02921b9c47e890914660f2c0fc8b4f0dce0f2c0fc82a90b9a225445889e71d7a48bc9cc860e912b1bd416688950a062dc45ba84ef2732168430748fd90ea28bc28288c990ea072c0a486e70dea24344648b51079607e468d82a90b9a255a43ac2390396052437386f51d3624ec4848a3310ea0f2c0fb81f903f6140c4ac896309da13bc24b85a107fa101447e8029235617340584d5d87fa13c249dc6e702923a6c49d83cb03f2357437383cb03f2072c0a48ddc9d3705240e586e7121a0f2c0fc8d1b1bbb0aa42e688fc969f28cc2e186f51bba0b345a789e69bbb170c37a8b4f16e9346e2e181490dea23246ae8b5112af13ec6ee8d1b12ad37765a884fb2336255a6aec5c311fb1bd44b188fd1a3748bc3074c198a0a283247ed19b12c51dae3b588fc953b0e541cb8a9c937b26f41648a0093db0e741cb8c1883971b9c0e5923f13d9337e1648b74997f1d8441c4c0597620b245964b738e1e51f22bfc0dd01b62daa0e5c57f0396282a430c03901a515fe0e58aa70dce27b41e3835d10c205240e586010bfa46a42bf8b731782054437786e7042e37042ff86f504720a841e580d303ee07e4012838b13aa3014205940b2522140c6628cc118630e840e44c0589fa301437786f50a5a14a461893331aba325a618ccc90a72333a602c151042e1bd427e8c052666197a602cc051862524c6674c55874230da2bfc5ed0afe18ba5b9c1cb194107360a881cc93db27b40e58c4493db072c4f68a2185922d8a4b4c2a128c122bea238c4a90c305243738861247e2882430c1cb02921b9c4308b73079607e44b494df146650548c18c9f0a061bd41668b75112a297c5b884ed02a222ba4b4c6e7079607e451986f5123a25a443a88e302a2140c4ac94152306258c27688af89de12542d083fd115e11f474d4b4fa45e466c3074a15969e285462a4b8b8442085c46b4b79a9a20b245c54b73829228860e58908942b0b245b949ed8292072c4a64939842e0544a494905920a24e24adc0a1071524164ad82cb120927662e185ee90c32d444b541cb8396285430089ed10c211c44c1c505140521863738b79078e1b9c5bc923f142a17fc2fe81cb0e1a15840a486ef0be21bd41ae82a7054218bc1e5857f03ee07e41c5850509fe144c9b484ed26b6163424a89d9144227944308982952b14c454a4c6d96b22c9c1cb8b3e96f3072c28289ed157f27c416489b08aff08e468d857e947706ac1c44a1593da2854517ca0d059a26c250ac505039527b60a491f1039522be2e1858c910f211435b476ba99e0b54636457f8bfa378c2f686ef0dce08e436780d313aa028466f41cb8166052437786e70afe232c4648887137627fc300923f16f228540e58a3b0bda1d4c1e383cb14fe07e46e082810dea32fc90041cb8dce48fc4c58bc50dde1c1c1d08da319ca27b440b88190fea1dac1e383cb25a2072c1ae81f7083a4aac517457f8dce538c2bf923f29c115fe37394e50afe22bc55f8331078d337e32986430a56155a457c6e7079607e437a84fb0a0222bc9b48cbf89da190c4ea48af915e32fc32989d4957f538c2bf860116f253943738abf181f0d741e34b7988e231f255fc0b31556088c5e285610dde1b9c37a815123c6303c0ba940d18762afc1e581f703f237741c4457fa9ca538c05983b502921bd42bf86e7079607e437a84fb12ae48bc8cd84ed0c1e1dc49118acb898a196a4abc9e7059a2de22bfc223178a537466f8acb0742478c2bf895703f2466c4f354e5a9c65386a708c4894c72a6c1648a62a9c705244a854e185922d9a5c6cb8d059231c2a6fcb2d059a))))) (q (q (q (ReplayFast.packedGroup 6 0x6d60da951e88bf19c438f868e88bb161c32e445b9022150a216c72707e50f6ea8e83db2a4a54a21eec22f07890f6e236952907b6190c1ee83fd2a2d10260a88bd487bb11b422d845f2a5e54a21edc46d2a52116c1ed855f08110f6e1ee83db07b2544a204c5f90812546ca88858d085a45cc107845d0dfd116e22f952908b6158c2b0846d2a5a330222fd4ef2a5211b422f83fd263d117ea94845b0ac2478c101845f0a421bb4a9a8526a3c711b4a94845b0ac20ff423491e32a6b124c642444186be1102a99d5110b1a10b4294553183f634eaa96c4c52a5954be28d952caa5315842b28c8e9ddf06dc356838888c33bbc25c8eb088b715942b0845b191d07361a481cc88b7116c10484612a52158c2b08cd72a5719c48cd552988b60824256867f2582466a2d7c41527561062230c45b08c21484a94846d08ba118c21686790b5d216e42d8688aa531184236845b0a42546422ec6ed09ca1172290c20f0412157c23686ff07fa13c4290846288c3116c10486f508c213ba22dc46d08b654a4a9586432a5b0ff4a8c552b8dea12b41fe9198aa5311b4a94445b88da116ca94c3fd08d1549e92a86430c7e082c27645af87b64ff222dc46d08b6190c37a93690bf1116e37a951909da116c2d7552588da514637386e528a110262c184092a35548e9008166aa4315942b083fd191d547e0d880288027005c009551d8ace158463c443389264a149ae84eb0dda19e4100914f0b1a10cc295551b8bf2118c234842d0412534c2c645af840208242d7852a88bb080c22e852aaa3313ac27482090dea11a2953d2a7077d545e23184650dea545610484f0a63f118c23286ef263d4a560db9294aa274af423155118d4a1aa42c6550f8c0245caa64d4c9194954360758468aa174f441fa5509815a10ea268c01709a1541e02280a501a55416021823a8007159c2b18002aa0708042764cad8ace15942b08cac8b8300d491687eb07c910ae2b38563013a17042154cb18ace158c2b2856119920ff4658550185563722a7fc011017118ae300871d0c551096403883480071f8c39387ed0fa6109400183e4a45b159c2b1922ca44f131c91354fd8e4e0fd2a7dc5650ac20644259850929e61ff440154f9a7a253ca211c5670ac616f421154f7805e013c6ef4db98ace15946dc54f5900e1422916c09b08490f8e01b84b907c648b4a79c5630aca04cc24554f1828200a2a77c5630ac2325aa76c05107e953ae38d83c6850f0dbc1568286885316f421454e9805a01ea9fdc59d009e1f4c9fd915b1151539e29f839f1a8953963888570a29308a48a454e3845e390aa70c64f0bf1537e1d886730dfd537633086f5063608f415f54d98bd21632a6ac603149d50fe057943ea22f445c13154d38cf213baa68c64905e1533e07682bca98f085c10c88c0a4ab190431f86fe979b467c35585d307152f2e0b08163246d2f260719254890315ac2b4856d17962f342408bc8a98b19bc336858ca983180ca53c5ed2729521e2f5858c8c4717d42398622a8fb0a8c9915381844a4e02a29c67128a30ff48cd820908d1511e1128077059e4e069c08110a8730b545c4469d8d421a7437686552332100c8d74c67885e11aa57ec3fd268d2b6626483ec942b19c42774081894214aa03fc081000201fa475c8eb15b223dc1648afc920b28544824c5d8b4a1bfa569c28123c123be6338c5c91d723bc16a82cb11d523be56982cd11dd0176014923700ba0afaa06c2251431129625284d6a81708941e044a38c86128a9cbc473272d426e84d907909723f1a8aac39d0e1245549ab53d78b9e10d247ec7c90f8a1eac3db88fd06314e469d49174a71b4464832537f8dde1b8c31652d1a5964b443e18792a26b001c02f4a4f8e3a18ca522c0510c32163c13b9134947b28f452782cb14894dcea1c8de50ab9496e0df81c31f7133561ec925a958b335466e853915894cce590853914994c36133827520252e660178b98a607164c6dd4def8b9a37ba65bc1db196d2dce3868b729717087c5c552e98cea502a955c67326e546261a29188a52f19f49bf52858cea4cca939c5fb252d487e352938ca4031a8490f4feb8cfa3faa764c5a91d91378e2e58de287af0f5c900525d85a20b2c56a525b8b42163260ccc191949337e66f923da4b648f4624525b86aa0d644f84c199832327a91ec353141d48be5238af107222bda58fc5cb08692c5658f8b1509fa2682911c2c316c91d9e3b383bca3c71bbc37a84f123570804293481190221f5a23dc47b024d450607481229f1b168c12e4f4f93e23bc627d8c40962f1c4492e86229347268c4cb82cb131d269658b89a509f2267258bc505162d214e4298b889daf13dc58a4dfd8e2237f42b84def8b4637ba75ecf3520b609c47fb4e9b93322bdc19e8aec9bcf2bdc28c8b088c1f168422a860e943349b4429c8531431109e04e84269bbb48f4a214da3990e32142378c7299770ab465d4d1b960a13ec4cc4cdf93322c341ab8af6997709c46f34cb78082131c9254cb383223f1262fc2c7135d313e388925a980b1934a6a4b7996f230123fbc7f725a130b62998c82971b2e346504c05a982529a5c6d45314152e2638983c294331c4c31144f5997613d450c8a1c96fb07e4104812487af0f641eb841696f35304110821b13112dc6147935496d71a540cf85390a2d) (ReplayFast.packedGroup 6 0x553e49b954f15ed55ae8f49569829640aaab3c1fb0dce0af2aaac5e3057527764ee9555067a0cdc5d95565892e558e0bf9534aac3190c254555f814e02a42ea50f98c9e1632756d0f90c3a3ab287cd0f90c364412aaec4751dc537de38f8df6aab7023c932555994020e5c4f055578d1e1c5c32e5555939e0ccc4fe54cb921230d645b84fb120d301e5f28cdb180e33744fc8c3496770cdc59d4c1b859e2b9a5f8c6930bc52a765d68a9d14d20e8460d4b15a232532a4d2c9a516292e765849221133127765ce89dd06922fc24b7c96f129d554e1f0859d28b555462d28671081527d615685bf13ea002c1455525aa4a22daa8dc71f078d4cc62be82e4959b2b342ad4b558b0e546a49fc3d908064cc242cc859127e2d52aa7c2d3188d553616782c31205552e0fd82be927f0b14161893e96ab242c1678b54aa9300dc1f25547806a55162c8859d1bb1473e8e788f489a3032426855438c060522aa0c2ab1d9154fe37286f50c6554f630094ccaa7719c4347553981d20afaa9bc1671f8954d633884ecaa5f087429985708a2f202c0f785168c431adc4248620a3d319f48f445dd8bba32e2a00d4012791543623c950caa370a4c43854578b3a515a59ccb392471512ea2593b4a7cf13149f3516fa2de16ca522c02d1489542ea1f9257086d53d6a7a87e488a702a42298436a9e3143ca1f5483855a0902a32c05109b6542c24554558e4e50c2a1ec43f28614f9e32193e58a3612a28b5c24b057d188e06e821b074a159ca1c94830f9a51543e5884d0f9a1f0c3aa82d50e26089431185f501ba163c225810f0b7a02d42f2916b08514f3629e8518a4d749ac0864853867a0b2c429539789aa059a97ec1e114fe0772540c4cf245129a65348a8f153a2a02969c2ad1b51497628d8ce0a4b7013c0828e08a4470b7c8524db38ad64b4a094d2ad033a1efc3de846d0ede04a40598db293270b542398a188cd3199c33489929fdf0a141bc4ef7833a0dda76fc7190c593b3e0d8849b0a493b0626783ec9d5f4ce41c486a70cb907a6813904506de4132089c03b29e1043608681e902253aa61d481750eed3a9e50580e181c2280a74fc709033e14e497e4e8781ba4e5a73cc6d706f5396e39083c69c971a8c3a9425b8b22096a71ec71f247d38a62c1865c93f30e5c4fc44418e3e110270bc2d3047e036c2fb88650ea204426fbc35f0ce61a3a6edcddb178a0d645704ddb869a0d445864883910600a26c8cd9125fe283a6c8c34b06ae27126a8c9f117da0cdc5d64d139a262bdc5a682c7188d344e92e922316151a6634c8a05190213f46444b39a0564512599cb811d923faa420c34b073a0c123cbc71d06c21a3a3a3c67306551ca697381dc85af275431642418e52091205ed3d91c7a385c05e8e2916663abc1d786fd0dd60ec41d98ea90c5a18645a38b3905be2cba05ece170542354412080bd020a344c73c93d91c7a396c6c840bd9cf2090415093d91c7a36448e582a1048235449ec8e3d1b22376c16b80bd1cb633a216bc8410482385c3a2874722b61e5c7438e4b05ad36466a881fd040a0ecc6c881dd05fa3a9a420ce17012609ac7544241854235446ed8e17048204146898e7927b238f46fb88410e9a3a5c72d8d909d2f00cc0de80c09bef2ccc75783b3075e4f4c74b85bd1c2e4f347544241a7b238f46fb8e9f1cf2090472dcb331d5e385c37e86eb075a472c1408ea90c5a396c30c83b705f22eca120ce7907660ebc9e98e9716663abc1508d511bb616f41e98e17012608cc0fe820507620eb46c881dd006604c40de943d0e8a1d3c3928843048217841658a7a9d3f2ccc757858f1d5137de1d983af27a63a5c5998eaf054235446ed83d3012608cc6898ce9009e50f43a291670e4a10a409c81310a1e3a7c6708d90966739e470b82a3054e37dc7148b3327cd3a9e0de8a549667354404983af03fa08141d883b306de0a1c5998789061a458c72d8e87239636440ee81bd14ad3a1e04982811a2636a47544b91861a2e42725c3b71cb538a604982ad1bed38063be8d97807605a26b3cfef097e12cc87f4d27844208944634c758b7e1792243d25b1ede07047c044219542322c29f8c8480af015c02f8e290c3a1bec374846d0c66336437881ff040e10841508e8707160f2c0f085888843015c02f8e290c3a1bec374846d0c6608440ff8d670252365a11ad2d91b99015e76f8d271d4e017c2c883b9006e0f943eb883f0fba1d3c3e984211d9e015c6b382a11c02027411a40579a4e3a9c02f8591077200dc1f287d30fba1d3c3eb883f08423b3c04d91351a4e3a9c1dc80371c960f3c1198725090e015c76042359a4e3a9c1dc80371c960f3c11a8725090e546c76044219002349c75383b9006e017c2c88a31084251947008d671dee31d49f2917d059a38a2a96c23501321c92a92c3370ed5547e69b807c9a4f07fc10384131a4e0ee466c81912a3e359c0ef897f037a3a1a522c1051489547e1dc84131a4e017c2068ec10df61ba42b6951f08fa0a9c316551f805e03e47148a45054e3bdaa8dc05722694c6e98d884e9dcf136c9da4e4b826604c472594991dcd545e02280d2aa2706c40a649f986720b7c34b89f90f420c0a9a2c7210c5927e63d387b713f146960fc91a4a63f19c427451e38ca216325eac3b30c161bfa408c22b019e078a290c22f2689)) (q (ReplayFast.packedGroup 6 0x4dbe2988b60960f4dbc6544535961e14c4583452f8a5e325c6518535190932768e18a070a023202297d5db0a7614bc64e55db991614c464155d984fe54e2aebc5692bab574c6518c970a722a9aae9d5cd155a14c455255d18caa3982a47d48f09f6573e508853114115736299853f1939572e5df8bc6985b572c29e8c2cab972a942978aa095170b2c54555c98f06571e3a08dde81bf013c02880dea7ab01449ea4335866a49ccae2c7c30f5919b6337866d0dea53649ca46bb8a821aeaadfd20726794d4611181510a7e4d449a653d589b60644099850910061c9c3fe93d497c756fc0bf84ea977f2efc5e0462594ea14e45f145db8f96213438285f708ea539c9a785db0c494ee68ad88311a5a0c2c9dc55c38c0211dc31952a1844e043a340c49309d5176e2ed82cd0bee089c06d87110ac20eac3e687c5103e1d548d985710222043c8ed82b30d6600b413880990b3a20a434092a089431a942508a869447126c0b084d680cf019c5114dc59b8a10ec2e786ce81e703cc01455c181a203248a7500d8c86403490c51d788ea089c8eb55bf89d22e0433a82f2ab7b0004006815c891f04cc24755bb8a82328a73fce7f0b3d4ed632184c9242d43e601893b500a21fa43938743105e01f428193b28b6f1874085807f0e8620e42dac5b70ae616d26efc02f1bbd31762d08c5c8037006c87c54878036521a547c01b151d4cf600d933c96ab006c5aa41138036044a8f1c01b23c554ce00d9532aa23006ca884433803610ca16bc01b05ad06d600d81b48e53006c394528380364a0a02ec01b00b92f2e00d8bcaa5cf006c973469d80361a72a62c01b29894a6600d9298a9c3006ca7054d980365362978c01b25e124ae00d892aa5db006c976539980364e62a5ac01b296917e600d85f8972b006c5ca538f80364e3a994c01b26514e0e00d93829b9f006c6e752078036481a984c01b26114a4e00d929293ab006c4ea4871803621c2030c01b00c1474600d91d0a393006c8e441e78036079a8d7c01b235d453600d914c95ff006c57f514f8036453a89ec01b227900a600d80288b1b006c2c654cf872e465273cc7c90f8a1eac3db8e78963f178ca858b1f299d56e63bd8bc4ab6f14ec35d55b58ce25172accc2052b3156a638495a8804317dc0104289876a0a2274fc39f1d3d4fee13693faaa4f15aca93516b8c0645aa693c2291a4d50e61129438810306c40404da187b63682710c3db1c413a761ed8e9c9a3f0f6c68f4ee187b63b8276ec3db1db9391e1ed8e469cd30f6c7344d5f87b6357a76cc3db1db13ae61ed8eb8a46f006c91b45138e1a144a575c21d15d523261ca88c8a51714e4945490d842e24320e6c221039952a633b94a88d7f1c1c35f51a78aca469a2c5c6770b1552ae07994aa9ce70cf47394edba4ae3b6aad9d067096a417aad8c0eb22e51ebe3d793669b871c446e151b5a4ce46d415955af871e0ccc91155ad86c6546a971c22d25c54bce37392f2ab5703749c0525f86aa16b492f479f844a1e7aad4c3932815511e1a99446a34b0ca419386e52349561e10f8077032d39e673c8318a1970e140fb9587070d3f3e7e784b109663f327e7cfcf097e432aad3c15302aa29b25f8cbf11bfd569655f8ca0ab47076c0529286868315e41a055a18c4e18a492a51df806e477aacfc66f0b55477e8ef83e6a46b0e745564873806221ca475c4872469216642c88eaa8a314ac29286a10ab91fc6a2887f097b32f641ce839b15752f665ec839f14dd21be43783bca4bf1c4c92f559d803619446e74dc3844e11d46e1543386c653aa9b4c71d24851d4640a875110c945768ae91e4a28319cc1964e05806238124c9d20d07ba034a456c55309ad229e11580cf2281228e14282dd24a5221e1ab8f1c9107221c40c4335866a50ca3cfc5f51325009e31e879e804b1c249c040218e260b2c312401bab3a228c0138021004a006c4419369114e1414456559d804e0084012801b114e13ec4414e1780ee385aacdc7090d6d566610386feab2f19cc1945595a2b6167a3cfc13906de0b943cf91e4ab2706ac1c244918aca158c2484a698e3e1cca144ca69051105e60bc847523411e5e3398796ab23164c427558fa3020f9aac6c5930bc245844274e059c0a01f2519c5111a71167e2cf8a3282530e64094558ba41a48fc38f8368888b087c03b84448eeb05d41d487752699454e8a991d4ab13449c15f5371845a4dc2ac3c6e30795561634b9278ab071c84921528fa51e3392a02c71b280a4862ac0c20103f207829b4c67126d11dfe07a877ea23b447491f416d89c2451c0a3816c879b0d7c339832b03f20f32547c58305ad29a61cf8a68851329a45478288aaff25341678c44aaf31504553489587322252aa6d54d169a0b1449b5471aaf223c2521c1b328e129065218a5313f22902abec21d0a662baa93cc53f043a49e29fecadf15ce0b2c56843d987b2100c9fe9534aaf7140447a45c38b86171437f557995ee0b2456a55778a762c3a989d477262555d656f88ed05922b42ab9c5051331552eaa583caaa9f100c9b0c67d26c13186630954f129e0b3c5854c61aa9e0b4416a88f09837318460d55718c86197260dcbb31836247a630cc61122a0b4c56f4c6185a20b544764a0198d6280427d8c60aadf1c5c347556d871e308a66dc4fd19b55556349947f2aa9) (q (ReplayFast.packedGroup 6 0x13b40bf81688fa33b246e4836122e902ae055820c8f43086c1a48ef48efb08b4920477b887210dc2e785268ef3083497382e48dff1334ab846fb86c6396a033c1b707160e242f1932f2529001e00380668def001c62e46f1800e5682374c00729a1192600393128b87001c2e14635800e2f522b6c0071c0115ae00388a48ad3001ca3b4515800e495227ac007222d13ce00394de82d7001c0b54485800e284a240c0070c9105160038144883f001c98443f1800e46fa1e9c00710d50ee6003921c80c3001c0304303800e4742172c0070c69084e003877c8423001c37f420d800e084a103c9fb09e627da0ffc1ff040e2c4c27d8b10840f140476b41ff9336267427989a0834b001c0e78634831b0e7c8a440df8a022f72003c007101a081c37486f70fa21a3c5e2405f8c7a0b9202bc19f2af9003e4e684f31391001e02f81a500ae34cc0078207000e0ee466c818d03fe133c72f8cf11a2e3a8c0c98c6304de037ca8f41ff801e0ee40c681a500ae07fc6bc8e5e83ff003c1dc818d03fe069402b8d33041a48a4751420d800e09c41dc818f01be00bc03e873f0eba081c63141ff801e0ee40c681a511ca015a0c6c007034a015c69981ff031a1644138820c83ff001c0d280571a6612b40c680df10da09c48e2418d806e081c6868d231b3632fc631400f840e15ac0c6826500be0ee41f881ff006e164400784ad0ef61452007c1a500ae34cc0c68265077209ec00781ff0606017c2c88037079e08cc1f882110df60afc103856b0ad20f4c69184b909022f4c5e88b2b090a0ab467d8a311a3a107c3bc43d38b2200dca4c430387be523a0ffc1a500ae35e40ff409d82660f4c119809d290507fe0c68e1b04221bec13d82bf001e017c10386e903fe0a9c31688e9165e0ab41508dfa83ff386c68b8211040e07fc0918d55020a245a0c6c05f077233648f084f50b2233c40c6830307cd13d602f82071a2e06444c8827122690c0e98891e10ad615b418188a1001d0c0e10387d100be0fc46b6920a8483160c32d420d80be037c1f8856b0772377c27a916e840f069402b8d33041a27940d28057040e39244068d0700be44d41208d791c810b0630c8588848309c41f88cd913ca361c0178591097221b46ea8e0c840f083440686f1040e09041c581a500ae2a041dc820d034a015c37d82110dd215ac322913509c20eec1788019058208ec132835d06c219643668d4b291d0906120820d19b21ba40ff82070542077402f83b907e219144069135060609941e587a11a8233b46b1802f266a35542c884b91baa21b23d0c211041a07fc40682a102460ee402f8a31034a015c3d08d231a3a026c74b874f0fba23942c88dbe91cb35e468b47a1a26a08f410886fb057e017c1dc8a3101be23943d08e1e91cb0ee40de86fb0dd2041446888d705960a8c31688e48f43026c1e980330466389409987250e8a3a5a181c233047a0ee402f8a310df6084437481ff23c208ec678801905460bcc31683cb02460afc18588591a0638946a08e1f01be34b41ea81332361090666c8e831b1e0f540998d8d0542353c5188e810136083466c8d8f101a344401789e514e60c0c3d087a70df60844374856b03fe017c89a83f101be09c411982410e620aac3c188a9266e0a8c3168e150796048c4834d8d8c8a08340d280570df61bc410886e90ad6081c1c584e107760bc400c82c104760d741b08e150cb21b346a5c62d19a1083653989e51c6e191437b820d226a08f4196913105e2363402f86fb0de21ba40ff82071cb20e2c15182a11cee352c9208e110c5a06f430c8aa893cb279417e83b893cb0b7453981a500ae1bc410383b91cb20e24699880d1d063444017805f226a0fc4138804f1b2212cc03e87390e86456c3ee88a910da0b7c73e84cf13c952661f88dd51731523e02f8d031c36013c2c88b99238b47146ef5335834a35e402b48c5918e231427c88caa26f005499a4a73a26a0cc437b820d047a0cb437481ff0d1e44da312c6250a7e14c45394d9580ee02fa678cd95006e00c46784d959b2a00bc68b53fb83262bba9e8c4db11c64f449d8526f866e2fba8c2c03b02c93ace03e8d379a6e056a525c531149523a675986191c35238e26d918491c323a4470853111c536460c88d109adb09ac1388d0289474fec65c41a5834a128c2b595d11939128e0d28569291d069693784a3188a2f046b68c21071e06942b48c970a5a07fc103856d03c63a0c8dc8d90a4df575c2518c45178235b4610838f034a15a464b852d0de21ba42b68e830d9e1444a318e809adb128c62281a5178215a464b82071ada575c5539211073628c47418d918a223a026b6cd6d16c6128c62281a50ad2325c29681ff040e15b440881e3129a46e41648d911c4935b6378820716e20a3c90895d6834b069462284a38dd207fc1e541a5a93257846108bc10ad6323c1d295df071e128c65086630e1e06943e283bf0abf088450541a58ad2325c0d2869b0ada31e4108855f0f6e20a41be85f50bf60a1464f925916c5128ea4c95e118422f042b585691ada328c32a84a29adb0e3c1d28569192e069434d856d18f215ac64786fb0abe282c0bb822126ae1f343e281f51ada1edc9378b62abc31bc41038388abbf083437b8331065657765fe8333178136462888e1e92c73644624896313e1576e4a985311295) (ReplayFast.packedGroup 6 0x1a96239926081031a94040561d811a021c01443b9847a0ee2289c5050a251dd610b877487b30f6450a462388e6188a310c7050c414c6e018931aaa9f16fcac64eaf83563aba429c5f710a5503616a940c8fe311dc3f8475185921d424c1d54f17011cae138872a92af255c238898318f9586e49b8ea31889586657b899906922b82aa6d4d913aa16aa563cac7157a13f44c45471aa9a51c2176c1af05d957ae6428c7308e2251a54ec0c900510a261448a9c8f7f1efc58451878c8a57aa19dd187067530c610b8c30ac234524500546ba8d658441ce839f14e9585e625853f152158568a6832aac2714ac29484c30ab9446e023911aac232ec41d08a96a8d72b24635839b17cd45e662c83a1152544ee7ab906904ee43b251bc52b09862c4a4f4c34b2275023e047917893b7276c4e6447ba8d6283a047c2a7011e11ea4edca3513d2276c51b55dd8cda51727cad5dd1f290bb6176838a9d9b1014766560f828e0832b06d5e70ba91efe3df8b0e867727c419d89d6ac17191432e56098bd2340a23dc47b054e45e2769d0c7209a09dc7a6447ba4ca11ea16cc04f0b3a0b6275eced31d794c369868ff904de41aa3f9d6090fe62ec41ca8c148fe71fcc1cd8ba6ac132a5c3f98a88ac0f0884953c39d254d58165d889cd17ce2e9c1108393254d580e51b89fb13d21a5c953c709254d5276384949d10a958065c38b37170a2cb44fc8b44a8f351e45e242ed852e0bb41c455ffa29e13b2afec2a123ce19729e0c9d5278157ee11189f09c2b17b470a55f9955632a47718c24abef135c0a284a4abeb108429d853d1559220e38388830ae157ce338956e9c2b1c64547ce1527122a3c1e9801aabe3275410852ff86ae4bfa090c121023208326d9cdb3042157be38e8a8eabdb1c6436755eb8c860532af4d4c50d820842af3c0ad086d032e06280cb00514cbe0d6932eabcb0fbc93955e387fe54caaf0c34706aa2f12aefc6ef0d9d4cbe102959903564cbaaebc23d04ba0ee604983b8aba7194c4ea55a1a3d23b249b152a58e121ae49529356aafb1324a9a557b836a1492ab4c20101624532595c38b035e2cac1c3554b87624534014820d028e0cbaa8fc1b52a11544e7a78c4495f32be457d4b199632269c27d8b20985b573c5054537985a325c6428537154d33760bf8cdc9daf19e476b54dfa0563982a69c9990a0a2c22a20c3af0419267e4b989a7132e3a7c4cf4c89a8823222686c2711a1953465c08e60a93306444c6548f880a00a2a41d06b1e6e09c47fc5477a9a6098a4edc9f913b551ae50889e313f2275aa2dc5910b1e41eaa28d3831bad513e4f88c4909fa3102047c08f08f551365e2913d938a36962828bc0996732cc7a049f793ee369208dc11b227950f60c981951e19502672c832a8c2b18542f34d3b9cb20cba604c337181133ee1a2835117352cee1168d3a867333ec19c835116750ce619c89baa78317542c64cdd892e13aa57cc99709f62be25bac9b716ea2e12381c70d0e06337289ec115042644f295bd2b712ea055c4d453bb814a11aa9c8d56922e94d9e3769366952b14fc54a4339867226aa9b3c5d51cb14cd68a7820c9d971ab4765532f8b861aba989c6f10cb94c262fe91e2a58355ec45a4c3182a230c2958d23b04c549be0fe820f024549569c89238958b145432c4569aba62b120dcd21d0ad206e2911c22b03bd13d61dc84f4a43b047c08b820ca3a33964108405d803a01728e2c999148e054457051c1993a32128dfc3651d2946c638b84f2a2df264475b8ae4a26b0ad419751178c060ecc38e94c504211efe52387bf15e109861dc826097c7463c5f15081829a00a27cacbb124de27ea7aac5c50d4e163202ec01500b936ce6d986790b193bd629f8a6c98a327341a28b9a840f081c6284ed7880616aa751c4711879314662891c118a5081e103850109ee316a741c9f114c7298c6244e8192a2230449b8e73124939f65e289d326ce2e8273bc417083611dc91c4e5f844622fa4fbc9f7068a2fb272cc67b0cee1632462d3bb11893926a888e41836a14a271bc60b0c0e478a2e7c5cf04213896345868d042117262e4858c9c3f053491b4e1b84ee345a70ac6eb0dfa18b2708cd0f1be632ec7444e0d92560e2a700c3c5078e07ec9644dfb9d2a4e526ecc281083537566f58de49b7f3e5408481051ea936466e484169b1f51442ab4d8da29a083202ec01f00b9361e38a81cc9af3080c0fd81e09adb495c23e4d63a87a178a6aac13f1655353e2cd8d1685db0bb42c64d418e36552a699c6c70a29348e235847c9a3b14542c64d178b223762688c59128b636ea686c04f0b3a5022683c3b904c5340ea62945c923304fc01448dd899255c2461c8c311ba22e40ab88b291bb054c0aa88d29187230c48c815111b933ee5e2944d13510a76173829d005133c60da852699db08140fe81de99b302c40144cbfaa22148a631c6e5289d06c60d89513233a08246e74c5d858a0b3c5934bd5a0b206fc7bf4bd3829a0e2c1784bd1a29e13aa1e8c3d107aa4202595c48105e52c4ea8885289623451c93a946a94e705349c14a318366284e0d7802893ef0cf41ab8c008fef1fdc67249e582fa05324e4c33724450a6e14d81b32561267625d85089337014413c818f005e01f2483c2770b3a3752474c1cf041923962778a152581229626993c090d7)))) (q (q (ReplayFast.packedGroup 6 0x59de5e38a6d07322e923b8d67705e21dc4374567787162cac10187712ced45ee2f5938f2cc5167e8bd859ead07194c36086f7290d2a265648397151130be1d08395185d542637686f50df236ca2e3c5c72a115106a2082f296af1bdc2c64381815e0e0414f45e1964e2d5c1a889ae87cb0f942f0568195422eec6458c83251a3212b3fd5110a5524ee82e893b209d55de5849577160555e6a42807ea42b013c2ce92149ea73d6478f95471ea555a6afa9579194535366878e13020a3532a98d04d1e9a04147c54f939ea604147c94dbf9b7e04240858f0497233e0483281071e6d27a617c8b90815731244f48bac814f029c055456b827e15aaa09c08f28e14ffe2f182a8a777312c601833d14214a1e04f93ba9e633cac1568f309d3702bc74d5161855a1caa813c1db250d24ee79a954f204d235e9ff893b11ad376e01a941298d316fca0943e5a2c20f925c4c2092ad12686a9889a1171227ea4d0c351069231a21a7cddb134227141a78a0ea7af4d54a3093d6ac134844a3095e6aa632f145d8835713992e261a58a34949705840e780070051269624d8a8686830f941a08d16868b14fc5254343971258245c489a505060d142f483431cb2396c42e49a597120a0c20d8ebd0c52189c4d28ed72a4e53625c4c2831711528e50595cf0a312e366448b8d0a0213fc5074e77988a14144f84b89a946105c7648e7724861c645c495b50175485690a85b0868b2694a988344a9474e241a1945d173948f6329858c8687517475e923d1d7a1c84a518342acfb03440649298931f263c45a499795c22bc45238b0f1dc62c224c7c9970592263ab3dc161265159e6301933ca87b2f148fec4ff0a0627325cfd43d173d0d0e6ed834323fa275ab3bd60f05e547e6202806a92b347e44ac9054aceb39641964b89971239daa98cfeb0bce54c442e516f9cb20ca2868c5910b2643425c4c41722ea4512599c22117110d164d2916f16660d1290dc53126f2475c40b81ef1016486ab39c59d0bb92bf623c8afcace301bc3924065a056451427484eb0b4e0192b37c147071545e6b0782f498b30bcc8c7956298a74e148c78eee98770e541d08c3a986717e42314c2b956a314c1c88c2a839307246254c2f93de30dc27d8c3298272e9c1c98be697b30e3c1ce8c26975f2f648bc8bae950b30bc5428c590732304ab36cc15072e31aab35c4db1cfd30be542839f072230ba239c93708e630f2b34cc3f19160e745dd566782ae05544bf5235a46a2eb4536839f178d2aee460894d09f625220d9c023036608322d0d62b0b422aea91ad23518960e845485235873648d2b32d32f03b958361fe960d127d598e36386c123a156de10095b6aca7594c82d4acd959a135ab30c1b50a55597e338931f2ade2372b2ed5110a4d596e30b90a0acb3185c8395367854249a28ffc6f526cd0d168ff8aec86872f141a18bc515b60d144c855a585420ae2923d5a52ca926e601b9246934f296c1638aa89347268c4d389b9058627f2b2bc0292c1f050cb0756538c2e41729feced7235d47262ff85aa98bf084c0b44b2f8d820ee48e449a785a2317a4d0cddb133124be4d0892f12e5257e59793fc86b317448f1434386b20d0a497c991132a3b8c4d348df925e237c4b28ee312bd246e48e88b909f6246a1a3c3472ca55956afc8ca083670cbc0d984e0ac97170cb2553e58e3e0f2a5cbcb970b0e4f92b29c9c506a62eb2b28d12f0c8a51060a3814328820bc2252c55b09494a2e2e5843a97172e2c945564f96320e7457c564d897612fc7e24fc3897e12c47e14b2f965e0b441638b26868f0d341a389f0ac9719542f7562d8cba173e3b885148b97172c2e7547f8b9618248f151b7a36e58b2410d47f1041592601f8ec09f073e0c01b80351edd591e9f885eea36f46dc4a7847118f5561e5dc8bc308de2f025d9c22b24812cbe5d982c3165d117622e85ee96bf2d7c27d8b62a30b05048c24ae7ab0e2b9c47682cd15a1561eac382c505a62cbaac3c91f058e23ea27bc19f0ee9037e27b80de9a37346c5844a998eca561a2e8c5d10b9a38924dfca991f750d0e1a189bea517054494556459182283423a8a0aac870ec433985c2ac83252427d88c0ac3f2f0c48b847517815556346961ea3a30ec48e84e9baaaa3a6a88eceef280a44742ad562b8c9e521a410c82104212a662599074947b2a64b1582d11479589e1499626ac5b253463c8473193d138e27193d29d3750fc77793d2953358b454c44e39dde138a24cc499197d12e68278fb70972415a19dc33b1d3558fe642894708ea321aaf4cc9f05a2311255dc7172bd12a4e14a8028950b2a1455d8393152558f6800907f208e4f44848563b83fa0772b1cc59d1ba158de2fc8468ac6b481c15f4f839f0600cc7dd5633961623c423a8b08ac630b141698b64ac5f2aa454f846f154d58b651e82c314c158ae51e82c714b158a655485ad1555589e12b858cac4b396494c56239552329c1cf8c46ac43161c2f751c1a382327464784f7141545b65368ba5178e0e64b10478f8b221e3a69cc79d22da34e23c7c78f07cd58865368bc124f22f1ab0fc68b0b86478a33bd2990cee19eca6c9388ab6f07e40ee45b784ee16da35dc3a10d75176e16a85daa6131c1cadb48538442214a930c5ff26114036262900c9447153c51147038e161c0a14dc0ed0535) (ReplayFast.packedGroup 6 0x194c36086c72cd95736b52828885b309a416c41a5840a0692483c031120d4f5625993d493eb09ac4fa5495ab9a52529ebc5e327ad58262f196088cf319e4b6143818ba60e024d2c54f13492ece0678bb282f31c440bc41b9823e06e29a8c3a126a128dea888a3685b3186416c40678d5a019a0d2c1f703494fee25f93fa9b8b02946e256078692581a952c39d2549386e0188e1aa5834b0447948b58a0222d2450c8a105055bc65f9841aaceb2e24b3a56ef9eaa4d52ab3c3c72ace0f12b76d2e703c55bae0d496e982c60584014566f85e659bc17856e786723034166891092c3258482a432b97120caa3cfd22f15ee2c04585879f11e109fe13f841aadcb248c49b56e385e60bc40a39210adc3092c7f55237a46e481c15e4061847a024c03056cbad962f12a2ad4550fa55b7e5e38bad2dbb0e4c5d256db99be51f44e855098dca5422b6cc04702d12f7e01a8bde8f232e7c4d489cf0f2222e22a0c54108415b5eaff8e60adab0f1c37383c503f60a8c15e45c7a8c2171c90854ab810e09440c094aaada739642c685f904a60ffc2d556d19eaa0e2a429d61f10a536feaff914f1b7d5b3e17982ed05e105ae023816aad9b094c19656cb8bc20d5c4d456c994d60d5c4bb56c79786245c16a8bacad8b13b47305495a92a328ab61c40309d1511ea0a8164a7fb4ff47304853938a2e4c5d68b2910a62f0a239c473188d22be4578a9095331c4c1e194470f9207cc54c446387fe182423141a9835202c2b5fc3b10642170ab5ec95318960b5465356b384e23e9ab4ec023029a126c21d5697a23e00a2b42c40d17015a0e16a8a909877093461d566b849a4ca2435c67510d5592ea6f83669a4710346915585acd64242a68d32904c550be00c94290b0650baa5cd4d106cd507e2c8941e854b0aec15f82a52d594bce0798468a55f06d4b3f5281852231526dfc6e527f926164c288c5059a279a53bcdbf14ed15b62b681dc8b43168493282810b4147363639682a04300241444bdb97b647a27b4d6b3188936fe52a8a6b12ee214c5334b91a4fe0a3c9574b75939e22e416689a894a321c49408c548d4f432c1c586a705e5292e7b48269204129068e68f3892d7075452548bd85724bcc15d48bb917622f44b5498596ea52e4b5f89ba930356e45468513151124d66df8b9091cf290452848df947e2b94574958515b922f647389711dc624d245dc8bb0a0a22f246dc96b117a247246ac2fd1e650cd64c2897913020cd44ba48d191a2237c46a833511b544ee4bb850514e9315691b82b898770adc9944acfa00242541388f3c951b30ec567839715192a26544839518a93e8eb5e8fc4926344ec77e88eb04ee3e8a2d0c5a112624b941d69554997732ecb255487938214145d349318b420eb4aaa841b0b420eb423e84172d0a11546999486924f2d9c28289b0919b5a5cb4e48cba9ae398245ec96d124e27e449848bb9176232c45e89f911995b0627d8c94ad7f13e428289b4ad7b3c4c0828f7290eb21d44a9545185aa30fa98ccf3720d63fe413896a293ff4c6465c4907920e21b246bc8ef13fe235a3bfd257287e1dfa6f2cdeb28a237922d0c2a30b4159ee0b1967aad7711f41fe91c0ad73032406880288b430a9c2d040098082460c004813d07095556b1093f92aaa1172b5bd1832d6b536c09d813d24395ace5b182cb193d2b5e79c82711ff526de4db807715ad59ce83990951e7a59cc80056b18f3243d2b51d06b1e6e417cb398ff8ad33154c0f24e11a8e647dc09d832e8b4338442d0845c9c23384493785a12d45592e7c0906b1e6e40a482f80990b224c6a708c5a108ba1684b2596991c221944345868d13b25a8c0fe9664ad5f02ecb5756a3a7f25884aaa5699ac96106c20b847d08025a62b25c5a11c221a2c346964b1a9b5a8c6a65695a0d63cdc82f8ff904e23742708c0bb27e20dac1b385df1cb208e413d96949a9b024c05e8e131a9a3842b57d3f11a760d9a70fc2b90406082470f56ad840607ec0ee5075895e41d2b55c41b08ae105ab54ce37057551460b0816328a15a4e7648416ac575a4c20d50eda0d232ee8088f5721a640dc65d90eca88738dc602d237057916862f58c0506ce58acb42926f0b4145ee0549442980b5aa413d836122f6301434c56a7a79e05a48a6813f065d45ee2f5917b0d8e1b04b53841aad5317ac1d8836b0b43168420b56a787623964b49d693082d5a968f3865887070c7c19083832b320832aaad5550cb15a8e1d683af0511556652383a1161d27beaac838f073a27bab50c397071e2802b4fd131231e135ab4ecaad072e2a0ab4dd145127e48e2b4cc16302c24b9c66c482b8bee20aab4bc3a1072a309ab4acb89065d2c46588832e81e703bc07956938b86183c1085691975a2a441ca8c10ad1f13ec50654638dce16aa6eecddd28c559b61dc94869c2f087c70b53fdaa1213b20e8c1d703a20832602d1e9180a40aa9e7c017279d33662008457089e336289fc4ff178943f69a1913f0c964d521c1c20d070645e287ad14d065d3e8e7f881bd1f4540ee37793fc804f42cc81d90fd004e43d22a0ca470a822c3a609cc132cda0e741c78c369b671b946d9568da0561a62b45c9c113a60e4c4e14c1398262ec2b44c1ad0a495a1620d9685082d36ce37686f51b655a161ff847c980b5a146025687a9ae11f2b42d461228d)) (q (ReplayFast.packedGroup 6 0xa24497930d209912e675e81e909722bca26bc9f1141a121e16a88c0889358849fc85c91ad90cd626292af0ab656dcb61818484ff1b94a314215815a03de2d0845d11ba177c26784d527f2555465f83ad040a07f41d792fd04fd02b605680f70bd2340c32f40ad889217a419a83eb0992133c07b8d030cb2190405680bb20e2396c243821512c6135a10ac087042a079226bd5d5246a4312243c6591cb60a0c15182a7047a5a940f280930512135c3788935128111268f0833581ee17a419a8449011a340c32c86430c82121c26980ad0cb218fc05d8e5b05460a9c13e85af065227422d7c6591cb6135c89690e889af5754ae690c4890f03dc2f4844904ca0cd415182a704fa340c72d86590c7e02ec19489d10c22121cae695b721d1121e86390bd1f16551c805444981ee499419ac343047a024c12c94d90de2106a12cc5a9082d0616973908081ef061437f9071090e1c74ae180f7149e106c20a85ff24c2365cab1942681ef121c38e862701ee0cd432e40f7890e061437f85e923c619e426984ad04b21e5c898871d2b860d8c33f907104ca0cc430882a3101a0a9c023827b2d52105c1f784070f3203dcb749127035210742248abb2d463e4c26b81051ea5135e7828f991ef212ae2c889068893304c2558abb08923d3c1ce96dc889328048cb87cd0f86112465784fb142d12ae60984ab09ae5bdc1ce8f4e89af2edc50096a105922d2a255d641182503de00982311a9a03dc1724487830a41c412c85e91bb2196432086290c4e1bc48e893c284ff0a24aea8e84830b09640c2827f0e3a121c9148dd8890f19743138335aa4e470213fc1850cbd0856ac092e701920534b0e4185842a06149308a4e830b17a432c8643066a334c2f48259042a372ca9f8659066a0614267864307d602b413d827f2baa10beac096ae84ff0fac26784ad0cb2190c05d83672d5e5ac4ac08289118a40448719069081e042c7ab41858cb2190c05d92450836105413f808d2d5e0d9c8a681f9041206140be82c324621294217950e866b190c966872103f24ff210ac259066217a42eb846d0c52189c23b84ab09ae478c3cb83632b3e3b5c1f78411081a101c15182a704725aa410a969f03ca1e646a68b79051238943488335090e16bca4e8ac9170e25b416488ea8b5f30545d88bef05be19aa243d61726b65274b604335890e41a210ad1e3080e0fbc328868b0662175c2968d3d066a10d42ad8cb1265e5994adb96c3042a07f40148e25029a1a4416e85af0cd617ec65a8c0b199e18cc5c345fba54e17ea335cb5318b631345f78633a4e6571499b45fb94262ec45e78bdd17360eac384959b0bf619ac90945af9106280428c87150ae2206c3d5895305922cf499b8b7a866b14b434583310a9e46446a68b790512389434885af2c0a580c19a857f0c6632d46058c371592159c0ce87748c67527460a8a9712722fba2d7c8832c21135e9e28ac4895709ec12c4335918e24f48aa896c854b13ec5bd4259a39617a419a92cf04b2197c32e95711c52079c38e86410c8a445c15284ab0c6616bc30091bf058740ac9a542a59c5249ec76484ab083109662f48335259e0dac38e8651250611dc3459261265e478c93293a706ca389412c954d1dae0a9420682c303ca560426b93f516210b0e348871d0bd21944941846d23c6165433f84ad0a5a153c3579265259e0cc430885d7054e08ec920802b042a0b0c3c796952aea263c57c960716311e3e3c78af92c9e1464572478fac9e55d2161d26511be1e3c16188d091bf2b5c7a18fc70322528c4f842c385860b3c1628b5311062d62161c2c3127a220c4a148d194260b1447d42598b520c7412c84170992133c1f589e5153a079219ad265066a4364255c65d0c82197c38e8627262613cc9d24335901a478420d88df047600ac00c91e1101a0a8c1538d4d095a17a42eb846d0c52189c23b86f1158a53647128595082e135c348969b080612acb5494610669121e7cb8cba866b19fc19a835f051251c4b4a43358c220cd44cb8ccd082e0fbc4688487119a29b2468c91b185e295c16288d09237246c49896f491bf08ec01591e1101a0a8c1538d4d0bd2175c2ad94610836105c314862708ee1bc4b4d8ac529b23b5cb548e250b2a1a4433f841b08da14b42568611066a0d7c14496950f1e24bc46f8af922aa2c6219ac41b08ee11b43088365259a08544cb8335199b5a543c7c78f15833d6413490128f1f1e3c135900e866b105c1f7841b08da45b46178a89066a220c27d8ac095af1e3c56b4a13965a220c5984799870a1e6450949b793124d7c4c5493192623bf44758077058a4d6c4db40ad8a4e33c429180ad199a10e2aedd5db129943a69748e60a1b3478420d50af842216aca8850ad849e0a8c8a55011a15a43a486c93d1202129965d691491781295e532839714ad31767a38277215d256e4ad80d2922b0584030490f98ba55d2161c2c3073a243a47dc8ed122a0b0c47d56c9ad922f12b7bcbad05922ca27cbcf971ead2ede59882c9176d5bd61628a54ade74f3c9d095fe9f2f04147cb569da3c216826ddcbc1177614ec5e34bdf97be36eab1bca4d0a0225caa8fd4c50d1d477e2c891de815302a4b1b4adf95ba2ba41c98ade9bbb3774a8f85f925e658dc104969c8caf133c32b569785ce5a5ab61d6ad03512e265c49140acdb) (q (ReplayFast.packedGroup 6 0x30de1c7919498670814b1d4c2f81a20fb260ac2411a39302e3678241235d2fbe61f8c1d071e2eea5f1c367296a0daa5f0cdcd25b231d25eec3ad008e0b92062cb5901892f6e04780ac87070e0ca204bd98c2e0f922f9d18f270a17ca41dd0bf2186431441d90bc97a74ea48f44bb7a63a2f6a5c4c67326492dee168835307852d6e93e8b57a4ca049a062c047045e49941e5871f16ae031407280e701d24e0c48c814116b5031611783ad024603140e7933496af08bc1e5871f16ae1a625add5a106d10496aad812496af49941178b5727ca0da25acd3770cbd2d5e0b08163045e0eb49c18123034a03146c64b5396ca2d8c2378b5a898f131c9d04347868e58622afcb530abe31125a9c2292bf52d2e6228a0b06922f0247cc33d06922e4a47ad133219a12c486748f38dce577a304d4530c0b182430291e2916b023c47988b511f123ce04791ce916b023c47a871d2bde18b42fe91e3116a23ca59ed52511dd2c462f685a095e72bcc7a14af984062172487ce33121d2b06560827704d63c7a579c1911f8d078e1158deb03c52b5e8ff832e959b53246244ac9a0c2136c833461d8c3a596a55fcdc908312a762828abe952f0c74a204a9598f24b2c5b14a578c3a393a527c4ed19a1292e4669676944306f47ce4a1788f24d02123c59d048d284e72985b293cb498c5d6498f962a4e324b7d1e926f6102a4b3c2d11521009e86690d321660be4013496184f656924acd07722021864881493d9f8e5acc7864429813610a249ad06720d2417c41d906292631b243619598925f530caa544f1aa1213c23a5c74b02b5246e7b6826b1e55096e79b8ff9009e417c79b825b20d5243e8518f6d04d24092483c6eb261d24165e38ef5178123ee9c1918a8a3f147caf348dfa8aa21b2468c2050406583c89748c7a5263992441c96700fd21ae94981228c6b349c31a821f12792176104814d01e5214e056862e8f3f076ca6d47919e82428483b954f205d1e3e48788fa83932f640e446359a4e18d44fd4785952a31923bad03d01323e7237fca4b04ee09ac79346f18046125caff46af97022f8a33dc24b0d2519ae1fe8c328c6b089c72f46338ef61492314c5c316ad189e37a91e9065e0604a9e45fb8cf618d22f4cf0104e23dda224c44927c117265f084fb17cd171e83984bf1f8112e66228a211299118e046936a88933ba44b74215a50a39820f4c2c5165102b622480ad0bd61b0436381e904c253ac10a96db08c6196c32186cd076634cc306864510c651f42f682a3054e171c23e84b88b8f08e413e92ef1c3e449c0b34463acda194c1518870842b02b42f586c10d8e07a410a82618036531431a4215a4ca02b422481e90bd6085413096630cb61834322916f22ea48e49148416888f01040b44261815a1b3493286c10d8e17b40f483b3042a1124a75885d0cb634cc306864510c6111c1308ebd0bae0a9c8e581e50f3d08560f483b3015a17b4b3691cd08321a4c23e41e9815a17ac2f686cd054607a411c844929d6085483892290caa48f4b36865309920a0c2e38087081e104c4e896e31bba118c4b04215815a11242f58215298a55ba25cc959122e249449b95af12590856056844929d607a411c82a30bd617b425c84830b8e085432d86430c8a27442e4886b0d3117267e78bbb120a16ba2e3c239054e0a8c2f58e5922420ca4b3a817d0b8e138210ac653247a53ac2eb96e30b92133410a45c993a2214c2d781491dae26122d7d045209a0bf47db446388c646da25cc6c70d8217ac2f68283047a59b404981e72c55112605683358bd617b42d092290caa48f426482158cf239820f4c2a7054602b42f585ed23965a74a758859047600648f086cd11d653ac0f292650d8e1b040f486550036193c1dc953b242e0854b3194e127150856a759265067644bc51284b883d3337c7db905b2c524712056c5af11ba02b40f48449042a0cd4a3e82a304721174ace865128861354101820923ea2f4a2d7c1e90892085419a80ad054608e492b962108ba21c491b827d2aca228219ac33520e202b422e84490ca20cd42698047054e0a8c37f81e9042a02b49fc85df0bde16bc3398a1b065617a4a3945af997e47d4a8d96cf0b5e1e1404385c90bd3449cb7545c982ca57541449565299641a22d7d2b105050cd6153833503d208e476081e5054602b410a88dd0bbe58849fc85ef2c8e32fc2e2951b0b5e19ccb218a1b06565754b4b82890bf516bea8d96cf0f0a0a243134335815a11740569647042a07a4a8d85ef0b8a58849fc85c90bbe12b42eb82a7047216bc0dd95b703ca5bbc69e9535066a59bc27086732c862e24890812f0e0208f4b78846d0bd2532c5cf906b20be477c7dc45e98bd22e7c4f787908bd323bc43a83971ba516be0f48239054e02b4b2385ef0b8a58849fc85c90bbe08542d7966f0ce6590c50d969709c2451c56645afac8e546cb1093f90b9217bc2ef8785051216bc9588283010e17a47248627abaa17ee86290691fbe064c45b45e9ac8e4fe42ef96210b920cd62d792b10506021c19a45af8ce60caa252c02305da0a7a224c0ad2c8d07a6056926523c207a4224841a83d308ec00c801523c2472c15392650546085405693f904be591c22e951b10b22e7c252951b2b6e5bbc8a084e1067607a44f144a5aa362e7c20d841708da11f41fe84a528c2) (ReplayFast.packedGroup 6 0x2d166e4947694670a0490647eb93b61e7e67d8c08883f09ec90640f1920e01048e580f12b5a1fac20f84cb29b603244b58bd11cc1107e3cf841e935b1bc437686f50baa542220fc0410fd6241ca6d81cf03aa032496e896b083e105a45ec36f055a2d145a4850513591fae8e580f10542241c0b3844727d2073c0ea920d185e04ec109827b050222f451940f1a396241c03082810fd603c40b3844727d2073c0ea8c2f0276084c519d6ab0c91258625d9074834b3fe479b804f060d03c63f591cb00c209ec0d282a1054e258492b8871057639b410480f10c86160c81388f30cbe54d40b3840b185e11f420a48f58fa64ee43ea47eba396018414094db120e0104064896b0f13135420b406180c2536a21ed06d2052419c83190691e6e417c51987eb2b210c1e79b906d20be164c7024061887a018466996df00c20a84183443d99a6018415081c9060f564c21e95fc80c341c40ed806111ea069402080b3209a41a43c48307275a258c6a895b3172a245461f4307854e41340d280b30692230450687130692053ca0587c90f4a0c1c16e90bb1b5a26c23c4cb29122e2f0c5d680db0e26587c480469f8192004a21ec13f2396010421e934305ea0a2406494a8887b0a840209473039e032487e891525865892030c2a100c23414a6d40618542495c15588f5239609940208e5116aa21c415d8c551cda190c0f38583003e04f46e6843d00c240a48318ff90f3a1e248b18f5120c257fca6640619ca239b45aa82a124ae010462a813d10e2160c3218dcd087a29441538e6f0d3e0a240ed8bf30542472c0309323277539be15d8e6d0cbe409c4794e51a3960a84020827d02ce111c9d08cd3185e04ec32f9257082e54d491c469f920e0c0c00d95a30c0e1a7a6e6d5110a56568c29348f5834a23d4a6d8cd32d7934160ea81db0082245496e8c5491eb069422494db00c301049d682a10d62495c0ed81cf019218cc838877b00c22fcc48a88f497e741c462a816111eb20ec47a966880c3472c150932313a201845f98e95057501868e5828323960a8499189d120e201049d6925700c2558c4504acf8062373222ccacf2ce50696a82845929b603241538d0519a607540e782a1034a245432f41a58c5e241c8a58283034a107c09d84770c91341622c82a71bf5116615393891a0a0104a6d80c9259e116448a90f506ce388e930939488b34b3c0ea81cf054e4e249bf862f120e01042238c5f27d204ec711871d26d2084422c86489c470d9c1b5827b2d4d34161538d0526fe04fc1508907008247dc98280c921fa01844b5935505ea472c94b8e0786c23982682c13f054201048fb80c921fa018433b4303a5b623cc1814c3985be3d1a60bc30d283124ce1b78b24920f1bf437582a70c5a241c40682a70542556c1d8913101260ebc1d98933168e38d47378e751be230e47074b478dd60ec437c83ad274524ce1d883b3075a395459e8e12920f0a9c1508093047a1bcc10283ad008224cc07c80cf275a4f2c83889070a4e4084aea90ec9267024c11e91cb0506099415382a1076244c411983ad008223fc7158e0b1bd238c42ce858f0b7e4eb41b38e230cfe0f5431e8d0891ff024c1d783b107660eb43b588ef11fe0ab47038ded1c06186416f8c17059224ca47fc3b1075a0ecc3b5809311fe0b7c6828e511c9a163c30c872a91ff0ebc1d983ad168e23fc59f4b738af615dc13c94068e072dcc96787029d9b0a4415b86f504724a62742d0f5065e03347324c7f8b0202b404785ee82d70ebc0fb8203035605aa62bc03518ad31de112885493cb27945e0410f844a0ef43e68755021e037463f8c790a6231da72fc1ab21fa0e12510d55b293d12065108fe4870712041c14e53813200cc09881bd2a5a4fba727d3e3015e595a571ca31242129265718a49147d2b8e0a88ae29c9308b40b196e901925bb2431d2f510c538ce769827504e63d621c8d69107222a0c1c78a6c87230e441cd8ba49b6736cc2744e1b811e059c0678cd308ba0aa22dbc1950d0e16da6eec6192a89374e5ed85a087cb164c1f24dcd8c32163c70d857907c90fc6aad80ac834b44dc02c8015034a07541f84dcb8132455c3a4883f279203041cc8c749b2f163c2d8883d22f93636aac8ae09b031a5c1cc92789adb09ec1b548dfa1463d1446f90869a9b190c266865a9a7b4c0432d81e71a3b190caff4cd39a7a57cc68e80c901a2022c66992db26d657fc7668b8c9a7b022c69e92db0aa6470269ed56f1cc134ce16a926b287134760458d1d25b644b40f2956f1a661334b624d338d3213b4693c047274134762a98cd32ade19c48e04cd38aa62e32667c09b1b024b649634ccd882e113c20d49bb8bf211f234fc69f25391786b6585e106960d244dd4b958ce659f489691408c7318e41544b2fab8256da365d61d24c91b1638b8b2e811702b406786c5010b3754115808b010a1ca2362c0ad2ab602b406786c50d96078a362cb9527d202b445380cf045617b402485a10bd6048c732926f224e1b1402391cb260a0a0ca048d06972b02b40678de48093333405680cf199e01245ca8811082637aa667cccd015a033cb569699275652ea666cccd185e13248388a7f2b024b6c27695d0999b41c4b4c92289977481ca5f4cb5aab652ea657d0f506cd18d608792a10c6931969b58c5b8de2523a626d6e51889)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b426a84c9270a0a342b48101011e1cf22b4cb43101a47841328481001248a425684d509920a34732808f051e15a439ece4b25b619545274569a3c200244069229099213547328deb009615a4ad6918b017629ca2b4cb43101a478413284810012049c91484ad09aa132414693851bd620442368e65011e03e414796af06c2052c03c8fe31fe651ac0e1856914ed01e60168f5100f11ce60168079832201e22b4c56929121e12240c0090551052e7ba94991f490406aea8f6a80f7135432f4009901a2d0c02582a114a201ec00481011fea2d0c81290a30542410c15690f1101a3db40258ec1221607040c8897482032d0c406807b05424784025810102960d74069941501421a9a080cb43101a01ec1509461009629441b691e104ca03e47609229095a1324146848102021ce439e409d805e013c2ce809c8e7b3c5c7d98fad12aa3f9a39cc73907aa3cc47b58f67038229742888f6087ab00bc0c8807f11061cfc156875d07a91ce6795901b2046407c0c885110382261a240d1b9179a07dc72143d5a08240e481f81c129490a367a28fc920da401c850909d02b300bc02781c10322377c0998d36829729441b682652a0e05640a58f451f9240cc803908f009e4794ae3878c8297541c1b6814b020105669bf895a8297235c6e08ae282033d6c81c901521be4574969407b80960a84528959303564d5406792c30dda1b8c377864b26fe03c42c691430b560ffc20691b71fda3d9484b8191116d01c6882807b02961cf424080712a0a564c81e8f9d0eea1df493283651ebe0c2c18e83d5203101c603d87810fce12040a5903d00f643541b7889715ba01c445482a9019e244a038d0d5029640f41b7848103761cf47f2810102b21ce47af807700e2394a0acc1310202026401981590eb220040969331051912063a487e7090122a616282cf05a62c945d1958317511f9e39e8fe500f6435417e8781a16a1d2e11d801909c1120639c8f5f21aa01ec39e91050e965414240474b947e09dc83d474980f6499439e8fe5029601ec86a91051ebe1d24240874b12ee25cc17e8271216a08ec8f38ee920311d2e39e8fe503223d7a3a4c07b2a091cf603d91ca87ab06ec1b6802d1a5a1e0c3c087e70e9a455c05c91e5020e43dc9eb90fb087e113ca1890f2829701ec8e5807b054243542408fe51f3a1ce47af802d07aa43dc882819120f609dc082874b00f20bf425e8d67216a440c0a593e68e7301ec93243d580f60f549328f5e87ab01ec150907b1f3a026c86a910504ee04148e58f9d005a3f9424081912af202e203dc739207a22a41408f5f07aa00bc0a7827b2032013c13290d505423e74240807b0e7a1d2405c809b21ee33342f1473985023d7c1ea910504f64064027907b04ca1ce2454c3d5220a09ec80c82811ebe013c83d8265020a3e74150903d0e73572496943d585023d7c83d8fe507aa03e408280f11f390f567f28047275a43fc140827b203209941ea8f9d01e2033c3628dd887ab3d7c882859d009e02cca7482a90e720f548ad9131061622a21ead0b5220a3d7c02794e90e72456c6d482ab005a0f5404d90f7199a138a3c7cdd52d5a1e3c60d8ae7259248fa3c7d2cf0bce1e3a3a5ca3f1baa23b20adc191097e01e60ad8079001600343a580b882b71cfc39e875d0e9253fc0ad48f7820a042c7cf48b5916a23da6dbc44f235120f630c917d107a36da756cead2cb13d5e13d91449ea709c4aa24f519ea207040de8fa49ea33e6c0df90ee8f83064479b43a38f820e8a7a3d48304b53c9e2c895529e3f3fc413b8f12948b29147dc4f0594fe106a780d1f728e604ec3a342b38bee0aca184c15107360c221fccf35209e414482d8cb900a2166c1fc4ef5a4ca3c322e1c58d235e170c3674b9789860fb400b8019172d3ba600c94289daf1a343914e6f83b65ad44524d558c86131432e4c67840207e4104960f063e484417744f5a50a13a48158bd109d6337437286ed0142028c0fc923709e9046e483811a969350446aa43d587aa2d225bdc22116f51bc600c86f08933160c24c462b88ee18aa077c0ef18cd23460fb88d0971708f404987192be123a60ea890711d1126e1d08b8a8363126c0d84179844e05e254cc2d115310d062c783409ca311d490d41b3876206ca4b5c04112d52cae1d78b2a8d8b241cb5b46bd83925b7a318d5c11451167e2cf83f68bd714fc388819f0d2a015c30d86bc886b4bb46f542f397b618c2054c43b015210d2129d1230b1a094c179433581d258d2130c335015a556c130826501164b9407c85ed0bd60a0c15182a70d8a37ac4b1921107223d348638f8b1a0a42f4b36922884c302b404592e52ab617b42f583471ca21c5c32a81671cde344c36082609cdf022c2f685eb1f6e47143628ebc9ca302b497283470116394482683911cde0a8c9084e6f815a556c7364e51815a17b49728d130116556c7288391051e4844736c2a71bd539461a3955b1da62e72704c5f92b6135d60748dce8ecf08841cd87670f4117562ea87130e12329a2eacc470e0a312a254d1f51d2a1752229c0331d2e06f4008815a83b335d428d858708a612a40ec81449a0b16446824dcda33a54ca682ce0900164c6a461c82511860b2495b4c2fa57a50d423586ed2a2927be4f7968a9813005c05292ae97e74b3c1b34b49846e4fda194d2390651) (ReplayFast.packedGroup 6 0x4f6469f8e0b120e0a841868d7d1bd20bec709836f171d01ee05c80bd006a01ec049814b1c1e09bc2ce83b1075a274433f8dd08297203405c809300f6167405e83b1075a33fc13893b70bb902e637e86eb01720a849ec814b101a0a9c31688ff01721bf4375807b02960a9c316880d012609ac05e83af07620eb407c80cf06ce19fc0808d2f0582343a0a5c14b0172241c9ec82a10dfa1bac1d883b3075a0a9c316876b11de070c1468d7b05fe37c20e1c0931caa0c3471c414b8172241c9ec82a100f6023c06782a702960ec41d68e551d1e18644ee40b98172556c05683b30dfa1bac1d6862d089102e605c807b012609ac05e85910546070c6b7925b1a5d070e05e809300f633a41358ddc81730f54047809307620eb405c89dd27b2070c15682cb1be627a46f641c387620ecc1d681c3164e26a419e8b2283870ec41d983ad03862cd419b89ae83870ec41d98333069226aa05cc3d5011e03e40e180bd1be2351c01a8d470132024c15683af07660eb472a81dd282238d4143836f0f1a2cfc592874d073602e20eece551a8e0ebc0fe820507660eb46c481dd037a162452c8a8b14a90f560e183d5075a01ec049826b0b3a0ec41d980ad167a39d46f886191b2d0f5637e86eb076f02b431641c39ba60aa20a5c093051a35ec6f68df105fa305a03dc0bd00f6380c1508d6907660ebc9e98ed11d120eb41518ef902961ac466781bb0721052e1d78e89075a1af203dce8902960edc1d78ef9054e01ea0a5ce2b120e0a14154890707660eb40a581c2876f0a142eb83b7120e0aa21dbc093075e0ecc7158e891b5e0ab49ec83b71c990a3604982ad075e0ecc1468d891c6a0ede17e8932851b024c1d883b3075a0edca0b8b35061a360a0e1cbdb0891052eaad926e8203013c01885910b3a284a03dc3ad18660e4203cd1e11621002603c80090ca648a2004c0790c86190431f86450b0e2a0400491e104ca20345a1804b00f648a425684d50ca2027408082a1018e0a3470f8e8506ce538c8d4814a820348a432884d5101a2d0c0258deb1cca461c47d96ae813b033c21a922280f701e403d8651245101ee080809d00f2190c540800923c209944068b430cbe01ec25683d505123d6c80a90eb1fc6070c37943d580f62d0c51496ae8203027403c86430c8219145408b430552040474d852282b3550c9a24101968620348f08363150201ec03c8643013a070c0f287490201027603c86430c8219142c38a8100124784132880d1686012c15080f11c3e0274ad6865f095a0a340a4934502b206ec54380c91af210ec2b49173236e1d620acd5070297148c0a595d52046410445e90b8829743bc77d898c813b48a415080f100f2190c540800923c209944068b43095a1944146814b0512541c7ad901521e243ac7f19039013a437a0a5cb43085d01e6540800923c209944068b4302b21ce446e865d0cb212b426a83610d1a2eac16b83d500f2052c150828d11fe12020a5c07907aa1ce432c868d05ae47841b1865d09aa12b446e815915020024132880d1686052c6768481937638920a5c2891eb63bec7cd828d0386526a03cc3d50e72196400491e106c22eac1b1865d09aa12b446e8159150220345a180f9090237ac91185270512040403c814a8903033c206828921b6405487593d121610f5639c865923c20d8c46e81591502002440683d5024e4c1c293848087ab1ce432c8a810d1a0b5c00491e106c22eac32e84d5095a23740ac8265101a2d0c1ea81bb0eb246dc2fc8e251c6233b415088fe8eb33fb47b291070de6407239cc15915021d4c0e4d22909921954b25415995024784132880d16861b8c377937f03920564a9c87332452195481d84ad099241c4668828c82b348a43778b430dda07248d785ab26fe2a048f08265101a12b426484d507fe10348db8fed1eca441c80e90e702b24422379c133009e1cf21ead1e106c600244068b4300960a2483690ef1df622dc4c681b12b7d01e603c8fe2839300248f0865906c6197426a88dd0de61bbc37186ed150209944068b4307aa10342d590af06b221c40e482a88ad3348c57c847c839312b49bf828d090223bc45b81c91df5120606782892baa43ba1eac65d0012478432c836117560d8c26a84ad11ba4dfc3488a8104ca20345a1856905420a34438873901f2033c1448481202a43c41ea8fe28e73242443a88ef116e4a94b728fed21ce0bf485b45699502478432c83630cba135425688dd26fe0024132880d16860a340f281c309020a2447b8f9b0e723f8a240cf5b1ec61622004c04b1d8200221d1c65b19aa38920e5cf89020e425a004d0710ad21204147829500120ebc8f08265101a2d0c02583a30d46392c96d88f32bda389439f81cb2bfe33447a2473f89924cfa0e5c1c303ca57fc3ae87590e7e04140e5475d99a23f221d1c009038615a44068b4323c20e8c46e93850e91070e7a88fe31eea070c7f9474983ca1d247e48f751fe60414470474983ca099439f8749020a1d6684e90a1096e0a323a4c19111651cfe7be8fa11f4a013c09984b70e7b00bc0c88eb2874700240f28569101a3c5c7b58efd074623747b343a3826612dc4068f4509023d6c147836d23c20e8c1b1868d11ae2ebc32882d6874702ec32c8f4b0c6e0bf41d189f311a515a6240828f00124784132880d168637ac73292291022)) (q (ReplayFast.packedGroup 6 0x15d435a91cb04761bfc785801927ce3c94a78848e830f00ac0af826b04da16440ad8097012a02cc13291cb054648ac16d8f1882bf056c04b8095016609b41ef802b04ca3ca41338ebd1582057c48d91cb0b420a8c78a8f0722963cbc156824905fa061c7a442498f1e29520c3c23b00320f7c2d0808f00f244bc05d8df728e1057e5608f29006a02cc1328ce30fa61f748ad87610e9e472c11d8f151e0e006474b80bf0016004416282d302be376c17e85791e920924185912e82b709b404a802b04ee09a4082947b1f5600d456081bd02b5025e136802b04ca025c13b8269097e472c7d5409784da025ca3d84bf1e29025e136802b04ca09ac25f8186812b00ac1328095012e09aca828efe812f0254132809684db00ac132826d04ee09a48f0901684db00ac132826d04d64784790426d84ca47847ae4187a3963c2a04bd5051e11025601582652a0a3dea015c265030e00aca828f868057061c0158265012a3af48f080971ba6428a04bd483005609948f091eb012e338c3ee87610e9e09b422981bd1b29061e132818704db472c49e418780560994a8285e923c247ac04b886d0fba1d3c3b0819108a6520a04bd47b097e24f204ac27904da4012015c26523c23ce48e5893d097e3d0c132823b008617a48e5893d23c23ce42c8802b075a3d12015cf4304ca3c6c11d80430bd2472c49e948304ca478479c8ce30fba1d3c3b087d322b61f5c11d802b003216442ce8d0119fa06f46e584531d2e02fc10f800b0022025404b89b905fa3ccc897830b04920ec42dd82b10f26061c0fa43b18b22376c5ec929f08890eb615194831e5a06f416dc09918ad0b661278f5484df3724815923884a34bc4128826e858304fc45240839fc23ee41608fe30c320b647ed82db1e2209dc1608fe30b1e020c7ea804b081a0fb47eb9403105e1c9c77384c91fb90b6e04184131fa90b6616c926505b20a047e58fb9075a3ea413582c108da18bc7f186190b1e020c7ea804b1cce20bc41c88331002456c3cd883f13ea35cc7d88fd9015e174cb12807f05423dc408482db12520ccc48f42d99f720eb47d482c11fc618642c78f11021645846868fb1005a0b621d6c2c11f723f8c30c807f075a3c4413b810b116a09ec1d843ad81063f5413e91e08107020c788848307590ede2c987870f390eb67dc82c11fc63f8430c8fa904d6164c1d68fb11cce20bc1d9c80122b627d21d6cfb91f523f842ce82c11fc618641358d1105b30a847b8408385823f8c7dc8acf1fc101fe7f082d91faa0b047f1807f075a3c4203fc07f011e0b047f1880d1f960f747dc86191be901fe04782c11fc619fc53483b304723ee47f0861900fe3c44406848301063f2c4ee86732532565c8a08023018e039427081f90552393c521407f9f720b047f1861904ca0b647ea80f902023ea42da827b106e3f2c3a0819500fd0ece9328f111fc20b047f182d91faa0eb65678fb885b33f841d683b31fb601b40938fb905823f8c30b808f04ee2c2c0678aa9141a0b047f1858f01f20a847d88bc305b245f47d4884304f61e6c0e182da87670b047f1858f081a3f5c2cd84131e220ecc7b882a11f7220f47d843b3881a3f5c2098f11058229147f143b18b6e3f2a1d6d55b1e210b061f88fb91e223f8413b83ad1faa02b407c8d0505810eb654083ac875f288405643ad9fbe02b4047955b04c248cc1538c7f0bbe57546f58b1285830a9c7b841c382a2070a157c9d3073e25da14ac28f057a1bbc0ee428d851e2942143c5390d2a1f1c422920e84df0a5c14a9624841f1abc777420b875620aa102c28f070a080c43141dd851e0a6c1c581af047200a41268c5483870d247e5414d829a010c9c1811501d6045c10481fb0406015411d9187019e07f40e18a270662023c0ee86552b0e3a9ca4b962f0baa0c24a56942083bb0d9cab58e60838707ec021823b029a4e0c1048203230e07f406782a101d6045c07281c3245229fc2648aff0ef626b40ee41fd86c6476432c41ddaba2575491a90e28387376411d414d829a045c8e590711bb1055e26a841a829b05340748043270604fc073811501d6045c07281fb078a055c14180e9011e344a0abc1572c2a2afa0abc06b0dca1bb42d38d0722ea51b20a6c2a100864e0c0a0813f01ce045407580e503f6080c70d84d509a6033c3cc83c50ef60e4421e414b859a036c95040bd961e36340a5862f08da4dfc04788f115aa036c5238219017a4d149668b090be218044cc81f70e0e14fc58084fb07122acc58283ef0d5d02f6317846d011e23c456a80db0c222bdca3880bd0e1236b483587cd0f8a02cc05b875523660aa440a91e1050a417c7a982ae829718bc2368996817b2bdca388cf68173180c7224093949228144b98157132101ee04783b680d701ec8f080b900f601ac37e86eb02960bcc0a680ad012608f410586f905061a3c20784ef017905361d983ad121201ec02583ed07620d9c03d820b07660eb4abe8c34829701ec03580ad0172082c37e86eb0df20ecc1d6840d0c5a13bca65406b80f6012c1f68093047a082c10781fd040a556c937812b120e1034035929327b213240a640bd81721bf437583b3075a352a05cc0b91c1e203467f807b075e0ec41d68e13017a13546be93c3032219544f740bda45201ea05cc331168d01ee04983af076202e40a58e0f00f6) (q (ReplayFast.packedGroup 6 0x3a4a5d8a47161214fc0478b0b0e0a49a4434828515e21efc30d889485e738dc02b41e980ae07a458780e311e2015c6308b0b1c7a4ad45238af115c2557458441e980ae05646308e3d256a07a41698ca7141a2aa46118bc3043e0bcc29f8c9e85e728340a8949326560bcc5ff41e992a6230446c892d122e531c0a881e929264cac49282f385ba0f320f4c53f1299056602b80e3815a4da205ec0bd25aa01ac05e805701c61c5c0ac8c61249a499495f94eb1bee0cc437481e911e226645238af116122b848e28aed0ac226f20f4c1e905a62aa46118a0d17862ffc03b8395187107a6496891711b224941ca82df18b9056602b9269050a49940748717257e4b94a5d8347072207a40ac8b0b1332291c5788713042e06741df87c50f6e0df41bb869109e62bb416f8ae082b3015c95f926501d252ec97283912a72056493441e980ae4afc93280e929764b941c8953924d22bdc0acce330c9e589c1b240bd80ae180c05e80e3994a2c3416882d318924b944a840bd80ae181c305801a80af015c071872102b202f42f681e9151e10f20f4c15907c2141422240bd82b202f4071808f12a62da41628b0e82b3038c02b87210902015c071808f015a056205ec0e300ae1c840f48449017a114c967897f0df60524179846d0d7e175c9a24453817a038c02b872108a612061b1866d0d1d114e071805708a64b3c22485051555114e22481e900ae038c05e845302a214fc1d082230e0e12046728eed15d6206c08281ed0eca065c1988e5a890302f407180570e4211b417981490bfa0d8c6814453811e141437d8950817b1124071808f00ae111405e85050a0210f42298946817b038c02b92cf0d62023c24080ad0179120622484450a0a10f4071808f00ae0b142808b5d08a702b49309344888b11144cc444988920f86071808f07c1112607180570df6015c0718a0b03d24b3c553815107421c840a48ca1186213f464b8c8f08923bbc8c880830cfa2d22224d2cf154e1ac432f8ca1141613f46478c31192e124c61089f920562ff21f0c94d16120b145b141e987c207a2222c0e3011e26c416288c083d3038c047891703d22b8221ec0e3011e254458682c516cd0f8689e80e300ae1bec5e2420f8e8e2ffa071c20f01c6253cb188b0b00ae56b460c420f841e038c48182d315aa0f8402b441d9c7a0b1a1f0d5ad058f249c5b1420f81c60b3416388f100ae56b410742ad86ba53aa107d20912a1038e1568057041e038c1eac0cf14663792071c057041e038c9bb83b1955625fc10ec505154d083e07182ad24ca0f846f283d481c7015c07183b1043a083c584850514d22c32107c2c7041d08765b1850514d22d9a107ca691831038e02b841d13624b945089377138a28342fb81bb045e282c10e935b1cc2390c7538a031dc64a3407194bd13c628241f7820e883b015c9729377055a08bc10b843d16ce2f146548ca502a20e8465085eb1936328465481bb1cc2124c7218a9d18fa491c3fb841d252910f6156805725ca08bc2828ca3178230c427e8c97191e124c9908bfd13f2308472192950bc65182217d37725ca197a1f0c0cf07ab269c52342ad80ae0ab4534865e876328344d882c713310eb60dd82fd140a599c4e242fd82a2054c5dd42ada5ca015e02b8e83055a3da402b8acd0a0a52c460c42ad80ae0ab474142db882e13bc27484c3099618c2165cb6b18850ab604782ad011e0b2c28284b88597015c51742ad93620b244604249811e02b49c44057849227c402b808f09720924133826b811e02b4711424980ae023c12482c9129a023c460808f0e3a14044a3865117b60b5a02bc26b00ae09241658a0d0caa321c2808f6884d711241248057059628345e18349194e4d5c3e487cd0eca207c3b787c3055a32443388f6904d62aa429f8ce526a22ed46c3426b889209ac067822b2ab6390c0938e6518f611b4af284ee855b015c12482cb2d1e3da202bc9f11ed2015c133c501187d015e1568c3d292e311c7b487110492099c32a805684cf09241568c3d01c6525c6238f690e2211242af85f704d6556c06789f12976399407380e52dd202742968ab307de13ec1334057989627c45d68a91246a585c0a88ee30fee015c5758c11083a310c0cc86ad25223d3a156cf690892556c23c841907fa3d3a13bc01905ce5852136c06b2c59099e50a8c4084932d341da8249089226c4594826d0692099a136d55b136211b45a9940f2a562d7a133c9b116c6099c2808b5c84d7504c689426796520ed412484492ab6099c32a8b6884cf2d8c1ce914916be14c429f867116c2296c07f8209297509261da808f015a4e5425c926116ba14044d841878d621b1c3648f37030e3c341338f451e823ce426081c1221e00dc1f387d91026152428787d7107e0922133c0490d923d0479b81871e1a070438b826722762f12133c7171e6e061c78686c91e82070439f8f3f096e099c37282fd1e6609a4a6f912e84d31bc473042678cb629bc32288d4830f41c438b8d4d0d921b1c3588f391e823cfc25a8f45221e0f843e987d70ffa20fc0c382498fc231d42f28f3b1e5a16e4057843a830f3cfc28793852846339c799415f840a0a220adc62f236d025e1329265005700ac0af826b04da056c04b8095006a09945608187121e18646718ddb28be1f4c3eb8c690afa3c8c3fe883f1e32) (ReplayFast.packedGroup 6 0x48d495f8390821302f4132808329b6059c7c584ad015a0424864827d2182104c80590c7217a1864793429b80d602f402b824b26464cb415f828f04120e44193856b0105083e05e80570dea083c11c845c841f015c30686ef09ae030c0858151038602e4036821f090e083c61e8bed0ace03741d481750ed206740cf8c1116da310a107c48709ae030c0858151038602f402b82d507362ffc72b817501fa077461140c3838602e405e805719a65af415a82d5041e1bd43778b711846030c5ff89f91d2a3292061c24b018659f422e803b2b6d083e26b82b50692334cb5e81c3043e4e743e4876505aa0a6c05c80bd00ae083c04181550372327c04681b50a0a329427d95651921083e02b805d19a601b40a7803b2cf6065c982865f02de05d410742b58536334c0e180b909ae02f402b8453007611cc02e82b5036a59ec09d813f0cbe0814852874718220b7c5f64473817a015c37a86ef16e2304422e8bed2686272222ec24b26460a4494c44538536070c05c84d700ae020c0aa81b908a6182c306860708e611f486091e312c5114e26b8057188a248c15a84fb2182310423e8411165e1a043bf42b5817a015c4b18b891aa10a6e66996bd0baa02f402b839d0d7a311c14792b3040a0a6c5b892572646397cb56918f0dda1a443778c3d090e2fb406882bb0bea57fc11e91a71881070e49b81c3073a0e6c4a98cd311b1070e26b82b5038601b449b83490442253c38980bd00ae0efc3e48765032e05540dc8abb129a14144a88e952aca02340da42b5817a015c0ba8177124a5b844a441c389ae24dc1a4894f0e260184085839b2842070c3e294db0f6e123c05e8057050a0a3c496819d06ee0b7c492824b050502e6030810b09ae02e41a4839b0386536ca9840b980c202e4a6d8061017a015c247828f072254c44b18d510ce63b3499240b989ae01840858151017a015c05c8083072206a635181dc8173135c030810b02a202e2085caa92d06236205cc061246a020a030c0bd00ae229c669920d08a601840d4824b2d8e121c05c810b00ae229c906845309ae055405c81b882173c3c22e8fd31fa248a45678fcc81730ad402b88a7241a114c05e81a90496121cb63823d19a65af405c810b073a3a0a085cf4d2182042c74040b980d6015c39180b915890ad602b88a7241a114c05e81a90496121c127824d19a608e49738481056a03d423e4481a36e03d607a959c856b015c86086bd23c60a3c96141a9850602f2030c0bd050601ac02b80bd08a6229c0d48481049609349068cd3047248a403093cf036a24649d0813b040a1af425a82b51b9e0744250950b1076121e4ee8d5111f2121a25ac057114e123e05682a88903334c453860d1bde03c44ec82a8835302f402b824d179659ecb7489150c1a37bc0d48b1f243e481a229c45300ae334c32f806b08f74da498994d488a709ac02b86030c22483466988a7017a0aac056824924864dfc951823922722dc44e886bd036a2694a858453054240d486490c7217e1e742c7916922fd114e02b80bd114e02b49bf828304924a8c9068b7119a61af411e8e8113a254c2222c47b138907a64a881e919410f866108aa7255a328a1e6c023250106e60dc8c86859f0e6c1c78aa90eda308a0dcd451128d06d6b35933c817b02f433f81b924ca06d47198b9c837349940da82cf00ae0f341f08c6103724c1c5c843e180ae06d4ab396d50542114a1e6c46d24ca06d416780bd0cfe015c22285d7015a098407483dd297606e493f83cd2c462e741f0855f0be216b46fe4445888a114e93281b5059e015c154828f03723184a75920d149511160da82cf017a015c150956707c211142828a0d05a227c2222d573017906e602b80e907ba52ec1c841b5817a19fc1b581b9036a02f402b92b50887278c169c505184106e6035926500ae0b4c8c6822f01d202f433f8369059e28345e192e5297603340638449194e2aa48a680291862110c64c41b580d606d405e870b06da499402b82d3235a11b48c6822f01d219fc1b492e529760334063844914222f1c5258aad229a4a4c0a8819d0886328caea8aea836b02f489e8697088a02f42d6870b06da4994169867f06d20e5c0358057235a463411780e9066219fca5d80cd018e45341068449036a06e45c64449845e371c37383ca837301ac358867f2baa06e4907886710ae1a2473086610de10b4e05e9209059e111405e867f05a63062222d4d301790b3e167872100ae10f604780ad24850b3e05e94d3059e023cabf91f101790b3e1678e770179063629f818c879b0f8421e82fd0a7e0f3221ec445148d0f86af48b08879b329c1688b0e85fb585c62242f38ce203fa0f4caab184a4aec65440bd80ae02f40f48b0d19520bcc4a882d3059e329462486032552560c95a92cf08da175c6508c251b022aaa179c1e9161a02f402b808f01d2329493282d1297631248d692b508da59545e241e9817a07a493282f307c20f3421e816705f911164b38aa885fb157417e8aa7154257d4ad38f1e85fb157417e8f1f084257d4add443d811e015c5068a1112fe282c16889f1235a463495a846d075a292c0598eec87c349944538056879b07a493282f300ae38dc93480e910d20f348c583911c660a4c04b836504ae478a1e6d36700ad0bce0f4899916120f34179850116050f36587926500ae)))) (q (q (ReplayFast.packedGroup 6 0x1ab443488af188603542b184f682ef03b40948159085e042c10c92352d8e1754b5e80b9066202f402b8f1d05aa1f1c4228177038a135c34886ef0d7604240dc81e90d56093c8f14177825203b408596bd085e0b540ac82b52d8e32944fc8177184510be09480ed09ae04a4076810b01720cc4b5e89371e3a1f243d28159124a48d4b6385d502a20d9c0e2849b0d0a252c356892c870f10bc49641e9825203b40858057051e0aec37781c502ed056609480ed021602f402b84d72d8e48d40a8824b16aa3964708808281db02f402b83870886056433d824b257245ac5aa8203041203b42968d3b228e18ccaea415982b2110c429846d070e015c95c81e9088a112c482444390a611b4094838702b2015c30192d5088611144b1839114ca07a4225c505090d110e02b80bd0c0608e40da802325aa04a4125817d2d5e19da1c3c0bd00ae0a3c8a5824b02b2180c4348203015a09249bf838d231e015c07680bd04725b5a16cc06b26d21c743018515215a5362146c0ab1559086e03593690cda180c38e8211051e3d54127914a838b01ac02b81c50c061c743368210838b01ac09484d702a202ac05c83a100ae389471b8167010506a613d8239051905de02b80ab0d6205dc09480b9017a0d9c147824b27d619620bbc0b900ae0a3c05e827b057502ae05e8057038a06a40bb81c5025202ac02b8c11125a0b5495c8c2282ef05dc05580bd00ae0a542218c24838b04a40bb80ab017a015c91a8c2719520a3c10d96bd1bfe07141258c028437015c1478129189602f48a5823d0496300c7398a1082ef01ac0558129017a015c0bb8387246a309c14781c52d7a180c38e93690cda452c16c8210838b015c147812918960ccc10d808f24fe37fc65385d514221bbc11e92f902a205d43e487650f561e8418a806d05ba0e340cc8deb016607121c3c0bd00ae0e1c1cbc64f1ae90e1e02b94c107aa04a41cb8387182210be16a8c22870f0a3c35192eb11a20e1a1cbc12900ae530426b8151126e0e6c217417787aa04a405e805717d6300ca608295056a2492055c397015605dc1ea89d706ef05dc1ea81c397fa140432a8bf682ef070c0bb8301980214145fe417786da02f402b824b17a64f748944089817a015c12581510252258c0bb89371bfe54e414282910dea02241ca819d06ee1eec3d2830082ef02f402b867b187a159c1258151072a0db407e816f02ee310433e93be838704a44f8812906f6258c1ca819d017a015c4eb8a0f049616143e287b72572135c6ff9539050a0a4437a837701130b74742808921e902ae094830b090213041bd81c3066602aa1bdc21b13e1070e09484c1062e0b7c1ca819d00ae0aac26581c313e225443328b7f0b0a4e4c47e81f30f9a1f1411e86d90d361f0c3db869306ee25141428d390896452c8db4317811e12e20e1c19d072a04a426084cb05be015c15580f909de1f343e28e790f861edc0f98377232a0dec1428d390dae1b6492b8317047a452c29c82d5038514e663d91b7089513be1ca8129098213bc2c28a0e89df04a44f844cb85be04a43d487a70f721f141bd86d1077e27c2260c2df072a06740a8817510be39e42608b7f06323124369942089830b7c1ca87a90f460c0225cc2df072a067402b89f1141a086c19992f90f921f143d587b706ee0dec14286d71bfe08f418b4481890204a405e80570c9e481c6ba94a709ad12061ca8151085f020c32a8166872f0e540ce836d0252312c1cb8ca907aa300c19982df142205440ba80831cf24d0ca1085d5011e38ec07e895287ab02f402b83610ce64a8c25b80b8872f312c10d836d072a02f402b867f0e1e0d2c1df87c90f560e5c601824b1422197c0a884fd01062edc64a43978cfe0db418582df23121112094c0bd00ae1f7c95a839725ca4ddc22283d5025210bc6548505194510be9bb92e5085e111424082d385a63092240d377090230049a48938890314144fc8bfc885f29f45558a8313f22ab21eac397017a0f542174129872e015c97280bd0fbe4ad49bb844517262f145e38ba50d2e023c5e18705025219941d4805701d2495c93482b9177217c411e85670f5d04a6536822f01d20a140948bc0872f015c05e92b50fbe56b41cb8a0b141e111427f8a0529d609ec2604397872e02f4ad6845c872f015c95a80bd2b5a0e5c24087df090e12e4265894f18462ffc65288c91551132e95c8056897302f402b87df0972141460044b98a0a30946548aab145624e2240c0bd00ae1f7c967924d18462ffc6528ca713f22f0a1cbc0bd2b5a015c95a87df072e32845fe8bc11842121c4fc924d19450e5e05e86112b5a120425c80570d2611f405e95ad256a1f7ca268b8d1cc214146008c2505be13046549247072e48fc85586e50de20bba260d38f1a8112e630880bd04f602e214ac0e9052912de991824b1d9a54e225ac9c50666275a250c8f91aa1123e05c847380ae114e0748cb4817302e490680bd00ae02e43ef92b508a61c7ca75844508ba11cc243cbfd129a2a9c65088c9184111ce23984818a0a4b82239c5052bf111766d28bc488a70f1c05cc0b92d8d0ad65f682d517fd0a6e4f382d51189083e1428d3924ae070e3528c3c8213015c6238bff18464e7416f87c90f8a1eac3db8315264e494a061c2dd1d9502e626b8057038602e4061810b02a2083c14d84870212) (ReplayFast.packedGroup 6 0x52ea085c061025202f40558c4901722eb41ea8bed00ae05640d48c1105be042c35e9369188e27c419880c3189605bca3a8315188208f434982bf057630f4104828524a61ef43e184dd07de28520b7c061025202f40558c4901722eb41ea8bed00ae05640d48c1105be042c62586970d7a4da462382ab0f5a1ea43e187b9299e083c1bc4159825201840558c490172042c5ed80f6818701840948159018631220acc12900c2015c303860b13e2478c0ac40c38252018402b80890216312c3778b711822030c5f689f91759030e030812900ae02f40448603091e030c303860b0496135c27e93611881042e0948057017a4ae40308089188a2d440558c490caa099c26b40fd802e008c0da40ab80c204a473b406180ae03f43018089017a0184125916b04aa452c07681fb051e092430a82390542446c3944061821605bc02b808922721b9403080ab017a0424b0e416f80ae10f407e410b815604a41b3410984d22e3207ec0ab00ae02f40948089091e0d9c125805716aa02ac05e8089091e030c4c1829a81db005c1e640c381d20a04a5d40ab811202f402b8b51018602e419880ab011204a402b84d72d8e08849ab96bd0eda03b41c782cf05aa24b2076d2f90ff2327a061c0b9066202ac05e812900ae023ca60821b0d7a1fe4061822110aa328a061c8c118ee284205cc089017a015c16c848e815701ac09480bd00ae02ac061808f0c061c749b4866d2982086c46082110bae284435e82250171030e0448129017a015c5a884d6815702ac3e487a5011202f402b80ed01fa030c5a8812903725b1c1ce815502120c12061c06b01fa02ac061847b00ad03f613587c90f5602ac02b80bd01122d4409496c702120c5411e80ed073a088407e410980ae0b7416f8205070d03f609480bd0112123c02b8b512d8e0f54349847d015a38dc0d48b15021103b605580c3011204a405e805719461404645826b16a25af2061c7c50f6e022409480570eda022c38b91a30caa030c6108bc1186e325a061c0c30a02320a061c7c50f6e14045f78c1d232a2eea055c3d513ae02ac0e18c02815701ac35883d5025202f402b82210156249415a86030e3a4da4336821b0422175c35e80b98d225272055c473011304a405580ed01120f5453e8bed1806030c05c8f1c818702241ea816f0252128205cc16f01da02241ea8a7d042e04a45f6810b017202f402b87c90f9a1e943b7817b17d60a3c47c8b9302a203f45fb878b060a030c5fd417b8ede02ac076808907aa300c05c8a7d02de042c02b80e9017a0674486959d17ed02260b780ed021602e404781290156175402b808902f60e9c0e28217033a07a45f68c0318024d645fc8697110e159433187cd0f8a07d49cd87b7267507a60b781290172023c055810b01da02240bd81c5042e175405e80570cf6092ca9c85f103d21edc3dc87c5043231241df8331096d08661d38219189630f462086970ace198c416421986ae16120f4c0b900ae02f41258dff050a05ec094808f0156042c076816f011207149568218838b175405e805715522a445568a7d15562a8c110867b06ae16142b28663153e4d943e2417b811205bc05c80bd00ae05ec1258dff051e309427e8c1e82f702240b780ed180213f45fc408982de03b405c8129017a015c143808902f60a3c0e2417b82f602f402b8a83182230945f58f1d049647a43e482dd0f4a2e940a8884081130a1c094816f02f603b408580b9011e02ac2ea80bd00ae02245488221077e29f43e2824b23d21edc4518dfe81130a1c094816f02f603b405c81e901110a1e0558219851a2f1a044c16f01da04a45f68089175907a605e80571e3a1f143db92ad050a07166ff824b060105ee05e805706625b844fb416f81da02e404781290156175405e805712fe28344f889d714220e9433d824b07aa280c6ff8a0f0ace17d4142828f13c61a5c95687b70f721f144168f1d0cc60cc4b708a0681db042c05c808f025202ac2ea80bd00ae03b44bf89f114220dec4e2833328420c5c3e487cd13c61e943d5876f051e49fc6ff86f5047a05ec50381c501fa283c3328287063628240b780fe838b27141d68a050f160c140618a0881db04a407680b9017a015c53180fd02b330fc2808c4481fb03a4ace40ed821602e404781290156175402b80e9017a088419e83bf01da1f243d5815901fa56740d7c3ad02ce01fa0bbc5ef05510566147927f1bfe1bbc11e824d062a0b741c6892b035e4a4c6f5410b817204a405e8057052a0e42076c33d044202e404781290156175402b83bf0f8a1edc0768dff050a0a3c085850507c1042e5558ca9255a3092076c33d00ae02e40748175011e04a405585d504420efc3e487ab29ba1d9405e823d049a39cc18a817b15560b746498bc50cbe13043d08c2500da1bc4147927f25261bbc6f5838c815703b40948057017a02e414a86b101fa02ac4e2845d017a0e5c02b40fd86160e44047805712fe2aa45488a8314da088447c817525f20b7c3e487c50f561edc18a8319047a1b5c7f78dfe81db03b41ea83b101da0f5435880ab289903b602b80bd01720a545f58a7d13ae0ddc5c940b9825203b408580b90d6202acb6340b980d605dc076812902b210bc15a92352d8e02e4198810b09ae0d9c0a88175038a1b8c37781e918221ba416f8e3b01f907a6377812900ae)) (q (ReplayFast.packedGroup 6 0xeda1bbccd70a0628b2019c1bb0066158c2b08c970a9e32142598ea106ee146c74c43b7803254a4a8e83fd02520ec40eb8d930ac23a9451484eb097a0eda0ebcd930ac22a9c0de8e7a80330ec40eb801886ef48b47de8cf283af104c20681d7245212b426784c906ee33bc68c8d2129f205a21bbc377085e110ea7d8eba86ef158c2b285611b3236c46d58da706ee512c3f28637100e204c28385450cfe5282211c4bd085d075e5408413025248a420685670ac615942b084ad0992075c6778da71b32108ca328d85025e138435793851991108e2b385630272519421a41d7837e3494a7d8ee480330ec474e8da103ae00640948edd037e159c2b185650ac22abc5618abd07fa2624211803f0322347a211c43307d900666d08ec1003200fc68f94fb1db2190c5cb93b50cd654720ebcda10ac615840eb8edd2c92347ca7d8ed9172e23749008c9683af06ec2118d1f1dc2110c40781d688871c9c6dc840f1d71108e6d084bd0ac20644a7d8ed9099228721d8c42303a210341d841d183a241c47494423a0e23a720ebc5630ac2150c2a384af0d62237476c41d1a0e20744aad81d7015a3ac20ebceab1b721c9c417859b1d56120c1bd8e1883a341c420b41699b720ddc6954129888634d409490711aa504a609484531ac207442218d350ac615942b094731a86508c3ff872f100a1f642838d6b0d0e21b46a4941d19d504a62118d571abe06ec0948169006211720b4c1d1090104a60948d6503a2158c2b0845a825307442118d57088634d46af85670ac2134c023816702d2075c09484571955114e2218d350893011c9d641d18846355c2218d351abe159c2b084ad097612c46b28d6127da139c0b3845303a1108e2218d3508e61f8c3f68485095a12ec2588d651ac2190c9138d5b08461122242c4730e4e1f4c3f2872f088634d42b18565008e4eb46b08489091615dc00283e688e736e46b5442d8ae610b4401445388ae31e2225c63d02721242221cd6b089612b424287d9100e114c6b284431aa6357c2b28561071a26742398d56890b110c6a98037089612b424044538886354c01b844b095a114a240cd6b08f716441f34453898a35ac6b08591284a53ca221c44b095a110a225c44b1aca357c2b28561097a114c6a980371ad616441f3838d0fb2355c403850908e7064422ec41119d5114e2258d65097a110a225c44b2452354a225c4bf0886354c2258ceb08a6355c6b5838d871a367a229c4111abd112e2218d530aca1584a7d81911ac2142432188070fb22e642c98449a77a35c2221cd5f08261034675842f1aad10d62068d98885f15942b0819129ea0dda204c40d074d0f8665b8ebe80b7010c069405980b6016447443d581e236c21dac0a501460ed2001ccef1b3a000c1bb43d3806200dc67743a38ace15942b085091006201c39387d907450f362b08c84876f0edc64243bf8ace1584656849319550ede2b185650ac2323c2498c96876b37e42158e988763015c70c43a780ae38821d1c05307e90e5e5ad80ac870f015c1c380ac871b46046dc43879c42159c2b0847918f10dee2c780971a510dde2b3856529d90d6623c80ac85a34704ada8b8c85731c5c34e810a851b444c20b418d82fe4a4a013cb5d011e3214643837706b203a40139265297628140b3818d076a0b4414685370d422e7c1b583650e2e13cc2fd8607003506361ac80e9004e4994a5d816706ee1574210818d05a20dec7e281cd943a102455a418d811e287c55b8cc719862f5c1a9818d0e12073423682b886f71084502828d86ee0d6416883530a3213ec1468c8086ef009c58142b981662d5a14ac4fb19010a360478b5d15fa368a0bbc349177501fe11592ed023a0a32013cb5d06b2009c07483b51b9e190c14a807f150a0e5c98081e7157205dcaad82b91cca30ac27684f90ee630a215cc2392452031c1508d3d24ae22820bbc39706ce092ca9c80ed0dea0dda03fc0e90456229c06784350519009e5ae84532ab62e345ae80e91b9e161c15c827b047248a40b3824d011e0e5c2f786410c8a190c2ae842119e205dc150919f004e01fc81b90ef21ba00dc1db417781d2373c2c38239011e39946f59187187605da15ccb8d16ba03a415c837b02ce0e1c150839726e50e1ea9c8b550c16006caad8bf124521974321841b197e11b4b404383875a2a821bdc45316b90dde11c92d721e90d665ae8c3f045e4f9461f955b07ba08bc074812325ca2d641b4844925260514b464305a5b616ac182406b80d639ba0ecc06b03b10d5e0358c66862f01ac1d1430580d6170a181c06b09e90c06035888485cb01ac62f42d980d60c0a167c06b18290afe0358db2857701ac1c142b580d60d6214dc06b0c510a36035856c850f01ac4b5426980d61dc20e8c06b03a1099e035917884ab01ac945422380d6583a10dc06b0ba108660358820842f01ac2e5421380d6173a108c06b2bed04860358120841f01ac562420d80d64872102c06b1c4907a60358778800f01ac00341c580d61bda0e1c06b0c9106e6035851482f701ac242414580d605120b7c06b07a5056603582e4825301ac109410b80d60842061c06b041902f6aad9224817303fc24991aa814f01ac053829e81575b8c512408993e201dc57b40618446085c553405780c2022409480bd00ae030c0558c490172042c49b80e92bb2) (q (ReplayFast.packedGroup 6 0x360198553001a499408c807e8067556c0f14019822a0534141400d819e2d6a002c59b1ff9000e00c85650ac200140068037097e000c019803b1a5606440218055012e14246f08809009e4e7a01dc0330006001400684bf0aca15846958e711c5a064413985091d16202417f87610e8656f46ef40338006001400684bf006e11ec01987d30322064c68580190086015415082a719ea340467c83b31a61000e00280031dc2203401981931cd100ce002800d097e00dc2b28561291611ea001c41100063ae400c80331a320474002800d097e00dc2b28561101a398c0c98509100e1f641f38593015a3b1a019c003000a003425f80370aca15840c88509100e1f641f38593070e3b1a006c005000600640068e931d72011420983ed1a321324221400d8812001474e84111a2a53ec7508019001a00cc74c844f2372146c75284bd077d003600294fb1d42190c0c885650ac21fbc40385090a1a12b4006403380b20062006c67f0cb500160018005001a368421a8d92801b0014006801903aa41c4019400d800a006434f81d100320104006803b006629fc26a924f19624434abd403b899a492a019ce9d0d8a0062006c1d1003201042b38561039e076c14393ad05ca00347508e9d1d4a115c2578caa801b0064927852519610016002800d003213340a0803b00660754888403b8032050467080410006027c0798029077e018c25d83e0806700642668643094e00cc020803b0142073c069403b8032133432184a70082030c268914e80670504020924b039e075406593830306030a006c5670ac231e400195211b31001600180051b42366420880051b62001467783d31b4e12c40068033032a362a019c5630aca21b43e9915b0ffa122c225812f1b0a44bc185831d037d00362b28561096214242b185651006201c3fe87d9091215dc1f34005800a006407891cb018e046a002c3df003203c406786c50835000e2b28005001a00ec0b487270fa6000c6908eeb00d621b487c947b1b4d000e01d81690e4e1f4c006801900063b8468f806b10da368425d8141114a3b72001c06b00a603fc019803b001a36c42c8800280d700ec00684bf085e0e346954033807600341e981690e4e1f4c035859100660f9a035c03b00d503fe01d800d07a605a439387d3095a13141f3859100d736c469584231de5014e029801880770064035803b1dc204741ea406b807600140358ed9275e3682035c019023a00346dc8727105e166c01d880d00d6362c343920b04ea35fa035c0f1003100ee00685670aca158425f838d101a39c40c98509085a0e8a006c00d000a00647508e9d1d5636e43f187ed007613140ec8e9900b310ac1508df8807700340028ea100323a9401d8d150846364c029c041275900ee0068e9d1d5636e43f187ed00320ed40028ea1023a218401d8d9300b2044a01dc00d1d5636e43f288070aca158425e85090326203472e40038032076465b8002801b00640228005001a104c56c8ed8801b001400c9071222612b42648da7085e3482002c0050032003425684af096600ec094844b01fe41c40358ea4801b001400687ff22e2014c00687ff22e2075c209816883af00343ff91711b723b82094c7ff22e2001483880539b723aaa006c0050ace158c2b294f30896122c244800d025e15ec31b83fb0fd21f9439b88070aca158428380530252364c6d08d851b62104c3438cef1b1644bca14830b037f34b46bb412989aa38fc89881d719cd014e00c8447007700648898d92800b159c2b185650962014c2458489000a00ea029c5670aca1ffc39791710fb20fcc1fa857300a503fe00c8e4705823b7201dc00d0aee563c1fa4033897e12ec6d540198ac6158464b803b006600641ef80ff098a14741e6855d0ac2282c2b0856718f2159464785031942538410295f281ff15942b08c8f0ace31e41fe8a0b263e13a465086f50a0603bc64285650ac2323c2b38c7907fa33743658416807700cc094856100ae2a9c01d81bf1c4d00ee02b803b1afd00ce01d81e52a3a0e9c1ac85630ac2325ca8e83a708ee14b40dd801902521b7c36d85650ac2154407f8c8f00ae327c65183fd00663b5431085910b8100ce0948019006a159c2b2859323a617043e98bdf00663ad207fc5510a9e54741d384770a5a06ec01d8129003200d42b38565089e146c07f859323a61f4c3938bdf00160fd46cc83e31d7503fe01d801907be0f6c36f86db0daa15846da8ec708c20e346618cc50c3e212435b403b83d6190c07f865d29de03fc01d952283d703fca77803b029e1584a948c8503d607c4361852b040215842b38c7907fa13aa0f8c14f007653bc2b080ff190a07ac2b38c792a5215741fe8c2e83d74a542b08c210db607c40f586d528925a246518251154d03fea77803b0aca158426984cd0a461494376820101fe323a01dc5670ac231e41d3844f08a254a41db801907be0ddc67080ef171a19c49b5803b19990dde1d3844f076254a41db85630ac213a498f84eb0dda0804293837719810ede1d883a70ac6158426695292a3a113c27484eb0dda08042938c96876315942b08c8f074e5474227925d09a64c7c5c6425187324a220ebc5630aca158426984cd270a40ac664416b99ce191489891cb008e19740b592d706c209449084033801653f200cc12900320ec46c981d70066) (ReplayFast.packedGroup 6 0x13ec55186710a022a84090833101a2015c9bb865515224fcc0b583fd2c5e1462030caab154e25fc27d8aa30ce21404550812106620344554805711b211d40308a4706c62a4432a816b0a31018655380d115522364555897f09f62a8c33885011542015c03b8061153e03748eb865502d501864bf8077154e03445548475155613ec55186710a022a84030805729ae4f7c53e847f0926385c5528a5b1ca2183415c8aac824305a4548897f01a22aa45538057024229f419e8b330f9a207c0308711155613ec2808aa3154219c432a816b0ae205b623686092c5d05ae29695d50172124c33c951082d3546c5554121954e25fc03080d115522aac27d850115462a845c0902b2642535c32a83ef08fe2a9454f962f155a575434a85f526f252f428b881681a32aac553897f0a0209ac55040a389aa05aa04fc6570d9a588204ace650306063203cc0570d7a24d2020d31f0c864662003cbdb1bf601041408bdb000e4e54930828c808304ac00385fd0bfe478c932828c803f593425e8fba802f023c020840d002e02b400f8411000e0a8402180d3013e496402d808f05424dfc02180d301420e2c9c4846d016601e404a82890e424b344c082d703f24d4a04ac08f0086034c05280a127124b54479816f0bfe2754321923d1b1d01e604a808300ae3fe479b804f0f820c1a02dc27b1d9101060478017015a001c96780c901a20d9c1b59389001a09ec05d90f4802f11dc20684110686096491c8041002e028c05280c9011e02b49bf807922ea40ac32693c08083023c02d8477081a10441a1923b04b248e404796b9015a5704068939127124dfc2768b451a3a127c58f82a12781007e04780f0800f023c00f8041288e11dc38e801f00822f6c0ea81cf000e0484104826b05c904ae38e807a8243023c92181c2803f09ac090801f17b64e542fe953d02fe0f62090c12b2d722f6c38e862d08ee04acaa88e151c52102ca2e871d024210445ed808f2486103423680b30dde57f427087d1012a05a432182d682d31574291899706c60a24041893511860e0a095c4052381048610b8db6822b2d54b1240df8216544412a40c391ee072a03cc08f1b82098c301941529a1014e32280c303ee07e403c80530d460bd41dd8023066a4b1406f820d0551037e02986450d460bc48a3807925ca0034047874b06c20452029c079018607dc972800d011e014c06f871706ce203409382a10716451c08ad02b13ce513cadc898f073652343f98505136d03a60a8839b0105037e03c86cf2ab6014c782812680a701e406181f903ee4b940478645024203a408a80df0d9e014c1b391250cb60c8419a84cf02161734307841680a703a406181f703f204843228655043648a402940dfa5ca1c5c37386e5018607dc0fc812103f6037c972871704720daa06fc36705ce44943228a9301be0a5c203858c822b03a406181f703f20484972800d01f219148a382f505e20eec0118cbb23621d2c32d8265095a061c20693631cc103a606181f703f208341548079818607e40fb86450d8e1b0415196e307160c84b5f9147053613c470380788187023c32280e901861b1c36082a302d209a41ab83212d7e0a6c08a838b228e13c404785a12ba248a208ac31d0546080c0a38267037e37aca5b929281871914074800d02da0454b28822304ce2a5c190831f0d46030c0d9819906fe06dc0df8deb025602cc8c180432a0a24bc1b0865b038a24c4b068210838b19141b0865b08da4b94006808f066223cc0a4852d098a40ac4f3944f2b721c4c28c92fb158d06fe7069264822b05b40df8117022a106a0dfc0e702da191497282a9101a06fc35182970b1a072438b8205038a1abc1eb41c986ce0dac11c92f0837f2034154820902da191407492e5001a03e41dd80a70e96086c132865b095a061e02b839104b503a619a80e9152d05b697281c882d317e407582ba82b7196c33983612aad05364c5897d069625da097cf3520ae3edc9ea905082530ee412f40df97c616ac14e858c801f037c007411d812e07fa001c0030415046e00191ba8233000c8b2411380063aa207fc003273503ce00181f48197000c39a407f80061dda035c0030dc101660018828809311b40ad403b838a105a006c0570076334c0458049001a493402c806b01a20324150805525be01fc47992db01961a840b68205195d032e4798edf2a0a099440686b1233e10dc6e285b9087e1c5c0c3836726020c2c25680cb089e03cc439905f20e641e4756961f2ada311a079d0a31f9241ec803945b0066367a065c0cb10e6237a065cffb0b3e41ba03fc5510aa61b248cf82550d164c02035c03b011618e40f240598076022c006804701e24eb41548cbd287d00ee669924d240200ec670964b19a600ec761803b19a619549e7864f011600340b580f126720aa465d821b040a0a7c3619588807700ec06480d119a6022c024924d0542015496f805906ce453456b9147115a4b5a02cc03b01a2334c02a880d01160124006867f0e2e193c3458a8f00b201aca7086c3021501ae38b88f3060a0ffc16c405988fa46dc22c403b99a6022c024924d03ca0aa4adb9699101a1b0c01d864f0436014e18b841680770dac96b930106ce09ec0f3832e8067167447a400d819e02140198553001a375c07480e50116334c1548047260a4ce414f821b2601))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae29695cf2642124c9c2844483a304cc0688b8c8267282c4f88057232e1f3440f813304d63272099c9f114161c5404788c1044a06c4099857108da11c4501860128a506c6338871d0d3a193c4ea810a82672844ae7853b140a124c33c95cf02664d6a091c057025e028a01fc1b12452048c207803f010a04bc31780570146027410891b68363048c042812f0c5e015c0519071173e5912091c085025e18bc02b80a32ab6049c9839229083207ac8388a7f173e048c0d883dd1d4e283401582a107220ffc6e681d1242252520f5d55b00ae02745079071173d04be04e80850826103409792290096132473093f3057e2f4427586ed0dea4e24aaf8e651a4610c423e412fa45241c4022840d082604bc1e38e5b07ba264c373928708f904be02b809d173e132453f8045016602140978a0727e60c0c21984eb165e4b6c1418097133d04be02b8b9f141e258c27c812e813b015c04e8413081a41c414d91130caa13240f58b9f2a3627145088a0713e20e74564429b8536133c838829c857317542af8057141a282c50888c113e226c41ce85db07810a6e04e8413081a07ac8e0421d8bf254320ecd5690841027602b80a3010a47849148655099e41c404e862f236e5914b0f81d9081e087410181fb26ea0a6c15c41d9a45247840428655099e41c404e862f03b2591204ec62f00ae556c9bb8b9f01460274506923522310ae683881bf02a24bf401542a3875a06fa14dd61f16960d24b72408585362f6c042429d80ae079647581e500550a6e14d80ad054e2d5a14dcbdb00ae02b494d82a32ab60fb41cb930704c2033c9fc85ef0bbe00ac9618a37292a156c146ca4b20d10a1e02b905a84eb12fc0df4273898a55820f8c59103e109a64b09099096241da133c1131045098e6a884a10969097e4c5834915350976047808484b7417479a904f20a616f44394255a3ba00ea128c2092269091e23c826f082d08fe898921881bf114406f41d194ae074211ac0571e69086e0158167075a020a105c00d0055052699083668267544455840a98436006a024c1911f9100065698413026601241f880012ab646dc631945c8003103c914804909aa020c860819321ca132487083f121ce19fc25690d724ca120c2cd9205000210941bd404982660fc4aad841302920124054414988260fc4317898f194904ce1f892290826103c9a38ad324ca18bc4c784d5010604cc234821d029241340d88193147104ce914840f007e2b4c93284d504fa080c104820b23ea04cc8a084c90ca25b3c42e420ba4520fc4209840f007e082c4c7862f13cd0876232947f08d10846730820baa324e6424b92f283eb015c83541c980ae028a0d8d04d0d0e41aa0aed1ff065504ce74a959e8153430434390e48147028c8f08001800248a4051400182ba02a479e80011f82028c26490910266133c84984ad04ca4004027873d038241920aec0a3168602a420c806901460fac0008fc11e7a06442679093099241540ae81f523ea19546788c2c8153028c132840f04fa028c264909120fe136c0008fc10266133c84984ad212a4004b1e88e31cfe19143f2872706161cbc417848d091615dc28785112856422433f943f015223449f892111755028e20d80011f8241cc01b85c7212a1644406905503e2120c8004001800241c4839400180020f7c20d4001a12a203482a91cb04ca09f480080a320e6366c417915b03620004123830b061a44c482341b1901a41548e5827d2002425405190731b3620dc3ed83af23a6425a051d1cb04fa4004132880d20aa028c26a840f208e349c83f830d2b09057679e818f208e0bec0988265212a0574343835b0f621ecc096883516e60b8a0aec20b2002072402590951e7a063c017904705f604c41859229095a05743ad873b133641fc6e4820b200200bc8238131031e0bec256815d0eb61cec4cd907f0b5220140a786870a16136426792391db6119c61d81b1287d072684a904705f604c40e4907284174254198823d0506411c18682fb04ca082c0c9868706b61ec43da915b0ebe56f4123420b84fa40041409055208e4254132830d05f6053c2e381930d0e103c1ad907f2b2a1ec20fac0bb001a53ac83282ff03825b220f8d457262211ea0f5d65f082d078e00b841683b74a4c5be41d980ae2e7a0ebc9f1141a23047438a0283ab0b24a0541d18c3a427a0bec523150e541a091d3070456078204fcca708ea328a042c09f015a09849fc82a32ab602141538deb0bbe5b4458980f7902257540e5409f813e0f74056409f84c203da045c17d118d021604280ad2ab61b342ef855b27f215742628e6d2cfd021604580ad19a64fe4067822b08f2556c0918deb01ce03948bd80852dd2155402384c72cfd021605680cf0109022e2d0809f011617bc2e289d90409073e91c84e504dd072e02b839120d107262c893fa838b08d48be41c38ab64dfcb0941bf80ae3eda0dbc23f10ca1b7418d41b384ca57bc921819984ba025a0c6c331167605b60b68962830f45d420585a5065105b65ed83311bf505ae36186c9021505a68ce95e308310486a6b912a81c7023c07140d18bda574c76f4061811e214a015c97f043a2aac55380d1024225fc27d8aa30a022a84030816d02d2291c338833100ae19540b5851915220d7caad867127e645140154169954e25fc030955b1556) (ReplayFast.packedGroup 6 0x2c0c02b8c85056230fc1a98f3505460ae4b348365015a023c0138c870bee52ec06a91b5057708f404b40ad990a1c54033835300ae251c05695ab193a535c63940ad815a58fc31595ea857315740ec8f408547003402b82a28563322453482b0852b3224581806700ee251c14a8a69187d0a5658180971606019c03b8947011e321c0b487c52366009c1558c89190a01b402b823d1d922f246398479281e285414a42b19912251c58180570e3e49940338077247e0a8e1c181671e19078e0f1841a803f593400f907683a346dc0e4409383a20a6c04941d196160a6c93282a30a82023c0e8855d1fd24b0478981071ee50a8e2a0808f000e15747d192c085374b3c58540e78456080c07280e72dd2077a148c67118b509de12e80ac84e7236cb0082cd180d0046aa487dd0e9e06f474b80111371045699182910229098604789a3147a05444af425d84ba2882126d5091b7e1bc424a95be843b015400a942e842719c48f98ab0842331445e241e186aa16b492f83c30dba216a0d6c22d035a4b8c0ed81e083df219498b82b083d72f144f68bc5169e31c20edc0cf01e1075e8ff90f483a32f6c003862e836700a4126933c81af0d4c06b414b88ea052a0c1c18323f104061388100835f00c47a941a38cea34720b6c02304ed05a63898b7a8267084c2c64125a6aa06ac3258384821b015c4f24109aab6285a070c0571bcd036602b8a9481af088454c40d1844e394200ec01d181103061a48766810b08bc5ee406780ce2834505805701a203049ad808513e22844015839f19ee1f1c422870501ae49444f140d780ae282c06880c126b602144f88a1100560e7c0338a0d29ce2304931846d2ab6049c0598e9f12d22822062d55b01d649c40bf818303b503060688a11010a27c40d780c1010a27c45058067141a015c6a292631182038411580eb019e0362060c0c5050a02144f883a51416019c50680d114221c1402b852d2b9e14ec50280c1087e17d423785e324ee5a2493a86910926278c503839324ce1f343e287c30f6e01641be84df03de1132060c0d11422282cae780c5050a06ec042855f13e2019c43f888100ae280c06b86b50d66499c3e687c50eaa1edc08489c5021a2304b2282b916da278c1be925303de068c0d082df0222275c016867b01822664b388744821b034450595cf035a14b4408410981a2284406b86b30d6a282cae781ad0a5a204402b808513e2282c93387c50f6e1f343aa80c5050a03445088067141a2304b2286350bb607bc08689b081af035c0338a030212591446080d11422282c04289f1141a1c1402b9267281a1f1c36c88450d7104361be8b6d13c5042650580d1142214ec50295cf035a14b4aad847902d1035e0688a11010a06bc4f840c580ce015c06b8ea703d6019c06b8ea701a22844062808513e2282c02b955b2976080c07280e7138a0e74931852d0a76488cb748a0481af031402b80d7045603ac06c847901450366236812481af0344508808513e206bc03388c101a22844506808513e2282c02b92670bb605b203ac901021a07bc06c80d700ea0df49be828b05c24c52062c08513e2019c50680d114221c1405980c5019e2304b228109026636b40b64133816603140688a1100ce283406781091182282c35a854b02d904264608085141603445088067141a015c50181d725ee1ad48a940c5810a157c4f88067141a015c0628a031d4e17d40d98a18818b02cc5058067141a495c4d88dc3019e2302042c0d11422031401589c50742282c9ad8211045e015c1ee8a690e6641a40428a0f0dca156c099810903a20d74897911c818b084406880cf241a556c6f280c51ba908461088a0b1182089c033964501a22844506887f11024ad44d8817919ca4de48ea802b141214b429d8c530d5a28142208ab11cc108464e280672c8a282c0688a1113c63b8c015822d042208740e8920c843b03445088a0b138a019cb228ee3005638f4ac58121141d0846033964500ae07ae23e80a283a303449ba835d088906ce0688a11035f0e744e2416da4ae26c20a4c02b02ce0a8a068c0d1035e258c0d7814919a600ac4f88057138a0e6c826414980ce282c0a496451d4e034450784ff140a13e4329816d140d05261058a0b035e27c41988057232e1f3440f8067141a1c4ca978a09279a28140a480d1141d052633f8149225506be033805701a2283c97291d903f2282cb2284f909fe028c1308a07140a11f41fe919b19ba1a04275827325b505b61fe821c81a300340338057005603445058655138a281429e92e513e20e6c9318c9d08da3a9ca70945281a300ac46080d113c6019c5068655138a28140b383ad01060e6c4f895ad256a26644d888ab141503460068067141a282c388802b033a195432789c5075a28141ca853d15d65914753821d07fa3272042c1af0055019e03389c5010a1c84967802b01a20e544f194050bda191416b40d1810a4b3c03380d10435019e50889c5010a1c8404780571cb64b3c50580ad00564d6c1d090690aba156c03389990266283c6fb81b2826719fc1b493211cc1019e04292cf1422271401583a100ae282c9ad90690ab6023c72d80ad0e421becae1835d268a11142ff85fd00cd02160b68a0b13e2015c8cb87cd103e1c5404788c1044a04cc7308b8d03a207ac2b8846d12ae1fc41fe80850829)) (q (ReplayFast.packedGroup 6 0x9c026825d025e556c23680f90aba12b40738057246a00ac033810d148205447b78fc91c3a3efa073c0c704ba039a057c0c704ba02bc073c47927fd02be02b8167095a031c013804d04ba04bc07c923520be41b47c08e1d20c500ee063802704ba04bc07c803b00ae02bc14e804702ce05942568ecf2baa422c83b90a11c3a3e12057d55b1bd604bc11594bb03be039c693820c807703bcaad803b297603940eb403b81de556c013804d04ba023c07b82d9015e50fc168803b04ae17cc19d8eef0512413476982c884af556c0638e65025e0964196403b804e160c32c943f015e031caad8e65009a04bc346836504ae0cd419783810075095e2d1825723220a7a168c583004e1964077955b018e39946ba82d118a60a7a16cc0c704ba0aa2168c3612d99075e23c843881ef03bc12e80c72ab637ac2c686432cba50fc15440ef818e03bcaad8deb261503be12e80c70552161c0778d752ab6031c6f58027009a0a642e992c50a5203da077d1cb01dd073e93b852e81df0a74063c0cf004e013491a8117019e047c0e8955b0106015c3e08066812b015c0338f37031e4132045c12f2ab63642013c04d012a009c1b5808b012a009c026836b06ce014c12e808f06460c9411c81cf018e0a840eb92db08f203ba0e7c04d012a009c1b3955b05a2073c2568323001a015c029812f01f237ac90c83911e8d0b460268095004e0dac37a808b84f6022a0e6c6432d19022e04a8027009a0d9c029955b01160cba013c00d0caa059c04a805700a60cc4026846d004e14b40e680830aae3bbc1c841cd839a14644124027801a19540b38057025e03e400f8026839f4c0437282ce812b02540e78cd3009a337c0ff91cb037d0b26585922f28dd07fe033802b02a251320e7c655012a04bcab786730ce219bc0ff8e8d012d02560e7956f039e0b2404a82d126a6196a168c2c92ab6073c11c828308f2194c9f98c651aea021407280c72c12290a164d55b08f20b2204ad55b01290b2609788a0839f18fc6ba955b050611e40e7812f2ab6105a158c057045f2e7c033422380ce0ac45e0408b8302022a0e6c15303990136534822f2ab601346f591d907961b8c458804d04ba0aa411791d92ab646347328a6927e2029a042d2551b91013608b804d03b60212026c057045e0f1408b82c904ba04bcaad80f905a2088ca5d886b009a0b648e2835d225d0b667e48f0d29223eea168c057045e47641e28117059229a4097955b08da03e4a5d865f095a0a848658997149609ec7a342c984ca0b24066823a8593025c132812f2ab64634b4942c1ab4e019a15cd303109e3c0a10ad693012d02fe4ff80be8407143c99983450a66294a09cc65909325752097c12f20e2103409c84cf0992478410182b9042a196215cd2e52971080eaad82030662195498f836300ae11b491a82b9120a043215ccb79011e019c91a85d50056544c18494ad07810ace03382b182a200aa101c22b2976033c10181de82731034aad91131cca23948e0404980923d1202fc13900bd0a8ea888cf0852b17244e94269901a00fa12fc0db059a475a121d4eb017508861108a6b12ee0cf45334221844225f4199897884430d2419b8a7a829b5b240a6835104bd086e0798793056505de05d93f102ed054ea34815302aa29d2108c659051219041c4420d84d201020e8c04702b105fe4888c0d08ea1fac1084177a2de274209bc859014503be23e851f041903ae23e81d0818b11e406240ad86c6117a03ac24f0d2501060778041015a03ac5ae807503522fba03ac041066203bc61f8057004e08941de87c50f6e1f343aa80eb16ba2eec13b80ad113a227c836813717ee05dc071906b190e086c2c787130c26185c00681a91916307434b85d905be03fc1bc866900e905de0568041026e03bc1b3413786c2197c091c00d043503ae01380ef187e0104198827701d6048c0d581372b260e24142937f1ab2321a09bc0ef01d60034b34805704ee41b4056865f20d6163c020836117ee19fc61f8027044a2eec1988c8b273a1f343e487ab01b60e9413282dd00ce463c0ba9337062a0c6483380f30486199c09b93da824703bc61f8027044a2eec020833101d60034645939d0f921e94b348c1d1d2203bc61f8027044a2eec020833101d60034645939d0f8a1edc3e487ab2cd209dc0568265113a227c02b8c890cfe0d840338bf702ea0b7c18c904b24a641242cc86670b7e163c68440eb81de30fc5dd802b0736086a013c947004e0034015804100ae03bc61f833100ce023c6438b330f921e941848bba804f0104aad8027055603ac02b81d90aba0e0ca9b40eb811e52ec32f80eb0d1a09b2077c041015a0d8c5c6404184ee02b402094eb241a322c0ec855d005632141688c8716b2251c8ea80ef102e2d743db87df256a2fdc60e8b77177503be2fb805720b24754a40847501b6205c09191d72366256425182b28083019c61f80570442321438a80ef008246cc3e28177078503be0568b5d004e321402b91c105a2470c5c686712dc23a54b1f809d17ee03f4051833d2d76118c1fc4041815a015c14a823d179231cc8e08b8d0ce20ff474a809d2a56010420b817f01de587214acc3f052a2fdc7f591c0852b321402b833d232e321405691c105a22e343388c872ade322c2ed93c7128d0356a73802a815b019c93282951912) (q (ReplayFast.packedGroup 6 0x19549148655001a059c00782f500ae007a007c00f0caa048a00ac3490a31003e327830713aa481c2fc82f50caa00343588015001e561c055850103a229d40a98be5179e2cb40678ae501ae385c5d88df71735033e0e880ad02b62ec47ca8b9b02ea188a055c0150c9e0c1c2fc89d52b0e481c29682f5001a25dc0d9887710f20ae44e789cd13524754455817913220b14a1982fe802b082c1ca839b001a04745bc864f060e275490385f90a5a525c00a80cf13f9005632a820b07360474103800d0c9e0c1c36182f50e2e14043f9801515f6056c0558c590b9a403466a82be819f27ec06789af10f621f44f08711052d005690382650dea555c04b8129002a015208ec64f060e1bd417a8655001a555c1b1811d2c6e193c1838df7240e1bd432a955706c63e3404b411d872a0c1c6fb864f240e1bd432a955706c63e3417a811d18b20c2c04b830886174034a819218861326542808af4823b0c1c6fb864f240e1bd432a955706c63e3408e43078d8608141838717078d0c1e3618717021600341c8429782f215c2085c4f302162cac14b94c4858b003428082c5060e498c29e802a860f0e3c1cd897a860b0e3c1cd834912f50b16006850112ee270429e8e6a826f018409b400984ee0022038c27700e109c613b9344843309dc3a941b784ee4dfa087c10f059d00ce138803281bf037c10c409f858a06da01dc09f00750226044808e86070ad4a8d91e3052e195435e826320990c0612c80c501450bfe4f0897d072a270a10dc3ab06220c4c10d42fb84ee560a144c28926310646520809715e6507c2ce8f1b03223e9a082c1f5015218640828f9a85eb195402042f182d60a720e4c0c50391066613b95ef26d20662173c3ab01b601fa172c3ff04fd070e5188388828b106413b8477082e0b9405082470386031200cc019028904de00c813685cb0064a8b417f803205fa171c019189909ce00c827285c30064b4342dd803247ba16cc019271505f600c817c81e3006407842d7803218d2168c01916790b3e00c95da85930064b7242c180325b9a15ec0191a450ae600c8b748537006445d426d80322612130c0192c3d097600c8c8c84b300648db4257803258ca12ac0192c35094e00c886e848f0064a834231803223ba115c0191281087600c8dc0842f00648e3420d80322442101c0192829034e00c80d283bf006411841d7803224820e8c019123906ce00c88b8831b0064478417b8032233a0b9c0191205052600c895c824f006448b41178032234a075c01912e103a600c890a819f006445f40c5803211f2047c019126d022e00c896c80a700644b2404d8032250a01dc01912a5009e0758019804e556c09380cf011600640c694e30292556c13b8027018a4c1c01d804d00a648641c8898e809b063400c80c50076538c0bd8277004e51ac4c7403b8076019c0bd808f19b6332a01dc0192ab6009c20c83ff02e50066047804d0032525cb1780672ab6009cac3841b20e203a200cc1492ab6063401d811704ee009c8d6835d0a42372400c41738292009c0b9417b80ce05ec0c6803b0166013427d94e3018a00ac620856f1b0e2ef20b9d1e30d161a34328817282f7023c0268ea7153a023c0268ea72c5e022c0a4818d007602cc1b18655292e561c0bd8d86811700ec889808a831b556c01390d882f70134047962f0a7e4db20b9c2171c11055e1018b1d068a2c6a0a4c3dd029200ec067955b00ae48d404a904d0106098c7808962829305244b1955b004e106c32a92288293334caad802700ce00ac0a4817302a2055c0df41738caa51320b8c593057105be1608040828b559471b80fd036658741f5938a800300040418ff920d6413482f84bf006e07c2054c0571e6d024e30880a90536059c049412fa9d602a608f82772b064b3c96681f726fe3b7c15487530c0217fc2fe95d30152163496b864309c6363a08fd50500c209dc76f8de30bfe09240b7800d011e37049bf8719023648f42ab823905ae190cb30411b84ee23cc76f4117aab6009c20c411582ea199c02c863b0631042630b9544811b00d4b1c405d8322020a012c10d19a64b3c047806d00c211b4208818d2bba015c0338e611d062e3466e805d011a32a44a88b6f0049023602b87030a0a04244a6405d8c060174932808d2651043613b9386821356ac63c41018322485207cc277055103de98082ce81df09ec10e406b81b601ac08d8795061e2192066cf7f209e00d406640e5a106353c83b40cda0a2416c6a7904e818f05c40b98730815f08e412581148117556c013841a809b009c0e4403baab6049c013c04d00761bd43728027025e083c338866f04760054084404d809a00ec013812f2ab618fc0578d75048e0a0a026c04d0076191c0138658809b00ec345803b0dea031c0668117023e051402681b50ce6556c0458282809b00ec063811f022e1b94339867f019e0744376804d025e556c07c8365067606fc07295d704c23fdc8278f350202416a072c0c7022e00ec37a82a10579031e013803b0c8e197426684c5053902be34586588077009c01d8d552ab6031c73280af114e13b4097824701ca025c68d40e5a78e556c05794bb01ca031c6f58e6502f60c0401d8027009a023c76b955b114e009c097808f04da5ba42a784c5082e2ecc27682550815039e50d8252815f02bc01d852d018e) (ReplayFast.packedGroup 6 0x3b243134017800e001401c91e1002d00e6002835f04d606640494017800a2e7417d8214800f577401f8057004a005c00382770c2208d4829904f20ba16f4ac64017821a178c00b80f8806309d40444017802e00960029264802f078c00291e0800f0d3c002c04b000a005c0188025000d00c6002804b023e06dc0ec855d00620a8402180d301420e2c0e540319cb6005e002804b0502001e91481e2800b012c078800500ae005c030804b000e047c140827d2c3a396c00080250176028410840178096001401c802305020094069400580ae014401f804b00a2011408f81b70062099413b8611000a005c10e824704f63904aea8fc51e824284801802f0199005e00280610096001c08f92cf2b0209ecb57400580a2130c04f80610096005c1e892cf000e047c0db803104ca09dc30882a104f64d5400280bd015241b40689066817b27bc0f585051825027e030804b023e005c0a2405183c6012e02b809f0096014413b8611021a02f42f1914b04f624ec028810d017a178c8a5824b01c60bec4e840bd80a2038c17d80bd0496274402882fb013e02f413d855f04ee012c00c83a5087a1c0401882650c2208d4827905d1efe414c1e1802d02e2345c1a087c50fa616642cb916700b21a5421440bd80a2179c104809f05060bec07192b92d5d012e01f80d700a2038c17d824904f6012c8a596790bce4724149858d06ce0bac1284051817a01440048051017a015c060803101ae09ec00240d7881a0182060c0310182014405e8057013e01842368611081a035c132858f0b6220cc41f882f0e4e163c13d917f1e7641f47ff943125a21caa06bc265006218446cb40d18b1e16c4417872701a23b9c81640058b3a0012068c58f0b6220bc17b86370cb103362c7810080a30144060c10d0bc603e2028c611013e015c13b80bd0062099406080511e8a3e2483d802d2a8a09ec80340c180c211b404f8057021a105c1f780bd066214b406080cd001a04bc00c8b790a322d8c63c8ca124e650b4a0d40cd813e02f420b80c1021a09240db8b8d098a09bc05d9245058603342ad852b04025b12066cbf3017903060db812b24c238542fe94370c860c5a028c057017a046c02881e5018204ac930879706c6059c8988eaf0d790306308809f00ae02f408d865f021a105c12481b700621334922826f0a46033405d95d505862fca028c611013e015c20b80bd036e00c4028872106c60d746e480cd018248fc09c40cda0ee3d040d7900280a301842368611013e015c08682770062516c05e83310032157c1de87c5236601443c88519050a0362028c55f00c211b400c810d036e1844060826b00a257545158523092644aa028c3bd0f8a46cc3e6875500ce06ec93b82cf021e0144088802d038a03642828b068183073c0ec40bd813e02f401f8416817b0924a2e810d013e0a0c0db8dc900d209bc0c3864d171602ea04fc09f00c20a04208841300ae04ac138896304ca1844066409f8492018401882650c2217f42088281007a104ca2e802513aa550c04f81a3057e4a149e7849d1f06155c29b80e4813f0924140945d1cc1014606e80db16de15fc28289b28063015c08680bd04ee184485180c100a241e414083e500623d0a028c0610826027c02840c18b7e0302028c10d00c23e1c132840d082642147a1805101f2178c846809b03ea41c47e38ddf290a3a5a065c20527e1029605280d2817b015c05e802500ce0184124841120b65174730819309d246147e340bd80ae00fc13b8611021a02f47c3907921463d0c01683e52a9e03062de90310bc6423205ec057007e09dc30882a120f2428c7a1954f2061027e02b80f115e6019a044c03f00ae413a03bc1bb00ee09941a68151017a03040448395013e003c1b481bf079207dc11f82d2813f087c03b8c03149605d495a819716d21d8c8d987a7013d03060dd821f00ae00641cd80c104a607cc0f681750f9a1dbc3aa934d022215bc5fe40bd874202260dd807704ca015c04480bd015102260a88ef4803300646228e771892019c280826b0081006600c8e8280ff08e40da40198112019c03f8b4d188a015c7a785012556010400c80750606495a047c3fd26b902260448067011e3114113805701ae032c61e919322a220747a7850100820724033808f01ae14146248671044e51740d88c4b06ca4de49908c428197311403380cb07fa3bc2065cc45011e019c0868c470a0a312404480571e9e1404338931f008211fc9ae8c4301a21954625407f85c6023c622822700ae0eac06d806702261d5c0658111031601fa089cc4500ce023c623850100823d3c741812310461fec8ea84dd187a19541fe812905f9032e622806700ae023c44d8899188e0b8c28080411d0617dc06d8711044e1e543ab91db10ca0b5c0888099009e00b432a8c4b0196205c4238ce5269e50040d0872c81973114033808f188e14040208f4f1d0619c409187f51016137461e83fd27be04a49ae847f059600aa063c113019634b40638782823b036c08e412387de048c015812980ce311c0478c4500ae3a0c7a785010ce24c7c020935d08fe310c32a8c4b01a201b416d412380ce0fbc04780db188a311c38882e3044e3a0c7a785010ce22e04020935d17da310ca97819f04cd04760ce819b03dd035e751810d0591033e11c911f01a502ae03b8126801f)))) (q (q (ReplayFast.packedGroup 6 0x56006803b001a38f402680a303ae022c00a84fb00a619c4024808f059d03262bc8d16818b09dc01881bf0112434457740c38182293423a817a800b00140bf40c1800a2c2a05fc00504e502f600281328157001417040a5800a0b6201dc0050075028600282d0813f0014160409b800a09b204cc00504c102560028ea681270014ac34091800a095a042c005046101f600289e680f700145664071800a3032037c0050e4501a600280e880c700145f44061800a2e0a02fc00514c101560028b64809f00145e14043800a31ba013c0f100862034013878902cd010e02191cb008e01544068027272e059c89b947302ca12b409d804f0b2a49141b181df03d25aac1b1867f012e09dc16e82ab0352057c14481f50152017ca0f86190b1e1cac807404f8892010c0138167008e059409d8063226e4e5c406804f00c207a2031d2e92ac61962030d6ab0815013e224802702ce134c02391370546059400980432396013c32c93f10c8210ec176805702720a32027c36303bd010e8e58047004e09dc02184d30ca6013c6e7801328e605940ac813d243201848d7821903bd01862c0829f0551013e021865309aa003c8e5804700aa203401381fb0412018c0fe947306ce5aac4b7404382ce009e00291cb0086058c02a816109a613540ed800d009e009c2008dd907fe4b9c7248cd9056a44b4b57404f808620343c44043801a197c345868d27d2203432e8043037241c41eb4043808e5bca00ec0430476013c006806104060072030c04f041602cc07880430542013c02b800d014a080c06980a1043a2b8c030800f00d23ebc7df806f072a47943c6804b22be10fc213406f801a2f1403787f3174e53ac1ae836f05de3ed2037c70d174a0014130837306de071c7da852d222a52ba034c00503820034033822302a22f0c093854b16510186007800d03fe020a00ec04f003a0a84021938f1809013e02b804e80bf01c42559014809f54141508043009e017c10180d3246a292c05080cf181e1a9a02fc01d2a0a010c064805f2b5a48fc3728c651cc1017e00280c9003a5414027805f018a0a8402186bd024a4d540d592c30bf2163437686e307fe16ac632827b2a3e3982027c05f054e00240279505003a12b415080f1010640a482f803707d21f4c3939167000a020c062843f084e418c227906107ee3fe413d827d0129017e002804300be0294051804f2a0a03c401d82611bb248340338019173e0e7413e800080bf028c153804f2a0a007425682a1008603c402f820301a602840308005246a292c35390cb2586096417496d280bf001402780a32a0a017c01d8261073a376490682e280bf0a9c004804f003a12b4078805e80c3002402fc08320be418c01b898f28bd013e0028057009e028c153800904d203c4033805100be1ad401d405f80ae019c13480f114fe32ca027c01d099e013a028c7c10105013e002840d003a015c0258269008603c40278605250e034c6bc82bd045e0154345868d2b3e037a027d505081a11b400e8057009609a4150804301e2132405d865927e22be48f38641250a05f48cf846b0dce013c0648139130241a2027c04301e22be40699581247e0614a558be313a216bcadc404b800a0c02024c005018900e62c98038808b025c5744039a2ee0fa200fd14d064d007602b801f001e0034021865b0482190c00e855700710076006801d01a5007e15080430072011400f855928c20e4411d95ad0cbd007e00f803903a6155432e8e290c8659fa022c03914fe01040788083097e417a01cc04101e200e200fc04101e2493c00f85550a363f0c4df4039a452007a017c0051be9002e0ef8158801300247a28483200e00247a28269001603c47c4907b006a203482e804b00123d14134907b001612c4224909c8013002c838800b0012428c0178ec30d0e4172017c097200e002c0788f89214641eca2d80391d890026851800920f600bc82e84a3200e32e43ea883104f24ecc8438069001603c47c4802d1ba2165c2cc85790b6a1f4c0968801008e38bc224909d1a0a030c083804520da0124825813f1526339a024c2f9178a017ca8d8371175a1c4c08c4045801603c47c4804720660264145920305560db46e4808519ce113c0ae402f801241ec00580f11f1200b402390a3239601541329639200d0026017800920b900be198803e8017428c030945b009e41ec7e495490fa61c9c03d83cf00a23d14017800b04ca025c037950501de3e24061904b046e04c4392952d013640cc8478dbd0089002e030945b009e41ec7e495490fba1d0c7a2800b29ee401a005c05100c2516c027907b1f9255243ee874f0e863d1401780911f12012403e800b1d2e41b203dc05100f609ec04995051f11024e0278f4500c241ec7e480bf037a41b203dc06128b6013c83d8f45200e025c762406180120142024c04f009101460278fc91e8a41740c78066809f09a47e4907b097e3f2401b9265101a417413e9007009707c485140458136423c6b190868073167407d8103020e00b402782331c5e516c83d83cf1ba2213caa28e050e161f4c8ad8d2d048a05d49a7884b10a21eac0799189026a50ea012c1b901ee005e007865c800f02ac5704005804a005c003800506ca0dac01c806104d65a148e04039800e001400b836b01c60d9438e800504d601ec20b8e152c16) (q (ReplayFast.packedGroup 6 0x17dc06d803d004614fc67280050a96097c40b8823234202dc05a91b3111e223408e8865018e264201ece3d2899008e02780310bee00b402b8a3f00461e4c15d88648063001c594402da27a56b45e2402580020a0a011c04f1782006e40f801b23a9001e01180070a5a006c00681ad2b95006e2968905295e1a8410c4007809e02645d682d5000e028c012804900ea495c149801b289900965d6804f05aa001c0118dbb0132028c02480f52899001ea26800f0046572c0118905175a5134012804f05aa008c5e082270e2202641a394390f921d9400393811a6607cc05980670a5a2f0427d8197029e28a41798bbc800f001c0334025805a008e13b8bc1009e008c5d68d4523aa208c3e78025006200f45d6804f15be05a44f74023804637dca2640318046015c04c80a3001e2f140908048804b008c027809917821f7c5d682d50a320cc4057402397262f0402791d510461f3c04c8023175a0b5428c833d067e0094ad48277003e0a3c5d24025978a003c4e94023804600945e3800f06d253aa012c0232b1600ac95a8bc1009e2e948ea8819108a010a011cbc1009e475440c884510361eac0088031004a014c5e2937500460102029c41f009e19fc95a94872276010c73e827b29d5010e34b839923d900965e0804f23aa205c0128043178900961d480251781010e5aa8042806308f45aa803100871c7c1b1951e806308f41d48bc1009e475440b8bc5004b19942828693256a00445e0804f0e2209dc4e08a05138e17d407f805913a61a6c6a0854d13950046a1e8127001e00c45e0804f0132010c5d6822929ca208c3e780111a8a50e40128b3107262c944d48169067a2b4459182770ce60cc40b68a1b006f00dc00f402580622f04027809900862eb411494e510461f3ca1c83311a8a0b54029800f0cfe09dc01280af003e0a3c4f78015067a0e4c5c7402580622f04027809900862eb411494e510461f3ca1c8d4500a6003c256802515be0d4c4f7402596e21b8c377802480a700c45e0804f0132010c5d6822929ca208c3e7801100a6045c52a8d4528720cc4031800f055e08840b480af147d018e1988bc52bc20cfc51f80af14cd010e5e08053008614044bb40439c7a50f2008c01100632f0427f8bc5095a00b60078dba8023013c155805301322f040188bad010a08a428c9263024e000ea7288172366207c41185f7162e313c388854b04be46848ed8865005a50041b9837505ce000c00881890d060d6c8ac8d2c80632f0489f8053024e013c2fb83ab17821c4404c822723aa0b3412f91a11036205ca408b1700da1eac8d9858f23b621942df823d0b3a00c40218a3e806319fc9b895ad08820cc44c88031022a2b6a029c05323fa003c5e24053837612b45e0853d0aba059c02b816f1f8900f6147801e806f08e454940358156028a018c5b3111a223c413402f9782274c14a85052a762f12011c1fb2b39007e00e82a8802317dc06d82cd0756086c03540058bee0b3429f948080030014008880d0002007c01e93ad28b206fc00682b280230044224800580ae4994132848304ee0004002880d0112007400490451efe3fdc82d9057006a042425880a327a210448284011803e2f1413b880d00020224868926504ca120c002801d037e00c403187d30faa1ff44188023026203144dc84fd276200bc008905717aa190c565402f9f2206f48644011806e434400e80530021008e8549009214e41142ce837a803f203400080890906007433f8057012e416c7fb808d1efd001600f880d24ca47d433f82770002001489880630faa20c4897826517560224176859524160a1a00fc005175600f489781470046463c9858dbf1cc100164068001003a00f413b800524ca120c04380af1fd6022c00f80bb0136334c154904d25e20e4200fc01d012a0aa2002c80d22ea0074134803d0906007a000c02f000219fc00e880d04d200f49328483010e01c44e894eb241a3804a2c865927e2027c32081c30cfe00140518411057e144c33f8cfb13b501c67f5801f864e45bc00f8201041216042c3829900f602c2017c0010cfe00744068269007a09dc036864524ca02ec043865b29d60aa44e8802f04564bc405794b30bc214b412f89a080030074406803d04ee01c49328483010e022c04980bb178a01cc4e88cd3055251cc0a692f100020c14a3c4093901a499404580870906191400e803d04ee3a548fa82a9012a2eacb6781dd021609fc17280a10822024c0514095a2824bc40a184e08127024c04a834904a9022ea8d824280e300f4038823a80f716342188049288901c6038827d00f6003c4b1407b901a05dcacb826280e3015c13e880d00da53ac90691a51c02546c038820d0672036c03d8a2b23ad01ee5e2879f146901ce03d80af13a1018e04490d1037e00c492440538c32014a008cf8f002207d2029c0c907c901361a4806680870d8c141403384f600cc7d3403b8b1e01cc5f04015801a0cc400a803b241a31c201dd2ff002b0cc40069371002a31ac1a48be6802b0cc49b88015001a00ec0218475014601340558a00809b00ec006833126e22fd419b803b06624dc45d6403b802a00341a4833d174206541988353069200ec051800d009a02ac58c404d8ce60034347932d00c60a545988feb0bee08f43a84015801a022c07580150a02052201dc00d0075) (ReplayFast.packedGroup 6 0x5c8c3802903061a62006c00b000e00241b1865e8017001c00091e10016005420b400b800e09dc004800b0e3600141b4801f1816025c191803102d5002e32f800984ee001c00e8009247e00343be822d0dc61b9c00f95b70016032c02a400b800e002400e822d034e48fc3738e3d000200448f083690836232c024400980ae09dc0058023003a000403386531f06002435884ad082e290401c85b9247a33542d282f08017008c0008003095a09dc0038417002a003c02d8097000a019c1ae9467248a4fc405d86590c82007c027801904ee0114202803700150066003806700a20644282911d151100561b1835f000a3d5c04b400f800e006c0008023083611b400e800304ee003c132827b06ba08e4029804300ba0a6c00a898100a2069200ac07d13020412007c0070002008c00d841b08da105c001836927e224fc4c080208017018401685051519001e00c802b005e011c0198015001e47d491d93ad000e5b640b393051c52558c51d80010cba277c040943700f1001e00c802f00661944015801524763a540238277000208ec20b85a923c600ec005804d2dd20a64003403b80b200f4148803a8067009c017c057005e0004117402f80ae012c0158003003209dc000801d0d1a003c32e84170836190c0dc845500c6025c00280090082426ca2d802f0065018e13d8b388097006401582770002105c00f82b507fe0292015d0712452008e00e802a8017106c011800a8033258c00c4015804a005200cc0570032012c031816719a6197a031c0030096006401781be80970d9c00c81cd0cb500ce0008f0d1f8e3dbc7dd803326050066031800d0096000c00c904c80970d9c465804a80c709dc004800300c6000403480470892472c26984d50cb2009482c86412476007c8268cf10d6a50fc12d4069817616ba031c0271ada00741b380bb2d5e47a40c0806300020f5c037820e8057133c14e401980560e6c00c40638cbe133c0f2401180fe0042030c2ab017d017e15580bc80bb0934008405b8556016a02cc0fd0021015615580a680a703b4008404f85561292026c2ab25610116155809a80872d54008403d9b9e004201dd1bd002100d6127801080630adc0084017802e196a017c04102aa019a011d6ab009100861598082800f001c266902b13bd005604b800580ce005458480051bee4882002c021000a005471e802a8043008c00280150042000c1b4920d11cd008e58480672442005495a8011161203040118705000a019c10b8021005e05ec444888b01860a5c2968c5302ad00be71e8014805b01740544023804200545908067000a294c71e922080374ad4008400580422c3c00a80c101222c240c6889111263394947800500362bc200ac00300ce00641a4809100320084060818d161e2c2407080d52aee005468d4021801e2e7200dc17900232d8c493801115aa56b400c82c716c601540b982d5001e006c23a80210a3214b40118c530a324dbc5b44023801e006c0088ad50ce60d8450d868f02da004456a911f047200a2010c04d0005006e5b4817300aa2d040108b5d0a76475440c884500360e4c6a2401b96821a5c00d8c6d261100865a089270036008400c867107263514296853116c24d7405c84030d52478a010c02116be26d2010c4fb00cd006e033801b00422e1c00d802100462d040088ad504ee2e141568b37001a000c00f82df14be0a148c4839523f63bda011c01115aa50cc5c34021924e003c0088ad5015a0a9400dc6b100222b5400d822d004648349ba8020804708b40088ad526ea249a00dc01b005500860088ad506ba580200dcb4100362d8c947847502e5006e0088ad500d201844938363241a017c947847500a900461328b6302e62b54033850516ce006c01580111bee01dc001401b883a004602a8057003205cc1128ad50e26006c5b18475026e012400881e116cd00465b184750042146429d853116ba2d84033801116bd00861a9806680372da45b1800f124d005602b9265002a26642828b0d0ce20b6c1fe914504ba00d200ac05700363fac00c833b04ee594c28c801504262e7200dc18d0662006416a84750a32028c00a8ab109261bb49ef8048802b003429a40118ce2023a003c4a923c5001695a8af08007049ca26800f000a2eb45e0804f0006539c5e34003800e00140428bc1044e013c04c82770042004400480310036008c0018cdf0d6a19fc00a89d28047036c02785f7000e00140428bad1782089c93691b50bb608f40224021800e00145d68bc1009e1c4452a8a790bb648d40ea4011802200c400dc04f000a2eb4a1c87cb109a1f343aa809917821c446ac85db029620549a780210076274a008c011000e00145e0804f0036295453c89770442065427d825f14e24c84312401b8036001c0028085175a2f04113804f013249b43e687550062176c40a819513a5006e0038b29000e00140428bc1044e013c04c8003000a1af429683310022001c0028bad03564c2c5e3806712c623e45df809d0ce62e547778a2301cd00460088040800b00145e0801b13a6008cad68eb6804700144e98023009e2f0404c8ae90a0a385c5e28ba10e3e0d7c017401b8046013c5e0827723b208b400f828523b6006c3c94023800a001c5e08b31001e2f1428289a8800b00b402b8bc1044e013c388809904ee00242ec80310756))) (q (ReplayFast.packedGroup 2 0x59ca758025003600d4269965d2baa015c46690688017009c00440058012011c0028165012e05040328e6080130004158800b0012001c00683632602079c32f8241002e1c6c8ec805f0c8607e46ae8698801b002c0029265012e55044f5400b800e00240058363000209ec11c8053001a47640fb81f903f6) (q (ReplayFast.packedGroup 1 0x60008007000656b48e5800880070024003800b000a0094a758047226e004c001803f082e54042c5865880070024001800b000e00148fb8141027a) (ReplayFast.packedGroup 0 0x1c000800b2419)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34953 : (runProg 6 (evenMask 217) (s34953,get4 s34953 0) p34953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R Z7313 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z5011 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R (R Z5623 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2840 127),Z6336,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z167 u36 36),(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z7533 u88 88),(R Z167 u36 36)⟩,⟨(R u82 Z1010 82),Z5127,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2084,(R (R Z5796 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u44 Z3079 44),(R Z6504 u94 94),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z360,Z4802,(R Z7763 u116 116),Z360⟩,⟨(R Z1309 u18 18),(R (R Z5277 u38 38) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 Z2255 44),(R Z5975 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3264,(R Z6717 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z555 79),(R Z4913 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z5502,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6116 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3501,(R (R Z6948 u88 88) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7392 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R Z5041 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1886,Z1886⟩,⟨Z2881,(R Z6375 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4597 u38 38) u102 102),(R Z7562 u88 88),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5158 u38 38) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2128,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2128,Z2128⟩,⟨(R u127 Z3153 127),Z6547,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z397,(R Z4825 u90 90),Z397,Z397⟩,⟨Z1371,(R Z5309 u112 112),Z1371,Z1371⟩,⟨Z2338,Z6007,Z2338,Z2338⟩,⟨(R u127 Z3299 127),Z6769,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4933 u76 76) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1519,(R Z5520 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2632 113),Z6143,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3563,Z7025,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,Z7484,(R u65 Z66 65)⟩,⟨Z934,Z5060,Z934,Z934⟩,⟨Z1978,(R (R Z5719 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6412,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z7636 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨Z2154,(R Z5843 u112 112),Z2154,Z2154⟩,⟨(R u122 Z3208 122),Z6588,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4857,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R (R Z5445 u38 38) u102 102),Z1402,Z1402⟩,⟨Z2367,(R Z6048 u88 88),Z2367,Z2367⟩,⟨Z3357,(R Z6802 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z690,(R (R Z4967 u76 76) u90 90),Z690,Z690⟩,⟨Z1630,(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),Z1630,Z1630⟩,⟨(R u49 Z2719 49),Z6242,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3598,(R Z7088 u88 88),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R (R Z7513 u88 88) u94 94),(R u65 Z126 65)⟩,⟨(R Z967 u81 81),Z5099,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2022,Z5742,Z2022,Z2022⟩,⟨Z3018,Z6458,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z318 15),Z4763,(R Z7712 u94 94),(R u15 Z318 15)⟩,⟨Z1241,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1241,Z1241⟩,⟨Z2203,Z5878,Z2203,Z2203⟩,⟨(R u63 Z3247 63),(R Z6643 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z492,Z4891,Z492,Z492⟩,⟨Z1429,(R (R Z5476 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,Z6861,Z3420,Z3420⟩⟩,⟨⟨(R Z720 u94 94),(R Z4991 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5576 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6283 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3644,(R (R Z7125 u94 94) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3732,Z7320,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z5648 u112 112),Z1808,Z1808⟩,⟨(R u127 Z2849 127),Z6344,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z179,Z4121,(R Z7539 u88 88),Z179⟩,⟨(R Z1045 u22 22),(R Z5134 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2104,(R (R Z5800 u38 38) u102 102),Z2104,Z2104⟩,⟨(R Z3093 u58 58),(R (R Z6522 u94 94) u116 116),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z369,(R Z4809 u112 112),Z7828,Z369⟩,⟨(R (R Z1314 u18 18) u58 58),(R (R (R Z5281 u38 38) u102 102) u112 112),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5982,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3268 63),(R Z6728 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z573,(R (R Z4917 u76 76) u112 112),Z573,Z573⟩,⟨(R Z1496 u94 94),Z5506,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),Z6122,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,(R Z6957 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3769,(R (R Z7400 u88 88) u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z768 15),(R Z5045 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z5687,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2899,(R Z6388 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4613 u38 38) u102 102),Z7576,(R u65 Z233 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z5162 u38 38) u102 102),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2134,(R (R Z5816 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u127 Z3164 127),(R Z6558 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4835,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1389,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1389,Z1389⟩,⟨Z2345,(R Z6018 u116 116),Z2345,Z2345⟩,⟨Z3319,(R Z6776 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4952 u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6148,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3574,(R Z7057 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R (R Z7498 u88 88) u116 116),(R u65 Z70 65)⟩,⟨Z943,Z5066,Z943,Z943⟩,⟨Z1999,(R (R Z5723 u38 38) u102 102),Z1999,Z1999⟩,⟨(R u113 Z2953 113),Z6428,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4748 u76 76),(R Z7641 u94 94),(R u86 Z281 86)⟩,⟨Z1190,(R Z5189 u112 112),Z1190,Z1190⟩,⟨(R u122 Z2170 122),(R Z5853 u112 112),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3215 122),Z6596,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4870 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,Z5452,Z1406,Z1406⟩,⟨(R Z2373 u38 38),Z6055,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3375,(R Z6815 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z694,(R (R Z4973 u76 76) u90 90),Z694,Z694⟩,⟨(R Z1655 u94 94),(R Z5559 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6250 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,(R Z7093 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R (R Z7518 u88 88) u94 94),(R u65 Z130 65)⟩,⟨Z976,(R Z5103 u90 90),Z976,Z976⟩,⟨Z2028,(R Z5748 u112 112),Z2028,Z2028⟩,⟨(R u63 Z3036 63),Z6467,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4767,(R Z7719 u94 94),(R u79 Z334 79)⟩,⟨Z1274,(R Z5234 u90 90),Z1274,Z1274⟩,⟨(R Z2236 u108 108),Z5954,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3251 127),(R Z6662 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4898 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5480 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R Z6878 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4998 u76 76) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),(R Z5585 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u86 Z2783 86),(R Z6294 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3651,Z7154,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3745,(R Z7349 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1851 100),(R (R Z5654 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2859,(R Z6356 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4217 u38 38) u102 102),(R Z7546 u88 88),(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),(R (R Z5139 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2109,(R (R Z5804 u38 38) u102 102),Z2109,Z2109⟩,⟨Z3124,(R Z6528 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z378,(R Z4813 u90 90),Z378,Z378⟩,⟨Z1350,Z5292,Z1350,Z1350⟩,⟨Z2300,(R Z5988 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R Z6737 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4923 u76 76) u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1503,(R Z5510 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6130,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,Z6980,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R (R Z7408 u88 88) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5050 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1913,(R Z5694 u112 112),Z1913,Z1913⟩,⟨(R Z2909 u88 88),(R Z6394 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z244,(R Z4712 u112 112),(R Z7586 u94 94),Z244⟩,⟨Z1153,Z5172,Z1153,Z1153⟩,⟨(R u44 Z2138 44),(R Z5828 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3177,Z6563,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),(R Z4845 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5430 u90 90),Z1394,Z1394⟩,⟨Z2351,Z6023,Z2351,Z2351⟩,⟨Z3325,Z6791,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5538 u90 90) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6159 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3581,(R Z7071 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7503 u88 88),(R u1 Z92 1)⟩,⟨Z951,Z5071,Z951,Z951⟩,⟨Z2006,Z5732,Z2006,Z2006⟩,⟨(R u122 Z2994 122),Z6442,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u86 Z290 86),Z4753,(R Z7685 u116 116),(R u86 Z290 86)⟩,⟨Z1200,(R Z5208 u90 90),Z1200,Z1200⟩,⟨Z2180,Z5860,Z2180,Z2180⟩,⟨(R u63 Z3232 63),(R Z6618 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z471,(R (R Z4874 u38 38) u102 102),Z471,Z471⟩,⟨Z1410,Z5458,Z1410,Z1410⟩,⟨Z2384,Z6062,Z2384,Z2384⟩,⟨Z3392,(R Z6826 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z704,(R (R Z4977 u76 76) u90 90),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5566 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z6260,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,(R Z7115 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z149,Z3885,(R Z7523 u88 88),Z149⟩,⟨Z980,(R Z5109 u90 90),Z980,Z980⟩,⟨Z2039,Z5752,Z2039,Z2039⟩,⟨(R u127 Z3050 127),(R Z6483 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4775 u38 38) u102 102),(R (R Z7730 u94 94) u116 116),(R u79 Z343 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5249 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨(R u127 Z3255 127),Z6668,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4903,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1454,(R Z5490 u112 112),Z1454,Z1454⟩,⟨Z2478,Z6095,Z2478,Z2478⟩,⟨Z3458,(R Z6890 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,Z5605,Z1783,Z1783⟩,⟨Z2806,Z6302,Z2806,Z2806⟩,⟨Z3668,(R Z7167 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7360,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z5036 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5661,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2872,(R Z6363 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4517 u38 38) u102 102),(R Z7553 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),Z5145,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2115,(R (R Z5808 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u63 Z3136 63),Z6539,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z386,(R Z4819 u90 90),Z386,Z386⟩,⟨Z1364,Z5302,Z1364,Z1364⟩,⟨Z2319,Z5995,Z2319,Z2319⟩,⟨(R u127 Z3292 127),Z6764,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,(R (R (R Z4928 u38 38) u76 76) u102 102),Z618,Z618⟩,⟨Z1510,(R Z5516 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z6135,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3547,(R (R Z6989 u94 94) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R Z7442 u94 94),(R u65 Z62 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z5054 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R Z1920 u102 102),Z5706,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2926 49),(R Z6406 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4737 u76 76) u90 90),Z7628,(R Z268 u22 22)⟩,⟨(R Z1176 u88 88),Z5176,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z5838,Z2145,Z2145⟩,⟨(R Z3199 u58 58),Z6575,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4852,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,Z5440,Z1398,Z1398⟩,⟨Z2358,Z6038,Z2358,Z2358⟩,⟨Z3351,(R Z6796 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z669,(R Z4963 u76 76),Z669,Z669⟩,⟨Z1620,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1620,Z1620⟩,⟨Z2700,Z6234,Z2700,Z2700⟩,⟨Z3591,(R (R Z7084 u88 88) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7508 u88 88),(R u65 Z115 65)⟩,⟨Z963,Z5091,Z963,Z963⟩,⟨Z2013,Z5737,Z2013,Z2013⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),(R Z6452 u94 94),(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4759 u38 38) u102 102),(R Z7701 u94 94),(R u15 Z305 15)⟩,⟨(R Z1205 u22 22),Z5219,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2189,Z5867,Z2189,Z2189⟩,⟨(R u63 Z3238 63),Z6631,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z480,(R Z4885 u112 112),Z480,Z480⟩,⟨Z1414,Z5463,Z1414,Z1414⟩,⟨(R Z2397 u112 112),Z6068,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3412,(R (R Z6836 u94 94) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z712,(R Z4984 u76 76),Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5571 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,Z6272,Z2755,Z2755⟩,⟨Z3637,(R Z7120 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4067 u76 76) u90 90),(R (R Z7528 u88 88) u116 116),(R Z163 u36 36)⟩,⟨Z990,(R Z5114 u90 90),Z990,Z990⟩,⟨(R u100 Z2063 100),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3061 127),(R Z6494 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4782,(R Z7751 u116 116),Z353⟩,⟨Z1289,Z5262,Z1289,Z1289⟩,⟨(R u44 Z2248 44),Z5971,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3259 127),(R Z6702 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4908 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1469,Z5497,Z1469,Z1469⟩,⟨(R u49 Z2514 49),Z6108,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z6921 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z5007 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R (R Z5619 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2820 63),Z6311,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3686,(R (R Z7309 u88 88) u94 94),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7316 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R (R Z5624 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2841 127),(R Z6338 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z173,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7535 u88 88),Z173⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5129 u38 38) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2089,(R (R Z5797 u38 38) u102 102),Z2089,Z2089⟩,⟨Z3080,(R Z6512 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z364,(R (R Z4804 u38 38) u102 102),Z7764,Z364⟩,⟨(R (R Z1310 u18 18) u58 58),(R (R Z5278 u38 38) u102 102),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨(R u44 Z2258 44),(R Z5976 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3265 63),Z6719,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4914 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z5503 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6118,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R Z6949 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,Z7393,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z5042 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),(R (R Z5677 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2883,(R Z6378 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4600 u38 38) u102 102),(R (R Z7564 u88 88) u116 116),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5159 u38 38) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2130,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2130,Z2130⟩,⟨(R u127 Z3154 127),Z6548,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4827,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1376,(R Z5418 u90 90),Z1376,Z1376⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨(R Z3316 u112 112),Z6771,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4934 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1521 u22 22),(R Z5521 u90 90),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2633 113),Z6144,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3564,(R Z7031 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3817,(R Z7486 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z935,Z5061,Z935,Z935⟩,⟨Z1980,(R (R Z5720 u38 38) u102 102),Z1980,Z1980⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6416,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4744 u76 76),(R Z7637 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1187,(R Z5183 u112 112),Z1187,Z1187⟩,⟨Z2167,(R Z5847 u112 112),Z2167,Z2167⟩,⟨(R u122 Z3209 122),(R Z6590 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5449,Z1403,Z1403⟩,⟨(R Z2370 u38 38),Z6051,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3359,(R (R Z6803 u88 88) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z691,(R (R Z4968 u76 76) u90 90),Z691,Z691⟩,⟨Z1631,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,(R Z7089 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R (R Z7514 u88 88) u94 94),(R u65 Z127 65)⟩,⟨(R Z969 u81 81),Z5100,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2024,Z5744,Z2024,Z2024⟩,⟨(R u63 Z3024 63),Z6459,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4764 u112 112),(R Z7714 u94 94),(R u15 Z320 15)⟩,⟨Z1259,(R Z5228 u90 90),Z1259,Z1259⟩,⟨Z2204,Z5890,Z2204,Z2204⟩,⟨(R u127 Z3248 127),(R Z6644 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z503,Z4892,Z503,Z503⟩,⟨Z1438,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R Z6866 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5577 u90 90) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6284 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3645,(R Z7126 u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7332 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z5649 u112 112),Z1817,Z1817⟩,⟨(R u127 Z2850 127),(R Z6350 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z180 100),Z4123,(R Z7542 u88 88),(R u100 Z180 100)⟩,⟨(R Z1046 u22 22),Z5135,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,(R (R Z5801 u38 38) u102 102),Z2105,Z2105⟩,⟨(R u122 Z3101 122),(R (R Z6523 u94 94) u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z372,Z4810,(R Z7849 u116 116),Z372⟩,⟨Z1341,(R (R Z5282 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5983,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3269 63),Z6732,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4919 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1497 u94 94),Z5507,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),Z6123,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,(R Z6971 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7401 u88 88),Z35⟩,⟨(R u79 Z786 79),(R Z5046 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,(R Z5689 u112 112),Z1897,Z1897⟩,⟨(R Z2906 u116 116),(R (R Z6390 u88 88) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4615 u38 38) u102 102),(R Z7581 u94 94),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z5163 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2135,(R Z5819 u112 112),Z2135,Z2135⟩,⟨(R u127 Z3165 127),(R Z6559 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4836,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1390,(R Z5424 u90 90),Z1390,Z1390⟩,⟨Z2347,(R Z6019 u116 116),Z2347,Z2347⟩,⟨Z3320,Z6777,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R Z4953 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),Z6155,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3575,(R Z7065 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3828,(R Z7499 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z948,Z5068,Z948,Z948⟩,⟨Z2001,(R (R Z5724 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u113 Z2956 113),Z6436,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,(R Z4749 u76 76),Z7646,Z284⟩,⟨Z1191,Z5190,Z1191,Z1191⟩,⟨Z2171,(R Z5857 u112 112),Z2171,Z2171⟩,⟨Z3217,Z6604,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4871 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5453,Z1407,Z1407⟩,⟨(R Z2374 u38 38),Z6056,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3376,Z6816,Z3376,Z3376⟩⟩,⟨⟨Z695,(R (R Z4974 u76 76) u90 90),Z695,Z695⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5560 u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2738 113),(R Z6252 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R Z7107 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R (R (R Z7519 u88 88) u94 94) u116 116),Z139⟩,⟨Z977,(R Z5104 u90 90),Z977,Z977⟩,⟨Z2029,(R Z5749 u112 112),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6470,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4769,(R Z7721 u94 94),(R u79 Z335 79)⟩,⟨Z1277,Z5236,Z1277,Z1277⟩,⟨(R Z2237 u108 108),Z5955,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3252 127),(R Z6663 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4899 u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5484 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,Z6879,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),(R Z4999 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1753 100),(R (R Z5589 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u86 Z2788 86),(R Z6296 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3661,(R Z7155 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R (R Z7350 u94 94) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R Z5029 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1857 100),Z5656,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2860,(R (R Z6358 u88 88) u94 94),Z2860,Z2860⟩⟩,⟨⟨Z194,(R (R Z4219 u38 38) u102 102),(R Z7548 u88 88),Z194⟩,⟨(R u86 Z1053 86),Z5141,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,(R (R Z5805 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u63 Z3125 63),Z6535,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z379,(R Z4814 u90 90),Z379,Z379⟩,⟨Z1351,(R Z5294 u112 112),Z1351,Z1351⟩,⟨Z2312,Z5990,Z2312,Z2312⟩,⟨(R u63 Z3273 63),Z6744,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4924 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1504,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,(R Z6982 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R Z7409 u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5051 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1917,Z5697,Z1917,Z1917⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6396 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z247,(R Z4733 u76 76),Z7593,Z247⟩,⟨Z1154,Z5173,Z1154,Z1154⟩,⟨(R u44 Z2140 44),(R Z5833 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3185,Z6564,Z3185,Z3185⟩⟩,⟨⟨(R u1 Z415 1),Z4846,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,Z5431,Z1395,Z1395⟩,⟨Z2352,Z6024,Z2352,Z2352⟩,⟨Z3326,(R Z6793 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),(R Z4958 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6160 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3585,Z7080,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R Z7504 u88 88),(R u1 Z101 1)⟩,⟨Z952,Z5072,Z952,Z952⟩,⟨Z2007,(R Z5734 u112 112),Z2007,Z2007⟩,⟨(R u122 Z2997 122),Z6444,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4754 u90 90),(R Z7693 u94 94),(R Z295 u102 102)⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨(R u122 Z2181 122),Z5862,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3233 63),(R Z6620 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z472,(R (R Z4875 u38 38) u102 102),Z472,Z472⟩,⟨Z1411,(R Z5460 u112 112),Z1411,Z1411⟩,⟨Z2393,Z6063,Z2393,Z2393⟩,⟨Z3395,(R Z6829 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z706,(R (R Z4978 u76 76) u90 90),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5567 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6262,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,Z7116,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,Z3886,(R Z7524 u88 88),Z152⟩,⟨Z987,(R Z5110 u90 90),Z987,Z987⟩,⟨Z2040,(R (R Z5789 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u127 Z3051 127),(R Z6484 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4777,Z7739,(R u79 Z344 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5251,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2243 44),Z5966,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3256 127),(R Z6691 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4904 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1455,Z5491,Z1455,Z1455⟩,⟨(R u49 Z2509 49),Z6096,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,Z6897,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R Z5004 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),Z5606,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6306 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3670,Z7168,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7375,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z5037 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5662,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2875,(R Z6364 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4519 u38 38) u102 102),(R (R Z7554 u88 88) u116 116),(R u1 Z201 1)⟩,⟨Z1063,Z5146,Z1063,Z1063⟩,⟨Z2116,(R (R Z5809 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u63 Z3140 63),Z6540,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z390,(R Z4820 u90 90),Z390,Z390⟩,⟨Z1366,(R Z5303 u112 112),Z1366,Z1366⟩,⟨Z2326,Z5996,Z2326,Z2326⟩,⟨(R u127 Z3294 127),(R Z6765 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4930 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1512,(R (R Z5517 u90 90) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3551,(R Z6990 u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,Z7449,(R u65 Z63 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5056 u76 76),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1922 u102 102),Z5707,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6407 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4738 u76 76),(R Z7630 u116 116),(R Z269 u38 38)⟩,⟨(R Z1177 u88 88),Z5177,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2147 44),(R Z5839 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3200 u58 58),Z6579,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,Z5441,Z1399,Z1399⟩,⟨Z2360,Z6040,Z2360,Z2360⟩,⟨Z3352,(R Z6798 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z671,(R Z4964 u76 76),Z671,Z671⟩,⟨Z1621,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1621,Z1621⟩,⟨(R u49 Z2701 49),Z6236,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3593,(R Z7085 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R (R Z7509 u88 88) u116 116),(R u65 Z116 65)⟩,⟨(R Z964 u81 81),(R (R Z5093 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2015,(R Z5739 u112 112),Z2015,Z2015⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z6454,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4760,(R Z7703 u94 94),(R u15 Z308 15)⟩,⟨(R Z1208 u22 22),(R Z5222 u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2191 44),(R Z5869 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3239 63),Z6632,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z481,Z4886,Z481,Z481⟩,⟨Z1418,(R (R Z5473 u38 38) u102 102),Z1418,Z1418⟩,⟨(R (R Z2398 u102 102) u112 112),Z6071,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3413,(R Z6837 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z715,(R (R Z4987 u76 76) u112 112),Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5572 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,Z6278,Z2764,Z2764⟩,⟨Z3639,(R Z7121 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4077 u76 76),(R Z7529 u88 88),(R Z164 u36 36)⟩,⟨(R u82 Z998 82),Z5116,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u100 Z2075 100),(R (R Z5793 u38 38) u102 102),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3062 127),(R Z6495 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R Z4799 u90 90),Z7752,Z354⟩,⟨Z1291,(R Z5264 u112 112),Z1291,Z1291⟩,⟨(R u44 Z2249 44),Z5972,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3260 127),(R Z6704 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4909 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z5498,Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6110,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R Z6929 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5008 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z5620 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u63 Z2826 63),Z6312,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3688,(R Z7310 u88 88),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R (R Z7317 u88 88) u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),(R Z5639 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2846 127),(R Z6340 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4093 u76 76),(R (R Z7536 u88 88) u116 116),(R u100 Z174 100)⟩,⟨Z1023,Z5131,Z1023,Z1023⟩,⟨Z2095,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2095,Z2095⟩,⟨(R u44 Z3088 44),(R Z6518 u94 94),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z365,Z4806,(R Z7766 u116 116),Z365⟩,⟨(R Z1311 u58 58),(R (R Z5279 u38 38) u102 102),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u44 Z2261 44),Z5978,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3266 63),(R Z6720 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4915 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),(R Z5504 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),Z6119,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,(R Z6955 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7395 u116 116),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R (R Z5043 u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R (R Z5678 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2884,(R Z6380 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4605 u38 38) u102 102) u112 112),(R Z7567 u94 94),(R u65 Z227 65)⟩,⟨(R u86 Z1112 86),(R (R Z5160 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2131,(R (R Z5814 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u127 Z3162 127),Z6555,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z401,(R (R Z4829 u38 38) u102 102),Z401,Z401⟩,⟨Z1377,(R Z5419 u90 90),Z1377,Z1377⟩,⟨Z2343,Z6015,Z2343,Z2343⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R Z4935 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6146,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7032,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7489 u88 88),(R u65 Z68 65)⟩,⟨Z940,Z5062,Z940,Z940⟩,⟨Z1989,(R (R (R Z5721 u38 38) u102 102) u112 112),Z1989,Z1989⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6420,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z275,(R Z4745 u76 76),(R Z7639 u94 94),Z275⟩,⟨Z1188,(R Z5187 u112 112),Z1188,Z1188⟩,⟨(R u122 Z2168 122),(R Z5849 u112 112),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3211,(R Z6592 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4868 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z5450 u112 112),Z1404,Z1404⟩,⟨Z2371,Z6052,Z2371,Z2371⟩,⟨Z3372,(R Z6804 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z692,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z692,Z692⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2731 113),Z6246,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R Z7091 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z7515 u88 88) u94 94),(R u65 Z128 65)⟩,⟨Z970,Z5101,Z970,Z970⟩,⟨Z2025,Z5746,Z2025,Z2025⟩,⟨(R u63 Z3025 63),Z6460,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4765,(R (R Z7715 u94 94) u116 116),(R u79 Z328 79)⟩,⟨Z1260,(R (R Z5231 u90 90) u112 112),Z1260,Z1260⟩,⟨Z2229,Z5918,Z2229,Z2229⟩,⟨(R u127 Z3249 127),Z6659,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4893,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5478 u38 38) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,Z6867,Z3434,Z3434⟩⟩,⟨⟨(R Z722 u94 94),(R Z4995 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5581 u90 90) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6286,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3647,Z7135,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z7340 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1845 100),Z5650,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2852 127),(R Z6352 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4197 u90 90),(R (R Z7543 u88 88) u116 116),(R u100 Z183 100)⟩,⟨(R Z1048 u22 22),Z5136,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,(R (R Z5802 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u122 Z3110 122),(R (R Z6524 u94 94) u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z376,Z4811,Z376,Z376⟩,⟨Z1343,(R (R Z5283 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5984,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3270 63),(R Z6734 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4920 u76 76),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1499,Z5508,Z1499,Z1499⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6124,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3524,Z6975,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R Z7402 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R (R Z5047 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,Z5691,Z1911,Z1911⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6391 u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4616 u38 38) u102 102),(R Z7584 u94 94),(R u65 Z238 65)⟩,⟨Z1130,(R (R Z5164 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2136,(R Z5824 u112 112),Z2136,Z2136⟩,⟨(R u127 Z3166 127),(R Z6560 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4840 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1392,(R (R Z5427 u90 90) u112 112),Z1392,Z1392⟩,⟨Z2348,(R Z6020 u116 116),Z2348,Z2348⟩,⟨Z3321,(R Z6779 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R Z4954 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,Z6156,Z2665,Z2665⟩,⟨Z3578,Z7066,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7501 u88 88) u94 94),Z88⟩,⟨Z949,(R Z5069 u112 112),Z949,Z949⟩,⟨Z2002,(R Z5728 u112 112),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6438 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4750 u76 76),Z7648,(R u86 Z285 86)⟩,⟨Z1192,Z5191,Z1192,Z1192⟩,⟨(R u122 Z2172 122),(R Z5858 u112 112),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3220 122),Z6608,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z455,(R (R (R Z4872 u38 38) u102 102) u112 112),Z455,Z455⟩,⟨Z1408,(R (R Z5455 u38 38) u102 102),Z1408,Z1408⟩,⟨Z2380,(R Z6058 u94 94),Z2380,Z2380⟩,⟨Z3378,(R Z6818 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z697,(R (R (R Z4975 u76 76) u90 90) u112 112),Z697,Z697⟩,⟨(R Z1657 u88 88),(R Z5561 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),Z6254,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,Z7108,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R (R Z7520 u88 88) u94 94),Z141⟩,⟨Z978,(R (R (R Z5106 u38 38) u90 90) u102 102),Z978,Z978⟩,⟨Z2030,Z5750,Z2030,Z2030⟩,⟨(R u127 Z3045 127),Z6480,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4770 u90 90),(R (R Z7727 u94 94) u116 116),(R u79 Z340 79)⟩,⟨Z1280,(R (R Z5238 u38 38) u102 102),Z1280,Z1280⟩,⟨(R Z2238 u108 108),Z5956,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3253 127),(R Z6664 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4900 u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1447,Z5485,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,(R Z6881 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z731 15),(R Z5000 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5599 u38 38) u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u86 Z2794 86),Z6298,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3665,Z7156,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7351 u94 94),(R u65 Z19 65)⟩,⟨Z758,(R Z5034 u76 76),Z758,Z758⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5659 u112 112),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2863,(R (R Z6360 u88 88) u94 94),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z195 1),(R Z4356 u112 112),(R (R Z7549 u88 88) u116 116),(R u1 Z195 1)⟩,⟨(R u86 Z1057 86),Z5143,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2112,(R (R Z5806 u38 38) u102 102),Z2112,Z2112⟩,⟨(R u63 Z3127 63),Z6536,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,(R Z4815 u90 90),Z380,Z380⟩,⟨Z1362,(R Z5299 u112 112),Z1362,Z1362⟩,⟨Z2313,Z5991,Z2313,Z2313⟩,⟨(R u63 Z3274 63),(R Z6745 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4925 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1506,(R Z5514 u90 90),Z1506,Z1506⟩,⟨Z2594,Z6132,Z2594,Z2594⟩,⟨Z3543,(R Z6985 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R Z7423 u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5052 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5702 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6402,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z249,(R Z4734 u76 76),Z7595,Z249⟩,⟨Z1167,(R Z5174 u112 112),Z1167,Z1167⟩,⟨Z2141,(R Z5834 u112 112),Z2141,Z2141⟩,⟨Z3197,Z6571,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z423 1),Z4847,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1396,Z5432,Z1396,Z1396⟩,⟨Z2354,Z6031,Z2354,Z2354⟩,⟨Z3327,(R Z6794 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),(R Z4960 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5540 u90 90),Z1606,Z1606⟩,⟨(R Z2672 u36 36),Z6163,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3586,(R Z7082 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7505 u88 88),(R u1 Z103 1)⟩,⟨Z960,(R Z5088 u90 90),Z960,Z960⟩,⟨Z2009,Z5735,Z2009,Z2009⟩,⟨(R u122 Z3003 122),(R Z6450 u94 94),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z300,Z4755,(R Z7695 u94 94),Z300⟩,⟨Z1202,(R (R Z5213 u38 38) u102 102),Z1202,Z1202⟩,⟨(R u122 Z2182 122),(R Z5863 u112 112),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3235 63),Z6623,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z475,Z4880,Z475,Z475⟩,⟨Z1412,Z5461,Z1412,Z1412⟩,⟨(R (R Z2395 u102 102) u112 112),Z6064,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3397,(R Z6832 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z708,(R Z4980 u76 76),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5568 u90 90) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z6264,Z2750,Z2750⟩,⟨Z3633,(R Z7118 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z153,(R Z4036 u112 112),(R Z7525 u88 88),Z153⟩,⟨Z988,(R (R Z5111 u90 90) u112 112),Z988,Z988⟩,⟨Z2050,(R (R Z5790 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u127 Z3056 127),Z6486,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4780 u112 112),Z7744,(R u79 Z346 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5254 u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2245 44),Z5967,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3257 127),(R Z6692 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4906 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1456,(R Z5495 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2510 49),Z6106,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z6899,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z741 15),(R Z5005 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z5607,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6308 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,(R Z7170 u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7381,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z5038 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5673 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2878,(R Z6368 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4593 u38 38) u102 102),(R Z7555 u88 88),(R u1 Z213 1)⟩,⟨Z1069,Z5147,Z1069,Z1069⟩,⟨Z2121,(R (R Z5810 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u127 Z3151 127),Z6543,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z392,(R (R Z4822 u90 90) u112 112),Z392,Z392⟩,⟨Z1369,Z5306,Z1369,Z1369⟩,⟨Z2327,Z6000,Z2327,Z2327⟩,⟨(R u127 Z3295 127),Z6767,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4931 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1513,(R Z5518 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2598 49),Z6139,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,Z6999,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3811,Z7451,(R u82 (R u65 Z64 65) 82)⟩,⟨Z917,Z5058,Z917,Z917⟩,⟨Z1923,(R (R Z5717 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6410,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4739 u76 76),(R Z7633 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z5179 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2149 44),Z5840,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3201,Z6580,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z437 65),(R Z4855 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z5442,Z1400,Z1400⟩,⟨Z2361,Z6044,Z2361,Z2361⟩,⟨Z3353,(R Z6799 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z688,(R Z4965 u76 76),Z688,Z688⟩,⟨Z1627,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1627,Z1627⟩,⟨(R u49 Z2706 49),(R Z6238 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z7086 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R Z7510 u88 88),(R u65 Z117 65)⟩,⟨(R Z965 u81 81),Z5097,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2016,Z5740,Z2016,Z2016⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),Z6455,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4761,(R Z7708 u94 94),(R u15 Z309 15)⟩,⟨Z1235,(R Z5223 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2193 44),(R Z5870 u112 112),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3241 63),Z6639,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z483,Z4888,Z483,Z483⟩,⟨Z1425,(R (R Z5474 u38 38) u102 102),Z1425,Z1425⟩,⟨(R (R Z2400 u102 102) u112 112),Z6072,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3417,(R Z6845 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z718 u94 94),(R Z4988 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5573 u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),Z6280,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3641,(R Z7122 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4079 u76 76),(R Z7531 u88 88),(R Z165 u36 36)⟩,⟨(R u82 Z999 82),(R (R Z5118 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5794 u38 38) u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3063 127),(R Z6496 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z356,Z4800,Z7755,Z356⟩,⟨Z1294,Z5265,Z1294,Z1294⟩,⟨(R u44 Z2252 44),(R Z5973 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3261 127),Z6713,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4910 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5499 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R Z6114 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,Z6930,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R Z5009 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2834 127),Z6320,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R Z7311 u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R Z7318 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1801 100),(R Z5647 u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2847 127),Z6342,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4116 u76 76),(R Z7537 u88 88),(R u100 Z177 100)⟩,⟨(R Z1044 u22 22),Z5133,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2096,(R (R Z5799 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u44 Z3091 44),(R Z6520 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z366,Z4807,Z7821,Z366⟩,⟨(R (R Z1313 u18 18) u58 58),(R (R Z5280 u38 38) u102 102),(R (R Z1313 u18 18) u58 58),(R (R Z1313 u18 18) u58 58)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5980,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3267 63),Z6727,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4916 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1495 u94 94),(R Z5505 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z6120,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R (R Z6956 u88 88) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R Z7399 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z5044 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),(R (R Z5679 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2888,(R Z6387 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z7575 u116 116),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2133,(R (R Z5815 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u127 Z3163 127),Z6556,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4834 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1388,(R Z5420 u90 90),Z1388,Z1388⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨Z3318,Z6775,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R Z4936 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5528 u90 90) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R Z7054 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3826,(R Z7494 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z941,(R (R Z5064 u38 38) u102 102),Z941,Z941⟩,⟨Z1990,(R (R Z5722 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6423,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4747 u76 76) u112 112),(R (R Z7640 u94 94) u116 116),(R u86 Z276 86)⟩,⟨Z1189,(R Z5188 u112 112),Z1189,Z1189⟩,⟨Z2169,Z5851,Z2169,Z2169⟩,⟨(R u122 Z3214 122),Z6595,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4869 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,Z5451,Z1405,Z1405⟩,⟨(R Z2372 u38 38),Z6054,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3373,(R Z6807 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z693,(R (R Z4971 u76 76) u90 90),Z693,Z693⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z5558 u38 38) u90 90) u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2732 113),Z6248,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,(R (R Z7092 u88 88) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R (R Z7516 u88 88) u94 94),(R u65 Z129 65)⟩,⟨Z975,(R Z5102 u90 90),Z975,Z975⟩,⟨Z2027,(R Z5747 u112 112),Z2027,Z2027⟩,⟨(R u63 Z3031 63),Z6464,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4766,(R Z7716 u94 94),(R u79 Z331 79)⟩,⟨Z1273,(R Z5232 u90 90),Z1273,Z1273⟩,⟨Z2230,(R Z5942 u116 116),Z2230,Z2230⟩,⟨(R u127 Z3250 127),Z6660,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4895,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5479 u38 38) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6088,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,Z6872,Z3437,Z3437⟩⟩,⟨⟨(R Z723 u94 94),(R Z4996 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1736 u36 36),(R (R Z5583 u90 90) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6288,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3649,Z7150,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3742,(R Z7343 u94 94),(R u1 Z10 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),Z5652,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2855,(R Z6354 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u100 Z186 100),(R Z4199 u90 90),(R Z7544 u88 88),(R u100 Z186 100)⟩,⟨(R u86 Z1051 86),Z5137,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2108,Z2108⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6526 u94 94),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z377,Z4812,Z377,Z377⟩,⟨Z1349,(R (R Z5284 u38 38) u102 102),Z1349,Z1349⟩,⟨Z2295,(R Z5986 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3271 63),Z6736,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,(R Z4922 u76 76),Z579,Z579⟩,⟨Z1501,(R Z5509 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2542 49),(R Z6128 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3525,(R Z6979 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R Z7407 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z5049 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1912,Z5692,Z1912,Z1912⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6393 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4688,(R (R Z7585 u94 94) u116 116),(R u65 Z239 65)⟩,⟨Z1150,(R Z5168 u112 112),Z1150,Z1150⟩,⟨(R u44 Z2137 44),Z5827,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3175,Z6562,Z3175,Z3175⟩⟩,⟨⟨Z406,Z4843,Z406,Z406⟩,⟨Z1393,(R Z5428 u90 90),Z1393,Z1393⟩,⟨Z2349,Z6022,Z2349,Z2349⟩,⟨Z3324,(R Z6790 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),(R Z4955 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5535 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6158 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3579,(R Z7068 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7502 u88 88),(R u1 Z91 1)⟩,⟨Z950,Z5070,Z950,Z950⟩,⟨Z2004,Z5730,Z2004,Z2004⟩,⟨(R u122 Z2992 122),(R Z6440 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u86 Z287 86),Z4751,Z7674,(R u86 Z287 86)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R u122 Z2179 122),(R Z5859 u112 112),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3227 u94 94),Z6616,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z459,(R (R Z4873 u38 38) u102 102),Z459,Z459⟩,⟨Z1409,Z5457,Z1409,Z1409⟩,⟨Z2381,(R Z6060 u94 94),Z2381,Z2381⟩,⟨Z3380,Z6822,Z3380,Z3380⟩⟩,⟨⟨Z702,(R (R Z4976 u76 76) u90 90),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5562 u90 90) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6256,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z7112,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z147,Z3882,(R Z7522 u88 88),Z147⟩,⟨Z979,(R Z5108 u90 90),Z979,Z979⟩,⟨Z2038,Z5751,Z2038,Z2038⟩,⟨(R u127 Z3049 127),(R Z6482 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4773,(R Z7728 u94 94),(R u79 Z341 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5245,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),Z5959,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3254 127),Z6667,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4901,Z512,Z512⟩,⟨Z1452,Z5486,Z1452,Z1452⟩,⟨(R u44 Z2465 44),Z6094,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3456,(R Z6887 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),(R Z5001 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5604 u112 112),Z1765,Z1765⟩,⟨(R (R Z2800 u102 102) u114 114),Z6300,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3666,Z7161,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7359 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z5035 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5660,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2871,(R Z6362 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z199 1),(R Z4375 u90 90),(R Z7550 u88 88),(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),(R Z5144 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2113,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2113,Z2113⟩,⟨(R u63 Z3128 63),Z6538,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z383,(R (R (R Z4817 u38 38) u90 90) u102 102),Z383,Z383⟩,⟨Z1363,Z5301,Z1363,Z1363⟩,⟨Z2318,Z5992,Z2318,Z2318⟩,⟨(R u127 Z3291 127),Z6746,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z586,(R Z4926 u76 76),Z586,Z586⟩,⟨Z1507,(R Z5515 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2595 49),Z6134,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3546,(R Z6988 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7440 u94 94),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5053 u76 76) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5704 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,Z6404,Z2912,Z2912⟩⟩,⟨⟨Z258,(R Z4736 u76 76),Z7616,Z258⟩,⟨Z1168,Z5175,Z1168,Z1168⟩,⟨Z2143,Z5835,Z2143,Z2143⟩,⟨(R Z3198 u58 58),Z6572,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4850 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1397,(R Z5439 u112 112),Z1397,Z1397⟩,⟨Z2355,Z6032,Z2355,Z2355⟩,⟨Z3328,(R (R Z6795 u88 88) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4962 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1617,(R Z5541 u90 90),Z1617,Z1617⟩,⟨(R Z2673 u36 36),Z6164,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3589,(R Z7083 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7506 u88 88),(R u1 Z104 1)⟩,⟨Z961,Z5090,Z961,Z961⟩,⟨Z2010,Z5736,Z2010,Z2010⟩,⟨(R u122 (R Z3012 u114 114) 122),(R Z6451 u94 94),(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨(R u15 Z302 15),Z4757,(R Z7698 u94 94),(R u15 Z302 15)⟩,⟨(R Z1203 u22 22),(R Z5218 u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2184 u108 108),(R Z5864 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3237 63),Z6624,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z478,Z4881,Z478,Z478⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨(R (R Z2396 u102 102) u112 112),Z6067,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3399,(R Z6835 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z710,(R (R (R Z4982 u38 38) u76 76) u102 102),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5569 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z6268,Z2753,Z2753⟩,⟨Z3635,(R Z7119 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4065 u76 76) u90 90),(R Z7527 u88 88),Z158⟩,⟨Z989,(R Z5112 u90 90),Z989,Z989⟩,⟨(R u100 Z2062 100),(R (R Z5791 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3057 127),Z6488,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4781,Z7746,Z349⟩,⟨(R Z1287 u81 81),(R (R Z5259 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2246 44),Z5968,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3258 127),Z6696,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4907 u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1468,Z5496,Z1468,Z1468⟩,⟨(R u49 Z2511 49),Z6107,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,(R Z6918 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),(R Z5006 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R (R Z5618 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,(R Z7308 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7386,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z5039 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,(R (R Z5674 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2880,(R Z6372 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4595 u38 38) u102 102),(R (R Z7561 u88 88) u116 116),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),(R (R Z5157 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2122,Z2122⟩,⟨(R u127 Z3152 127),Z6546,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z394,(R Z4823 u90 90),Z394,Z394⟩,⟨Z1370,(R Z5308 u112 112),Z1370,Z1370⟩,⟨Z2330,Z6003,Z2330,Z2330⟩,⟨(R u127 Z3297 127),(R Z6768 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4932 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R Z5519 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6140,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,Z7020,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,Z7477,(R u65 Z65 65)⟩,⟨Z922,(R Z5059 u90 90),Z922,Z922⟩,⟨Z1977,(R (R Z5718 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6411,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4740 u76 76),(R Z7635 u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z5181,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2151 44),Z5841,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3203 u58 58),Z6587,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4856,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5443,Z1401,Z1401⟩,⟨Z2364,(R Z6046 u88 88),Z2364,Z2364⟩,⟨Z3355,(R Z6800 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z689,(R (R Z4966 u76 76) u90 90),Z689,Z689⟩,⟨Z1629,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6240 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R Z7087 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R (R Z7512 u88 88) u94 94),(R u65 Z118 65)⟩,⟨(R Z966 u81 81),(R Z5098 u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2019,Z5741,Z2019,Z2019⟩,⟨(R u122 (R (R Z3017 u90 90) u114 114) 122),Z6456,(R u122 (R (R Z3017 u90 90) u114 114) 122),(R u122 (R (R Z3017 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u15 Z315 15),Z4762,(R Z7710 u94 94),(R u15 Z315 15)⟩,⟨Z1236,(R Z5224 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2197 44),Z5872,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3244 63),Z6640,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z484,(R Z4890 u112 112),Z484,Z484⟩,⟨Z1427,(R (R Z5475 u38 38) u102 102),Z1427,Z1427⟩,⟨Z2401,Z6075,Z2401,Z2401⟩,⟨Z3418,Z6846,Z3418,Z3418⟩⟩,⟨⟨Z719,(R Z4989 u76 76),Z719,Z719⟩,⟨Z1712,(R Z5574 u90 90),Z1712,Z1712⟩,⟨(R Z2775 u22 22),(R Z6282 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3642,(R Z7124 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7532 u88 88),(R Z166 u36 36)⟩,⟨Z1004,Z5126,Z1004,Z1004⟩,⟨Z2083,(R (R Z5795 u38 38) u102 102),Z2083,Z2083⟩,⟨Z3071,(R Z6500 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z359,Z4801,Z7757,Z359⟩,⟨Z1300,Z5266,Z1300,Z1300⟩,⟨(R u44 Z2254 44),(R Z5974 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3263 127),Z6715,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z5500,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6115 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z6947 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R Z5010 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),(R (R Z5622 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2837 127),Z6328,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,(R Z7312 u88 88),Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34953 ok34953)
