import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 891820483057057828) (lf 57349)) (node (lf 129205167055019) (lf 16912769148) (lf 9003002015344788996178) (lf 129205167055019)) (node (lf 14027399367) (lf 13422395464) (lf 14027399367) (lf 14027399367)) (node (lf 62129453998121) (lf 1004418179181199434) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 3490127) (lf 7231952432688632627242) (lf 13624500363)) (node (lf 7852236857) (lf 102265050841116) (lf 7852236857) (lf 7852236857)) (node (lf 44535523156041) (lf 76972189450252) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 3959660571) (lf 3441023) (lf 127557308317776) (lf 3959660571)) (node (lf 103916399583387) (lf 11274911784) (lf 103916399583387) (lf 103916399583387)) (node (lf 134154714497220) (lf 122608163455012) (lf 134154714497220) (lf 134154714497220)) (node (lf 9150697582724241866934) (lf 11140382740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564815) (lf 1080963977066709046) (lf 9003056044246666379320) (lf 1564815)) (node (lf 869299194305118368) (lf 9298276000423524368428) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 138553297895580) (lf 1564780) (lf 138553297895580) (lf 138553297895580)) (node (lf 1007735) (lf 115455969345556) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597575) (lf 3391789) (lf 114355115524132) (lf 1597575)) (node (lf 59926403915789) (lf 954855485616750608) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206509461643) (lf 9150666034429723279432) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905372803273) (lf 114356457824336) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3514795) (lf 127555295051826) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 1134992876326453276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16107839688) (lf 76972190007308) (lf 16107839688) (lf 16107839688)) (node (lf 140753663492304) (lf 8117396131735627300876) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 15944730714125) (lf 756694358065217564) (lf 16375513196) (lf 15944730714125)) (node (lf 68723839311931) (lf 95669054717996) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108007568553853078) (lf 14966636582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 884756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400995) (lf 1135014320964337722) (lf 8117513251714218213436) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 864791189114060854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 990889780932476978) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 828755793682972708) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 101166210285606) (lf 13221601413)) (node (lf 131403384938639) (lf 105558217064464) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710733) (lf 1135043453861691468) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 120953527591004) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023081257508878) (lf 3285391) (lf 111063291478076) (lf 1225023081257508878)) (node (lf 1515577) (lf 774711499985092648) (lf 1515577) (lf 1515577)) (node (lf 133605361344659) (lf 105015977410580) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 891789699281633292) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682637) (lf 774711505823563816) (lf 8117477217419641045042) (lf 121506840682637)) (node (lf 106115557187757) (lf 8855301941074556616748) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510733439131) (lf 122606955724842) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 945857082320945172) (lf 16846315739) (lf 16846315739))) (node (node (lf 127005875364007) (lf 13423370312) (lf 936856480538820676) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 7379562422871689527354) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 103360469073980) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 14764703780) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1384581) (lf 3195205) (lf 8560136018197622521894) (lf 1384581)) (node (lf 1089973376620322978) (lf 16643981328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858300615) (lf 138552827412566) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 909804095509135372) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3424633) (lf 134153572876356) (lf 1237015)) (node (lf 16711622839) (lf 7084387486198430908456) (lf 16711622839) (lf 16711622839)) (node (lf 51133264076869) (lf 14965997588) (lf 51133264076869) (lf 51133264076869)) (node (lf 1117027414004498644) (lf 8560280119092047478796) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 188431) (lf 107213927055404) (lf 7674728341350577111096) (lf 188431)) (node (lf 532543) (lf 1080958476085723180) (lf 532543) (lf 532543)) (node (lf 51133398229021) (lf 14966931530) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245757) (lf 990899676335603732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128105521160359) (lf 1117005970372755534) (lf 909835983628353606) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 9150485886046581620800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1044942878508122180) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 882806686598234148) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 107758045659172) (lf 155655)) (node (lf 8633859947400709554314) (lf 756690501989793808) (lf 9003056064037875679324) (lf 8633859947400709554314)) (node (lf 15638012101) (lf 113263120072776) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 1004423676739420234) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42334217707533) (lf 3195219) (lf 882798992701292586) (lf 42334217707533)) (node (lf 4093943829) (lf 8043645193033766928412) (lf 4093943829) (lf 4093943829)) (node (lf 44535523123217) (lf 1004396184787566604) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323242088) (lf 115458116829196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6107389979) (lf 89620666875920) (lf 120960372670546) (lf 6107389979)) (node (lf 138001260109995) (lf 113260972589096) (lf 138001260109995) (lf 138001260109995)) (node (lf 48934106587207) (lf 122608834625572) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 11408850964) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214830097) (lf 1135014320695902262) (lf 7748515319844572790844) (lf 2214830097)) (node (lf 1153027620231119008) (lf 105564793733166) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778319) (lf 860288695843356722) (lf 778319) (lf 778319)) (node (lf 974943) (lf 134148203937812) (lf 974943) (lf 974943)))) (node (node (node (lf 1335443) (lf 3440943) (lf 115454627168292) (lf 1335443)) (node (lf 103915460059277) (lf 900814488306286608) (lf 103915460059277) (lf 103915460059277)) (node (lf 1053955576127045770) (lf 13825065036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063176) (lf 122609640079442) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301985295) (lf 3260771) (lf 107764488110136) (lf 5301985295)) (node (lf 101717107957911) (lf 117658213859356) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033618214931) (lf 76973062479884) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 846753701665669132) (lf 7718199347) (lf 7718199347))) (node (node (lf 51131384569877) (lf 819744752848519196) (lf 828760193877082162) (lf 51131384569877)) (node (lf 68723570860077) (lf 100067101294636) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426882121) (lf 882796792805621798) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 891810587452260372) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274378863047984037892) (lf 927847087293972544) (lf 103361341489212) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 105565330604086) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 97863783407666) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 936842186350477348) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9666409167489918418951) (lf 3473723) (lf 11140792358) (lf 9666409167489918418951)) (node (lf 1071961176664227982) (lf 109956263641104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59929625501773) (lf 131955220676686) (lf 59929625501773) (lf 59929625501773)) (node (lf 1126030764498567338) (lf 134155384815724) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5570207763) (lf 3457393) (lf 120958896275516) (lf 5570207763)) (node (lf 35737953558569) (lf 8855211866882985787432) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929206034056095482002) (lf 122608700391444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566549) (lf 8117477196528920117260) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889489084556) (lf 864783498371137576) (lf 8117504239017405317170) (lf 990879889489084556)) (node (lf 139100906021037) (lf 7600959372857044434988) (lf 139100906021037) (lf 139100906021037)) (node (lf 120410684874907) (lf 12819251250) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 882808885621522452) (lf 16846119099) (lf 16846119099))) (node (node (lf 8486285992611741450374) (lf 119859854393420) (lf 9002947964452679057476) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 105565599039546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 1099000917242314812) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 828760191729549348) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138699) (lf 3342661) (lf 101166478721066) (lf 1138699)) (node (lf 4094107699) (lf 8855193845887406506012) (lf 4094107699) (lf 4094107699)) (node (lf 114912858267791) (lf 136355548954736) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 76973061996556) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237127) (lf 3187075) (lf 127556637229126) (lf 1237127)) (node (lf 16711622825) (lf 864783492532666408) (lf 16711622825) (lf 16711622825)) (node (lf 48933972254741) (lf 127550328922132) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 1098955282677858316) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319067) (lf 1116987276527599660) (lf 882806689282687032) (lf 1319067)) (node (lf 1581247) (lf 8043735273822407524396) (lf 1581247) (lf 1581247)) (node (lf 68725718556701) (lf 14094426194) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 108857557303316) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1400875) (lf 14228676692) (lf 945866979670638666) (lf 1400875)) (node (lf 48933166964805) (lf 1116998268757835840) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1099000917779185732) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 101160975794212) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1098986069003108388) (lf 1106053)) (node (lf 33538124898341) (lf 954848888546885648) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033081294923) (lf 9298113886230101524552) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 1099000918181838922) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049483) (lf 3211609) (lf 990885383758381098) (lf 95118293049483)) (node (lf 11363716799950966112292) (lf 109961632350236) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 62127843418129) (lf 860285394758287372) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577380161132188991568) (lf 9396125708) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14698127515) (lf 105564055535632) (lf 15570108504) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 131952670539816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038389123694614) (lf 122609640030244) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950812216) (lf 13153894420) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12953329821) (lf 954870335869190202) (lf 891816086218522684) (lf 12953329821)) (node (lf 680003) (lf 11677564974) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1004410480989077554) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 1099005860212703252) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 127550328864804) (lf 1409392645)) (node (lf 12617883788) (lf 963864884028997648) (lf 12617883788) (lf 12617883788)) (node (lf 51132727140427) (lf 1080980466318344268) (lf 51132727140427) (lf 51132727140427)) (node (lf 9150666052579047833768) (lf 122609640243282) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13892706439) (lf 3211625) (lf 115461069619256) (lf 13892706439)) (node (lf 100617327796375) (lf 138548935098396) (lf 100617327796375) (lf 100617327796375)) (node (lf 102158438020455122562727954) (lf 122606686879764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 7674728317161321299980) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736280084) (lf 963859940924637212) (lf 846774592386596914) (lf 85837127663781805736280084)) (node (lf 8389140541) (lf 102266124582956) (lf 8389140541) (lf 8389140541)) (node (lf 1549304248486494280) (lf 91266713640998) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 8389615723) (lf 97862440861716) (lf 8389615723) (lf 8389615723))) (node (node (lf 30239321546759) (lf 12885450816) (lf 7453376426261984362564) (lf 30239321546759)) (node (lf 1026937276696404162) (lf 109963377180726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925315) (lf 1004411580903374904) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 12348489764) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1630343) (lf 3375425) (lf 134151559610406) (lf 1630343)) (node (lf 7717969971) (lf 1135017065582231568) (lf 7717969971) (lf 7717969971)) (node (lf 51132458639373) (lf 8855401042256591503444) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 76971719688204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 3391859) (lf 108864805060676) (lf 12013756563)) (node (lf 8120705081) (lf 7822203205952626606120) (lf 8120705081) (lf 8120705081)) (node (lf 64327403610195) (lf 111057050353684) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576213) (lf 936825694213242892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282853224588) (lf 13087604776) (lf 1098976173398622258) (lf 990895282853224588)) (node (lf 139101174472861) (lf 109962706092076) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956933029675162) (lf 13154902084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 103359999082516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31338833174565) (lf 1597516) (lf 9002956971651933814852) (lf 31338833174565)) (node (lf 127008023060679) (lf 116560715481146) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 1004413780731969604) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 909824986230177828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 3260743) (lf 114360618450986) (lf 9597722763)) (node (lf 4094058533) (lf 7084324429206577840156) (lf 4094058533) (lf 4094058533)) (node (lf 131405532717199) (lf 12818571284) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 7231889365801174908940) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429642899) (lf 3416479) (lf 13556711498) (lf 14429642899)) (node (lf 32439015923739) (lf 8855301938875533361192) (lf 32439015923739) (lf 32439015923739)) (node (lf 64327672045589) (lf 134153237331988) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 107756703219732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1826977) (lf 13087653934) (lf 909828287046959160) (lf 1826977)) (node (lf 1581121) (lf 8855401020266358947884) (lf 1581121) (lf 1581121)) (node (lf 139103053766869) (lf 1826904) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345000124) (lf 111056580591636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 90068884532266470469812234) (lf 14362894422) (lf 114356457766992) (lf 90068884532266470469812234)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 122608834773062) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 1098979471933243428) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1098987168514752548) (lf 1597573)) (node (lf 59927477723179) (lf 774711497837576208) (lf 59927477723179) (lf 59927477723179)) (node (lf 99740291233316286277107722) (lf 8855419050058031251528) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803301) (lf 122609505861712) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 94567463469188) (lf 3490139) (lf 108863597101106) (lf 94567463469188)) (node (lf 1499191) (lf 981870486714155036) (lf 1499191) (lf 1499191)) (node (lf 14027440328) (lf 1004411577950584844) (lf 14027440328) (lf 14027440328)) (node (lf 140753663541480) (lf 6936804511016068513804) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14698111115) (lf 1597456) (lf 14764834908) (lf 14698111115)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 127550328922148) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 14093533204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 319523) (lf 13087752250) (lf 9002920938456868274236) (lf 319523)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1004418177570586674) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 936839987327189028) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 127550597431332) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1135001672419213328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 16107044940) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 127550328922200) (lf 7315742795) (lf 7315742795))) (node (node (lf 1224996691971784716) (lf 3195245) (lf 12348915768) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 6715389554328785485864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 133605361361107) (lf 1826836) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 8560172032700990390284) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914386186381) (lf 13087506460) (lf 9002893911361545863218) (lf 103914386186381)) (node (lf 4094009373) (lf 7822284272944942678060) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 860288695306485802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 846777889042399252) (lf 16980599027) (lf 16980599027))) (node (node (lf 100617059377319) (lf 1135012670153392192) (lf 7748542345840383574084) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 116560447045686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1597603) (lf 1004410481660166204) (lf 1597603) (lf 1597603)) (node (lf 8658034753) (lf 13556596772) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 7674674288259443916838) (lf 13355901063)) (node (lf 102816619585683) (lf 14227767312) (lf 102816619585683) (lf 102816619585683)) (node (lf 1695823) (lf 138552693194836) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 828739301008506892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704425491) (lf 3277173) (lf 13154058308) (lf 5704425491)) (node (lf 12953526455) (lf 819747496258879528) (lf 12953526455) (lf 12953526455)) (node (lf 51132995624981) (lf 115455096930324) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 9002947933666353479692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 778273) (lf 819749701120606252) (lf 8560136028093227171896) (lf 778273)) (node (lf 1135012671898730652) (lf 927836086473424940) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398294605) (lf 13288333382) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672121417788) (lf 909834881834975252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1333096278779019300) (lf 138551552344140) (lf 8560280149878373056580) (lf 1333096278779019300)) (node (lf 127007486173319) (lf 900825483691229248) (lf 127007486173319) (lf 127007486173319)) (node (lf 134155989721284) (lf 1004418178778546244) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178765) (lf 990889780730806308) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11476787339) (lf 3244363) (lf 11409391658) (lf 11476787339)) (node (lf 7852154917) (lf 100066027552796) (lf 7852154917) (lf 7852154917)) (node (lf 8781650092566125297806) (lf 122609103093823) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 8117333081340843999244) (lf 16040911055) (lf 16040911055))) (node (node (lf 1515671) (lf 3539325) (lf 134153975529546) (lf 1515671)) (node (lf 94905178124558541550600218) (lf 109962437656616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704470319301) (lf 1564708) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 5905874964) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826971) (lf 100066497495094) (lf 9002956965054864048184) (lf 1826971)) (node (lf 11806492703664705601568) (lf 131952938975276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 138553297944788) (lf 15570108479) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056891) (lf 1044949469739221012) (lf 1056891) (lf 1056891))) (node (node (lf 102815948431499) (lf 16107462768) (lf 1098992666073202768) (lf 102815948431499)) (node (lf 57730333810761) (lf 136352327729216) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 1099000917913403462) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 103359999082532) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 909834881834975268) (lf 90117)) (node (lf 129205167022219) (lf 16913031292) (lf 120953527566424) (lf 129205167022219)) (node (lf 15638012103) (lf 1080973869248512072) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 111057050468426) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3211601) (lf 7453313361573549899818) (lf 1155085)) (node (lf 3825508373) (lf 7379562406379015110684) (lf 3825508373) (lf 3825508373)) (node (lf 62127843434573) (lf 122604941901836) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6107144219) (lf 3506559) (lf 13959528528) (lf 6107144219)) (node (lf 138001394393259) (lf 1080956277062467624) (lf 138001394393259) (lf 138001394393259)) (node (lf 1098999269653364932) (lf 107764957872164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 882796790993436692) (lf 2039929) (lf 2039929))) (node (node (lf 1826959) (lf 1116992774085738550) (lf 1098979471933669432) (lf 1826959)) (node (lf 1153027620231151800) (lf 100067235512366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826911) (lf 884831) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 120952453791764) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1204363) (lf 3457325) (lf 1044949469739221028) (lf 1204363)) (node (lf 59927477723149) (lf 11274616848) (lf 59927477723149) (lf 59927477723149)) (node (lf 129207314768011) (lf 9298239987019668127816) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905372803241) (lf 122609506025552) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140973575) (lf 3162467) (lf 11946262578) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 113260167282716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 122604942458892) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 8560117989505461846028) (lf 1990771) (lf 1990771))) (node (node (lf 18143888187405) (lf 878294296783290396) (lf 6936804531906789441586) (lf 18143888187405)) (node (lf 4094124077) (lf 7084369473998944649260) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 1004400584578973734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 16375513108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1466531) (lf 900825489529700416) (lf 9002956967253887303740) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1044940128856637490) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 846770192460890148) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3359035) (lf 103365233573926) (lf 1105927)) (node (lf 855780147877691534) (lf 927847081589604368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132727140421) (lf 116562057658446) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 1099000919389798492) (lf 16846250187) (lf 16846250187))) (node (node (lf 1225023081257508876) (lf 3375473) (lf 114361826410556) (lf 1225023081257508876)) (node (lf 4362543159) (lf 7600833269868454576168) (lf 4362543159) (lf 4362543159)) (node (lf 8929206034056162730178) (lf 103360468844564) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 7674755338759085572108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121508719763613) (lf 819747502097350696) (lf 9002920932959310135346) (lf 121508719763613)) (node (lf 106115557187741) (lf 9150449846254446313516) (lf 106115557187741) (lf 106115557187741)) (node (lf 138003542139083) (lf 990896932791222314) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1044936275599491092) (lf 16846315707) (lf 16846315707))) (node (node (lf 127005338427527) (lf 113262784528460) (lf 8117504248913009967172) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 864793388137316410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 122608163684412) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 15570108452) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1646725) (lf 3227973) (lf 9002857875967457067046) (lf 1646725)) (node (lf 1089971177395601554) (lf 16912449552) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405666967755) (lf 131956025983066) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211051) (lf 936825693676011532) (lf 7584211051) (lf 7584211051))) (node (node (lf 3691175955) (lf 3449251) (lf 114362497499206) (lf 3691175955)) (node (lf 12953526441) (lf 7822257249148155150376) (lf 12953526441) (lf 12953526441)) (node (lf 64327672078421) (lf 120959097602068) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135041812513980628) (lf 990868891083964428) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 778263) (lf 11544059948) (lf 7748515317645549535288) (lf 778263)) (node (lf 516155) (lf 1135001672419475500) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 13960208464) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 1044942872669356052) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15637749927) (lf 1135020368882270286) (lf 8117504252211544850506) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 9298059838636526469184) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 891813885987192868) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 990899676335603748) (lf 155659)) (node (lf 8633913990596238000266) (lf 837755296490422288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15638077641) (lf 7896161336625625464904) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 1044946171204460618) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217805837) (lf 3277139) (lf 891806191956049962) (lf 42334217805837)) (node (lf 7852236837) (lf 105563585773596) (lf 7852236837) (lf 7852236837)) (node (lf 62127843434513) (lf 12818939916) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 9395961868) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537361555) (lf 92369915805712) (lf 14093746258) (lf 10537361555)) (node (lf 138001260109979) (lf 116559507521576) (lf 138001260109979) (lf 138001260109979)) (node (lf 65426915254343) (lf 111057050353700) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 11945787412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4362346525) (lf 864793393975787578) (lf 882808886963765308) (lf 4362346525)) (node (lf 565315) (lf 8855301942174068244526) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 860290894866645042) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 1044956066809085972) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3457327) (lf 115455969345572) (lf 1597587)) (node (lf 12617883818) (lf 94563100622864) (lf 12617883818) (lf 12617883818)) (node (lf 1053962173196812426) (lf 1080977167783411788) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579048063144) (lf 990907373118521426) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3309923) (lf 108863999754296) (lf 11745222795)) (node (lf 135802102669491) (lf 119857237147676) (lf 135802102669491) (lf 135802102669491)) (node (lf 102158438020456222141603906) (lf 122604942622732) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111830139851395719213236274) (lf 9002857861673805905932) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 51131384569869) (lf 878301993364799516) (lf 828760195219259442) (lf 51131384569869)) (node (lf 68723570860061) (lf 9150404810258172526636) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426865737) (lf 1004411579695415334) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410180968632) (lf 909824986230177812) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1368103) (lf 981890282822516800) (lf 1098981670956761148) (lf 1368103)) (node (lf 117111478853765) (lf 8855301946572114755638) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 122607492759602) (lf 1892547) (lf 1892547)) (node (lf 1827007) (lf 93464394285092) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1171591) (lf 3506491) (lf 120957419880486) (lf 1171591)) (node (lf 8781505959233624260750) (lf 954873077803057168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140365) (lf 136353267253326) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930667) (lf 9395404812) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570453523) (lf 3482023) (lf 127555966140476) (lf 5570453523)) (node (lf 66524816023607) (lf 9150359772062875484200) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 108858027065364) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 8560199054298754662412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 990895282853224602) (lf 900812295390167080) (lf 8560226096787239862322) (lf 990895282853224602)) (node (lf 139100906021021) (lf 7822320301741961707564) (lf 139100906021021) (lf 139100906021021)) (node (lf 138003407790235) (lf 14966734898) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 891816085010481172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8486322021408760414342) (lf 622627) (lf 945863679793578052) (lf 8486322021408760414342)) (node (lf 118211393167559) (lf 9298023806540972556346) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693605) (lf 891820484734795844) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 846774590507466788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 3162439) (lf 103365502009386) (lf 2885787659)) (node (lf 3825623077) (lf 9150341751067296202780) (lf 3825623077) (lf 3825623077)) (node (lf 131405666967695) (lf 138554572243056) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 91268860657676) (lf 7449731119) (lf 7449731119))) (node (node (lf 1499287) (lf 3219847) (lf 13288439878) (lf 1499287)) (node (lf 1116998273120780456) (lf 7822284270745919422504) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 64327403610133) (lf 12818677780) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 294932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 1135001675037114412) (lf 9002893914660080746552) (lf 1319063)) (node (lf 1564859) (lf 116559775957036) (lf 1564859) (lf 1564859)) (node (lf 68725718491165) (lf 14966997074) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 1044943972181000212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 32438747504683) (lf 1117009268907638868) (lf 990902974870650954) (lf 32438747504683)) (node (lf 57729259987013) (lf 113262583201856) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 909835982755938374) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 990893079265738788) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 108857557303332) (lf 1138821)) (node (lf 24741897609229) (lf 10469212176) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385855918146) (lf 117661166649416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789404873) (lf 945870277333106768) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049477) (lf 3277145) (lf 101167015591986) (lf 95118293049477)) (node (lf 11363716799950966112276) (lf 9298059818845317169180) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62127843385361) (lf 1004400582834143244) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 134149814779916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627475) (lf 109962102112272) (lf 884824) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 136350717116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116164807) (lf 14965997604) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 13288128532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1581217) (lf 963877535123947578) (lf 8560181066288524214332) (lf 1581217)) (node (lf 1614019) (lf 113261375242286) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1004411580500721714) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 11140382756) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 7248478244) (lf 2483134469)) (node (lf 1433647) (lf 981879282806915088) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 14362001484) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052578913616040) (lf 1099000918718709842) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13892968591) (lf 3228009) (lf 12348751928) (lf 13892968591)) (node (lf 135801968418983) (lf 9150666010240467468316) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410953392339) (lf 105014769303572) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 7748515293456293724172) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663781805736280076) (lf 963877533110681628) (lf 8560136024794692288562) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 9297996777246626889772) (lf 35738221912093) (lf 35738221912093)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 990889780730806292) (lf 8389615707) (lf 8389615707))) (node (node (lf 88859811084653856798556166) (lf 13087801408) (lf 8117459212916736180292) (lf 88859811084653856798556166)) (node (lf 954873085387358340) (lf 9150485880549023481910) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925283) (lf 122607895248952) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 12616957988) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 9002812839971183280166) (lf 11208351879)) (node (lf 3959840787) (lf 116553870311440) (lf 3959840787) (lf 3959840787)) (node (lf 59928551661581) (lf 119860995244116) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1044912086343385100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161240211) (lf 3424627) (lf 111063828348996) (lf 14161240211)) (node (lf 8120639529) (lf 8043564134837543878696) (lf 8120639529) (lf 8120639529)) (node (lf 48933972369429) (lf 122609103093780) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028069) (lf 8117504218126684389388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 270363) (lf 1080956280485314600) (lf 9003001997752602951730) (lf 270363)) (node (lf 139100905906333) (lf 8855337969871575646252) (lf 139100905906333) (lf 139100905906333)) (node (lf 9224371956933029609626) (lf 13154115652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 1044938474622779412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112241189) (lf 131954482479180) (lf 990899676335767620) (lf 57727112241189)) (node (lf 118210990497927) (lf 117660227125306) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 936856481008582724) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 936846584397053988) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10403029131) (lf 3293511) (lf 11409227818) (lf 10403029131)) (node (lf 4094058517) (lf 7379472334386467536924) (lf 4094058517) (lf 4094058517)) (node (lf 131405532684431) (lf 105015306608690) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 7305676342096147333132) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159239) (lf 3441021) (lf 120959835799626) (lf 12282159239)) (node (lf 67623924949035) (lf 9150449844055423057960) (lf 67623924949035) (lf 67623924949035)) (node (lf 64327135043605) (lf 134155384815636) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 108856349065236) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269911) (lf 878304194132918326) (lf 8560226100085774745656) (lf 1269911)) (node (lf 11806208975238779568160) (lf 9150548925446248644652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 121510733455517) (lf 14765514844) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606779068) (lf 990902974870536212) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102816082665643) (lf 1135024766928781398) (lf 8560280156475442823248) (lf 102816082665643)) (node (lf 48933703852101) (lf 119859653066816) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 1044943972181205062) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 882808885621522468) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3506473) (lf 936859778536783908) (lf 1138823)) (node (lf 59926403964941) (lf 864783491727163408) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291233317385788735498) (lf 131954818023496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388489) (lf 990906273606893648) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 94568470126730) (lf 3539291) (lf 114361155321906) (lf 94568470126730)) (node (lf 31339772796967) (lf 10469605404) (lf 31339772796967) (lf 31339772796967)) (node (lf 131955422773448) (lf 1004413776973873164) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507124957392) (lf 7231952416195958210572) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14698373275) (lf 131952334995472) (lf 134155183489116) (lf 14698373275)) (node (lf 4362575931) (lf 7379481350381815316524) (lf 4362575931) (lf 4362575931)) (node (lf 1108007568553951430) (lf 14966161444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 720916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 352291) (lf 1080971125435793466) (lf 936852082492309564) (lf 352291)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 97862910935090) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 1098969576328445988) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1099005860212703268) (lf 4630814725)) (node (lf 96218744414351) (lf 11677319184) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 16643981388) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 7248535640) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389081661512728588) (lf 3244397) (lf 134152767569976) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 6862963506918730334248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410819158163) (lf 105015306240020) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 882782500026875916) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506572230797) (lf 1080971123422527516) (lf 7674737345251296985138) (lf 121506572230797)) (node (lf 8389107757) (lf 7896071249239915102252) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 882798991828877354) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 882806686598234132) (lf 16980599019) (lf 16980599019))) (node (node (lf 96218610196615) (lf 13422362659) (lf 909834882774548548) (lf 96218610196615)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1004411581171810364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 13959299108) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 828753598149492774) (lf 13356032135)) (node (lf 133602945163411) (lf 14362001424) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523139655) (lf 119861129461846) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630434348) (lf 846753699786424332) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1946329093) (lf 3252619) (lf 120959433146436) (lf 1946329093)) (node (lf 136902151184567) (lf 7822239234749645635624) (lf 136902151184567) (lf 136902151184567)) (node (lf 64327135158341) (lf 122609640030228) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 945832894810177548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 221207) (lf 878301994438541356) (lf 846777892263657528) (lf 221207)) (node (lf 9298023808194401632412) (lf 954857684640301100) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68725718605909) (lf 14966898758) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 936856480001851412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1333122668064743462) (lf 963883583041880142) (lf 990899677409542212) (lf 1333122668064743462)) (node (lf 8486466157489772093634) (lf 7600959383852160712768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 107758515585092) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1044932977064558628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624270987) (lf 3293515) (lf 134151828045866) (lf 13624270987)) (node (lf 7852154901) (lf 7084387479601361141788) (lf 7852154901) (lf 7852154901)) (node (lf 8781650092566125265038) (lf 127556167467103) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 97865930522636) (lf 16040911023) (lf 16040911023))) (node (node (lf 1515681) (lf 3359103) (lf 115462680232016) (lf 1515681)) (node (lf 103916399648939) (lf 8855337967672552390696) (lf 103916399648939) (lf 103916399648939)) (node (lf 134705007206597) (lf 778276) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 127550328438804) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237135) (lf 107214598144054) (lf 990893080339775544) (lf 1237135)) (node (lf 11806492703664705568800) (lf 136350985551916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 121510666338460) (lf 15570821224) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056887) (lf 1098992666072973332) (lf 1056887) (lf 1056887))) (node (node (lf 129205167038635) (lf 16107724912) (lf 990907372917162066) (lf 129205167038635)) (node (lf 114912455614661) (lf 138551351017536) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500754985) (lf 936859779543466058) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 1044938474622779428) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 936856480001851428) (lf 155653)) (node (lf 6862972516324592599178) (lf 1135039060579942512) (lf 1098999263142838360) (lf 6862972516324592599178)) (node (lf 128107132035269) (lf 1117002666804346952) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 122609103208522) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 24740957921293) (lf 3244369) (lf 8117396148228301717546) (lf 24740957921293)) (node (lf 7852204069) (lf 864776895462899740) (lf 7852204069) (lf 7852204069)) (node (lf 44535523155985) (lf 76972189581324) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695761) (lf 111060070252556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959644179) (lf 3539327) (lf 134154378182736) (lf 3959644179)) (node (lf 138001394393243) (lf 1116985074618302504) (lf 138001394393243) (lf 138001394393243)) (node (lf 134155184283844) (lf 107758515421220) (lf 134155184283844) (lf 134155184283844)) (node (lf 66528306077785) (lf 936839987327189012) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8191210140627507527822) (lf 1116999922186387510) (lf 7305793462074738245692) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 102266258800686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 778331) (lf 16376127604) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 127550328864788) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335435) (lf 3359023) (lf 114356457701412) (lf 1335435)) (node (lf 11068532865973856059404) (lf 837764092583575568) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053962173398212802) (lf 9298276015816687157320) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789159081) (lf 1099000918584492112) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3154255887) (lf 3195235) (lf 134152364916786) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 116558702215196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033618231379) (lf 990868890211549196) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 828739304498331660) (lf 8255348851) (lf 8255348851))) (node (node (lf 33537050976269) (lf 774708756574732316) (lf 7453313365971596410930) (lf 33537050976269)) (node (lf 4094124061) (lf 819749695282135084) (lf 4094124061) (lf 4094124061)) (node (lf 48934106603593) (lf 1004403883113906214) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315284664) (lf 846774590507466772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3020234789) (lf 105564055633984) (lf 990895278289256508) (lf 3020234789)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1044932977064927282) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 882798990016725028) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 107763280150566) (lf 2617434119)) (node (lf 1071961176664260774) (lf 12885426192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 117661569302606) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 127550597431391) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3408241) (lf 115461338054716) (lf 1204243)) (node (lf 3825655849) (lf 7822194198753371848744) (lf 3825655849) (lf 3825655849)) (node (lf 8929188018558074372242) (lf 122608163454996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389599349) (lf 7748542315054057996300) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 837761900606865448) (lf 7748569357542543196210) (lf 121508719730829)) (node (lf 139101174472891) (lf 9298023798844391161900) (lf 139101174472891) (lf 139101174472891)) (node (lf 121510733373595) (lf 93465736896554) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 101162317971476) (lf 16846250203) (lf 16846250203))) (node (node (lf 6715398561535624495238) (lf 117658683621452) (lf 8560226106682844512324) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 7822284280641524072506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 990895278490615868) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 884772) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1646761) (lf 3260741) (lf 8560226090190170095654) (lf 1646761)) (node (lf 1089973376418857106) (lf 756690504405811228) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858300559) (lf 136354072559706) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 76971719819276) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838921751) (lf 3506553) (lf 115462009143366) (lf 5838921751)) (node (lf 136902151184553) (lf 102265856147496) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133264076821) (lf 120952655151124) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982748884) (lf 1044912086612508684) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 778255) (lf 11543273516) (lf 8117450199120411656248) (lf 778255)) (node (lf 516151) (lf 113261241024556) (lf 516151) (lf 516151)) (node (lf 68725718556749) (lf 13959422032) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 107759387836436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15637881001) (lf 981901280086278228) (lf 8560226109981379395658) (lf 15637881001)) (node (lf 1646665) (lf 927847081589702720) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 107759388057668) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 909828284765110308) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 1044942872669356068) (lf 286739)) (node (lf 8633913991695749628042) (lf 864776894657298448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1044949476249747652) (lf 116561655005256) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751488355205487591464) (lf 111057922941002) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 936842188229836842) (lf 81000834017446539126980612)) (node (lf 7852236821) (lf 9298023790048298139676) (lf 7852236821) (lf 7852236821)) (node (lf 62127843418185) (lf 9396019212) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323242064) (lf 120955675049996) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537361547) (lf 100066497314832) (lf 134154512400466) (lf 10537361547)) (node (lf 138001260044443) (lf 8855392010868080934952) (lf 138001260044443) (lf 138001260044443)) (node (lf 103367511432038939215151126) (lf 122609103093796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 12348489748) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4362346513) (lf 102265520750650) (lf 8560172059089269456956) (lf 4362346513)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1004406082942500914) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 120953527566356) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 1098993765584617508) (lf 7158066364012550996100)) (node (lf 11611226252) (lf 927836086473162768) (lf 11611226252) (lf 11611226252)) (node (lf 8634058124478159274122) (lf 981901273039798348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855486620552901755048) (lf 1004423677276291154) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892706443) (lf 3342691) (lf 111063023042616) (lf 13892706443)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 102157552558725185994768402) (lf 1099000914021089292) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 7305793435686459179020) (lf 16577896691) (lf 16577896691))) (node (node (lf 85835946946058649289785356) (lf 837759151358033948) (lf 7231970451485188653106) (lf 85835946946058649289785356)) (node (lf 4362575917) (lf 7084387488397454164012) (lf 4362575917) (lf 4362575917)) (node (lf 1549287205854937160) (lf 91265841168422) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056315) (lf 936846584397053972) (lf 2056315) (lf 2056315))) (node (node (lf 30239724216359) (lf 12885426211) (lf 9003056046445689634876) (lf 30239724216359)) (node (lf 125907571875973) (lf 9150449851752004452406) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 1098983324385181746) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 990885382684229668) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1237127) (lf 3522875) (lf 127554489745446) (lf 1237127)) (node (lf 1466419) (lf 13422362640) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 138552290541646) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662989) (lf 882782497342128140) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013723795) (lf 3506545) (lf 12617351228) (lf 12013723795)) (node (lf 66524279136297) (lf 9297933724652820332584) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133264076883) (lf 122608834625556) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028083) (lf 909804097791148044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117414157133615939724) (lf 92369916100648) (lf 9002947954557074407474) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 7896107278036934131756) (lf 106115557073053) (lf 106115557073053)) (node (lf 9224371956933029675210) (lf 12819333180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 936852081955274772) (lf 2072701) (lf 2072701))) (node (node (lf 8486322024707295297670) (lf 1335372) (lf 8117513256112264724548) (lf 8486322024707295297670)) (node (lf 127007486189767) (lf 109963645616186) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564549) (lf 1004411581708681284) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 882803388063301668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 3211591) (lf 107763548586026) (lf 5033271307)) (node (lf 3825623061) (lf 9297915703657241051164) (lf 3825623061) (lf 3825623061)) (node (lf 131405532717255) (lf 138555109113976) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 6789149493632830849036) (lf 16175194347) (lf 16175194347))) (node (node (lf 1761431) (lf 3375485) (lf 134153707094086) (lf 1761431)) (node (lf 1531963) (lf 8043645199630836695080) (lf 1531963) (lf 1531963)) (node (lf 64327672045637) (lf 7248535572) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 97859890610196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319055) (lf 1135014320024813612) (lf 7674755362948341383224) (lf 1319055)) (node (lf 1564855) (lf 9150539918246993887276) (lf 1564855) (lf 1564855)) (node (lf 12839352759550854397980) (lf 1564760) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1153060609606975708) (lf 1098987168514752532) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 32438747488267) (lf 1135023667417153620) (lf 111057922883658) (lf 32438747488267)) (node (lf 48933703852103) (lf 116561118134336) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 1044936275599491108) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1044943972181000228) (lf 1204357)) (node (lf 59926403964965) (lf 1080949679992307728) (lf 59926403964965) (lf 59926403964965)) (node (lf 99739700883462732043010058) (lf 9150548940839411433544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404841) (lf 1004418179583852624) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 774704907278172292) (lf 3359067) (lf 103366038880306) (lf 774704907278172292)) (node (lf 11363716799950563344404) (lf 927827290380402716) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 12396716465226540220488) (lf 882782499154460684) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419314385) (lf 6789203536828359393292) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698111123) (lf 117658683621392) (lf 16375513176) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 138549740404776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 118211661586583) (lf 122610311200804) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 13556596756) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1335331) (lf 981891933633462330) (lf 9002902924058358759484) (lf 1335331)) (node (lf 1630403) (lf 116559910174766) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 909832140035276850) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 801731996492808228) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 134148203937828) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 11543085072) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388921869) (lf 1117010363385823308) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 120952655151192) (lf 1925227) (lf 1925227))) (node (node (lf 927837190347636870) (lf 3260777) (lf 120958627840056) (lf 927837190347636870)) (node (lf 135801968418967) (lf 9298239962830412316700) (lf 135801968418967) (lf 135801968418967)) (node (lf 133605092925651) (lf 1564692) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 882782498684698636) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 10940022812) (lf 9002857882564526833714) (lf 85837127663780156267462668)) (node (lf 68723839311917) (lf 7379562415175108132908) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398278219) (lf 12819185706) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 1044932977064558612) (lf 8389615675) (lf 8389615675))) (node (node (lf 88859811120682653817520134) (lf 1080969474624847936) (lf 891820485607211076) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 12214435894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 105015709368376) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 13153894436) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 6936804525309719674918) (lf 13355835527)) (node (lf 7718002739) (lf 622608) (lf 7718002739) (lf 7718002739)) (node (lf 59929625468941) (lf 131955623329876) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792233005) (lf 76973061865484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 3539315) (lf 114362363281476) (lf 14161436819)) (node (lf 66524816023593) (lf 95668786282536) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132995625029) (lf 114355585286164) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 8560226075896518934540) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270359) (lf 1134999476013858856) (lf 9003056040948131495986) (lf 270359)) (node (lf 864795044787617948) (lf 9150485875051465343020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9224371956382669815962) (lf 14966882372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 1098981670956531732) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57728185999399) (lf 136352529055820) (lf 107759388000324) (lf 57728185999399)) (node (lf 127008023109831) (lf 119859250413626) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 1004417079266902084) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 945853783786012708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 3162443) (lf 120957688315946) (lf 11476770955)) (node (lf 7852236851) (lf 94568469331996) (lf 7852236851) (lf 7852236851)) (node (lf 8781650092566125297862) (lf 105015977697340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 7674611223571009454092) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642887) (lf 3473789) (lf 127556905664586) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 900812289551695912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510330785989) (lf 122606686879780) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 114354578292756) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269903) (lf 864791194952532022) (lf 936849884811231288) (lf 1269903)) (node (lf 11806492703664705601592) (lf 9298122878036193493036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139103053766813) (lf 14764728412) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054572732) (lf 111057922768916) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 96218878664843) (lf 14631067738) (lf 990906274479308880) (lf 96218878664843)) (node (lf 57729796874309) (lf 9298140903429819285568) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 108858899685446) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 891816085010481188) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 990902974870536228) (lf 1204359)) (node (lf 33538124849165) (lf 900812289282998288) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314800843) (lf 136352864600136) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388457) (lf 1004423677142073424) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 774704907278172292) (lf 3277149) (lf 11946098738) (lf 774704907278172292)) (node (lf 30239992635415) (lf 1080949679992700956) (lf 30239992635415) (lf 30239992635415)) (node (lf 16107839694) (lf 1004417075508805644) (lf 16107839694) (lf 16107839694)) (node (lf 140753663541456) (lf 7453313345080875483148) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 8043618171440365453450) (lf 136350381572112) (lf 15570141288) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 783720898263105580) (lf 35738222026797) (lf 35738222026797)) (node (lf 999917328870719638) (lf 134155384815652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 14764703764) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 417827) (lf 1116999922454822970) (lf 9002947960054632546364) (lf 417827)) (node (lf 46734412161093) (lf 837769591349788726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 122607492595762) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 11408850980) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1155205) (lf 3473719) (lf 93469628776486) (lf 1155205)) (node (lf 131403384971431) (lf 864793387331960848) (lf 131403384971431) (lf 131403384971431)) (node (lf 59929625469003) (lf 16912449612) (lf 59929625469003) (lf 59929625469003)) (node (lf 7181262891) (lf 14966161496) (lf 7181262891) (lf 7181262891))) (node (node (lf 1225023080250851340) (lf 3260781) (lf 107764756545596) (lf 1225023080250851340)) (node (lf 9076653869361651826838) (lf 7084324435803647606824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 133604958691475) (lf 122607492284436) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309182643) (lf 9002893890470824935436) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730843) (lf 1134996726765027356) (lf 9002902918560800620594) (lf 121508719730843)) (node (lf 8389107741) (lf 8043645201829859950636) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 1004413778987139114) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 909828284765110292) (lf 16980599003) (lf 16980599003))) (node (node (lf 127005338443943) (lf 13423108168) (lf 909834884116725828) (lf 127005338443943)) (node (lf 47834058006599) (lf 119858981978166) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1004413780195098684) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 14093533220) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1384583) (lf 3547567) (lf 7231970444888118886438) (lf 1384583)) (node (lf 133603213598867) (lf 14630469648) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465358) (lf 131955757547606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824868412175078228012) (lf 882782497342259212) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5704491029) (lf 3375481) (lf 127556503011396) (lf 5704491029)) (node (lf 12416639145) (lf 100066832859176) (lf 12416639145) (lf 12416639145)) (node (lf 46734814781461) (lf 12818513940) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 990868890010189836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 221199) (lf 837764099630121004) (lf 9002857885863061717048) (lf 221199)) (node (lf 1135011022429847708) (lf 981879282807177260) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 51133398294557) (lf 13557555274) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 945863679390810132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1333122668064743460) (lf 13825761358) (lf 1044942872938086468) (lf 1333122668064743460)) (node (lf 7896134315035445444742) (lf 7822320312737077985344) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449944167) (lf 122608700555332) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 1098976173398310948) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11476885643) (lf 3490125) (lf 7674647268860702900266) (lf 11476885643)) (node (lf 4094107685) (lf 837755297698627612) (lf 4094107685) (lf 4094107685)) (node (lf 8781650092016033906830) (lf 12818677855) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 101164465455116) (lf 16040714415) (lf 16040714415))) (node (node (lf 12349341846) (lf 3383707) (lf 13959364688) (lf 12349341846)) (node (lf 103916399648923) (lf 9150485872852442087464) (lf 103916399648923) (lf 103916399648923)) (node (lf 120960574963908) (lf 1826852) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577781943) (lf 7248052244) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564823) (lf 12215148598) (lf 9003002001051137835064) (lf 1564823)) (node (lf 106115557171361) (lf 138550008840236) (lf 106115557171361) (lf 106115557171361)) (node (lf 138553297944732) (lf 15570108511) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 115454627168276) (lf 1056879) (lf 1056879))) (node (node (lf 129204227498123) (lf 16644333688) (lf 115455969394770) (lf 129204227498123)) (node (lf 13490512069) (lf 954873077803089992) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 1004417079669555274) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 103361341259812) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 945863679390810148) (lf 90119)) (node (lf 8633913991695816810658) (lf 1135043458626453624) (lf 1044956067077619804) (lf 8633913991695816810658)) (node (lf 14027399365) (lf 1135017065582264392) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487820840) (lf 990902975072010314) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42333143965709) (lf 3162451) (lf 828755797172748330) (lf 42333143965709)) (node (lf 7852204053) (lf 7822284264148849655836) (lf 7852204053) (lf 7852204053)) (node (lf 62127843434569) (lf 122604942032908) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991999184976) (lf 114358605185036) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3959644171) (lf 1335363) (lf 14093582418) (lf 3959644171)) (node (lf 102816351084699) (lf 1134999473396219944) (lf 102816351084699) (lf 102816351084699)) (node (lf 1761367) (lf 122608700391460) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 91266713174036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1318945) (lf 1135007172595253302) (lf 7674728343549600366652) (lf 1318945)) (node (lf 1153027620231151776) (lf 7379562416274619760686) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778327) (lf 16375513183) (lf 778327) (lf 778327)) (node (lf 974959) (lf 7248478228) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3408175) (lf 1098992666072973348) (lf 1597579)) (node (lf 11068532865973856010252) (lf 864785690750451728) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 981897982089117834) (lf 981897974504865868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835670185) (lf 115455096979538) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5301739535) (lf 3228003) (lf 103366441533496) (lf 5301739535)) (node (lf 101717107957927) (lf 9298113862040845713436) (lf 101717107957927) (lf 101717107957927)) (node (lf 63227757764691) (lf 1044912086343999500) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 9002839847275296391180) (lf 7852679251) (lf 7852679251))) (node (node (lf 51129237020685) (lf 878296495806578716) (lf 7674674294856513683506) (lf 51129237020685)) (node (lf 8389107771) (lf 7822239236948668891180) (lf 8389107771) (lf 8389107771)) (node (lf 66526426882133) (lf 1004406082137194534) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933496) (lf 882803388063301652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6778331173) (lf 107215269232704) (lf 1044938474623008828) (lf 6778331173)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 105015306715186) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 891806189405683748) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 114360350015526) (lf 4765048839)) (node (lf 1071961176664260750) (lf 1135012667535654928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 119860592590926) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1099005865245966440) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3441009) (lf 12617187388) (lf 3422724115)) (node (lf 8120639543) (lf 94569274638376) (lf 8120639543) (lf 8120639543)) (node (lf 8929206032956583854226) (lf 107758515421204) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131093) (lf 909804096448970764) (lf 8121131093) (lf 8121131093))) (node (node (lf 846764701413228684) (lf 878304193193394216) (lf 936846584934170674) (lf 846764701413228684)) (node (lf 103916399599773) (lf 900814488574951468) (lf 103916399599773) (lf 103916399599773)) (node (lf 138003407855819) (lf 122606955888682) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 1098979471933243412) (lf 16846250171) (lf 16846250171))) (node (node (lf 8486322024707362447522) (lf 119857706909772) (lf 936856481880997956) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 8043645209526441345082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 103361341546556) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 16375513124) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 109962438164612) (lf 3293509) (lf 97867943788586) (lf 109962438164612)) (node (lf 8929061901273685835922) (lf 92369446043676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967751) (lf 138553095848026) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 990868890009763852) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237139) (lf 3539321) (lf 13288276038) (lf 1237139)) (node (lf 16711688377) (lf 7379562412976084877352) (lf 16711688377) (lf 16711688377)) (node (lf 64327403610181) (lf 127556167467028) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 9003056020057410568204) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614215221262) (lf 13087637548) (lf 8560172056890246201400) (lf 86441664369572614215221262)) (node (lf 516143) (lf 7896161321232462676012) (lf 516143) (lf 516143)) (node (lf 51132995575837) (lf 14966980688) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719037) (lf 1098986069003108372) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 127555698237606) (lf 14228414548) (lf 936859780415881290) (lf 127555698237606)) (node (lf 44535120453701) (lf 12885524544) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 122608700719172) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 936849882931986468) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 107759387836452) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 900805692213133328) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 122609103372362) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017453136196747268) (lf 3178841) (lf 93465736839210) (lf 81000834017453136196747268)) (node (lf 7852040213) (lf 900805692481929244) (lf 7852040213) (lf 7852040213)) (node (lf 44535388905489) (lf 14966423564) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577380161132323209296) (lf 127552744914956) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12550643867) (lf 102265520603152) (lf 14764703832) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 117659019165736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 103367511432038939215052822) (lf 122609505796132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 12616957972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319069) (lf 927848738104918074) (lf 9002893916859104002108) (lf 1319069)) (node (lf 614467) (lf 9150485876150976970798) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 882803389875388466) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 127550597431316) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3277107) (lf 120952453791780) (lf 1089541)) (node (lf 103365704237196) (lf 954857684640038928) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535388921925) (lf 14227767372) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150634525732254580904) (lf 115455969452114) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745222791) (lf 3178857) (lf 114361557975096) (lf 11745222791)) (node (lf 135802102669479) (lf 136349911810076) (lf 135802102669479) (lf 135802102669479)) (node (lf 102158438002440724053245970) (lf 14965571604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 7453367388276404027404) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127537679366701088780) (lf 864780749122306076) (lf 7674692309255023198258) (lf 85837127537679366701088780)) (node (lf 4362575901) (lf 7822257251347178405932) (lf 4362575901) (lf 4362575901)) (node (lf 12691900403601495457864) (lf 990883183862710310) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8389615731) (lf 945853783786012692) (lf 8389615731) (lf 8389615731))) (node (node (lf 56628003282983) (lf 12886237248) (lf 1098981670956924988) (lf 56628003282983)) (node (lf 125908377182341) (lf 7822320307239519846454) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 1099000916571226162) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 11945787428) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1368199) (lf 3350935) (lf 11140956198) (lf 1368199)) (node (lf 3959873587) (lf 1117002666804314128) (lf 3959873587) (lf 3959873587)) (node (lf 59929625468997) (lf 117661971955796) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 909804095509004300) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3539313) (lf 134153036005436) (lf 14161207443)) (node (lf 4362543145) (lf 7084333443002902364200) (lf 4362543145) (lf 4362543145)) (node (lf 48933972369477) (lf 111063492804628) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320661) (lf 9002920912068589207564) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 990895282651873420) (lf 11275624488) (lf 9002956961756329164850) (lf 990895282651873420)) (node (lf 139101174472877) (lf 8043681230626878980140) (lf 139101174472877) (lf 139101174472877)) (node (lf 8191345281055680184474) (lf 14966816828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 945859281344233492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1384489) (lf 622659) (lf 945863681135755332) (lf 1384489)) (node (lf 113812943986823) (lf 12482871354) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564517) (lf 909834883244310596) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 891810587452260388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033517067) (lf 3227975) (lf 108863060230186) (lf 5033517067)) (node (lf 7852204083) (lf 6862963500321660567580) (lf 7852204083) (lf 7852204083)) (node (lf 113813078204559) (lf 9298276037806919712880) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 93467883945996) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 3391869) (lf 114362765934666) (lf 12282159251)) (node (lf 33539064487979) (lf 105564391079976) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995510293) (lf 14966161428) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 101158828146708) (lf 16712130803) (lf 16712130803))) (node (node (lf 1564833) (lf 11678277678) (lf 8117477220718175928376) (lf 1564833)) (node (lf 1564847) (lf 117659287601196) (lf 1564847) (lf 1564847)) (node (lf 12839492372788973043740) (lf 778328) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606975676) (lf 945866977925742612) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 90068884478223274941366282) (lf 14362632278) (lf 1098989367538319434) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 9298113881832055013440) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 108858027212870) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 101162317971492) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 108858899480612) (lf 1335429)) (node (lf 33538124898317) (lf 1134992876326060048) (lf 33538124898317) (lf 33538124898317)) (node (lf 99740291179273090748661770) (lf 119860189937736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 114355585351760) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 85771370446980) (lf 3391835) (lf 107764085456946) (lf 85771370446980)) (node (lf 11363716799950965997588) (lf 954848888547278876) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 132505178595529) (lf 1004410478438940684) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731804368) (lf 7231925394598193938444) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627467) (lf 1335312) (lf 127558113624156) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9298239969427482083368) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804116164759) (lf 127556167467044) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 13959299092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 303139) (lf 12483584058) (lf 909830484728037436) (lf 303139)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1004413779524010034) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 846767993437601828) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 120953527566372) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 1116987273641295888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458688581) (lf 14630469708) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449976939) (lf 122610311200856) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 3178861) (lf 127555697705016) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 6420241649148895789096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211795902611) (lf 778260) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 8117450174931155845132) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736230924) (lf 10469531676) (lf 882803390747803698) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 864785691555921964) (lf 68723839311901) (lf 68723839311901)) (node (lf 67626206978131) (lf 860285396771553322) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255135803) (lf 1098976173398310932) (lf 8255135803) (lf 8255135803))) (node (node (lf 88859811120685952352403462) (lf 1116998271643877440) (lf 7674755369545411149892) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1116992771199696950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 882808887433527356) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 13288128548) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 7231952430489609371686) (lf 11208417415)) (node (lf 92487031319406406267060242) (lf 13825064976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100344237589254090412032012) (lf 136353669906516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 9395535884) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 945853788618670227) (lf 3178869) (lf 115461874925636) (lf 945853788618670227)) (node (lf 106115288719529) (lf 7084369471799921393704) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327672045651) (lf 115461539381268) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 936825695555420172) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 270351) (lf 1135014319756378152) (lf 7674692312553558081592) (lf 270351)) (node (lf 1135012671898730668) (lf 9298059827641410191404) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1810525) (lf 13289119814) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 891820483057057812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57728185999397) (lf 138549404860492) (lf 1098986069003272260) (lf 57728185999397)) (node (lf 118211393151111) (lf 138550948364346) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 945863680263340100) (lf 16443547845) (lf 16443547845)) (node (lf 3457287) (lf 97862440861732) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13624254603) (lf 3195211) (lf 127554758180906) (lf 13624254603)) (node (lf 3422855189) (lf 95667980976156) (lf 3422855189) (lf 3422855189)) (node (lf 8191291231262545068174) (lf 107764958093380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 765688908372852748) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 3506557) (lf 13556875338) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 7600959370658021179432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705007206611) (lf 122606955348004) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 115454224138260) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564827) (lf 900819991971561526) (lf 9002947957855609290808) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 119858310889516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053717661) (lf 14967079004) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609204125884) (lf 114355115524116) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 129204361732267) (lf 14631329882) (lf 1044949470007853136) (lf 129204361732267)) (node (lf 57730333745221) (lf 131954281152576) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 122608834936902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 936852081955274788) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 111057922768932) (lf 1335431)) (node (lf 59927477723173) (lf 92364077334544) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410416439435) (lf 138551887888456) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899593) (lf 1044949469739343952) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 94568470126724) (lf 3318163) (lf 120958225186866) (lf 94568470126724)) (node (lf 65424633258023) (lf 1116978477548535836) (lf 65424633258023) (lf 65424633258023)) (node (lf 131955422773448) (lf 1004418175020449804) (lf 131955422773448) (lf 131955422773448)) (node (lf 1153054011731804368) (lf 7674674273965792755724) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1286173) (lf 138549404860432) (lf 134155988795496) (lf 1286173)) (node (lf 35738222026781) (lf 7822203208151649861676) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108007568553951382) (lf 12819152934) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 15570108436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368227) (lf 1135009371618508858) (lf 945859281747066940) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 7379562420672666271798) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 990896933328093234) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 801734195516096548) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1613957) (lf 3506487) (lf 97867675353126) (lf 1613957)) (node (lf 131403384971407) (lf 900825483422728208) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132458688525) (lf 1117024657037197388) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 134155384815704) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728588) (lf 3342701) (lf 108864268189756) (lf 10035389081661512728588)) (node (lf 9076653868811560468630) (lf 7379472340983537303592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410953375891) (lf 105015708942356) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 7453376395475658784780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914654638221) (lf 1135014318951071772) (lf 7674755359649806499890) (lf 103914654638221)) (node (lf 68723570745373) (lf 105564659515436) (lf 68723570745373) (lf 68723570745373)) (node (lf 138003542139091) (lf 1004418177033715754) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 936849882931986452) (lf 16980598971) (lf 16980598971))) (node (node (lf 100617059360903) (lf 13422362691) (lf 9002920942854914785348) (lf 100617059360903)) (node (lf 47834057990151) (lf 136351656640566) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1004418178241675324) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 720932) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1646727) (lf 3178821) (lf 846767995316830246) (lf 1646727)) (node (lf 837769598262853778) (lf 16107044880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929432590) (lf 136353804124246) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623227781164) (lf 891789696731217932) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10182981046450943836164) (lf 3408249) (lf 13154222148) (lf 10182981046450943836164)) (node (lf 136901614297257) (lf 9150404808059149271080) (lf 136901614297257) (lf 136901614297257)) (node (lf 64327135158293) (lf 6376062996) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 76973062422540) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 778267) (lf 864785697394393132) (lf 7453367412465659838520) (lf 778267)) (node (lf 1135012671898615964) (lf 11543347244) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 68725718605901) (lf 13556768842) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245789) (lf 107758045659156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416524455) (lf 13826023502) (lf 1098986069003436100) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 109964048269376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 846777889042399268) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624369291) (lf 3359055) (lf 6936804527508742930474) (lf 13624369291)) (node (lf 4094107669) (lf 7822257242551085383708) (lf 4094107669) (lf 4094107669)) (node (lf 1712209) (lf 105012755857420) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 103363488743436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 3408255) (lf 120960238452816) (lf 1269787)) (node (lf 138001394393267) (lf 954855485617045544) (lf 138001394393267) (lf 138001394393267)) (node (lf 134155184283858) (lf 122607492284452) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577650871) (lf 134148203511828) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826967) (lf 13087719478) (lf 1044936275868319800) (lf 1826967)) (node (lf 141300197728441) (lf 9150666019036560490540) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135028616763703452) (lf 15571083368) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056863) (lf 990907372917112852) (lf 1056863) (lf 1056863))) (node (node (lf 102816082649227) (lf 16644595832) (lf 1098993765584666706) (lf 102816082649227)) (node (lf 128107132035271) (lf 963880277192048712) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 945866978798223434) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 1098981670956531748) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p36379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf60f9830ea677043c0a3533983220e1a99bc193070d4cd60299331039109063d6824103094cce02d85f507c54cc605780ab00590e961c583a4a65f0db437a80eb0575432678e90c9024a3a32996d32d09a213ac2738f5ca65b4cb426f84db1ebd4cb67be84f3239513161cc84c4a62f03b498b47fd90ba1ff2995c1090e6e129429c53298e7e0c42993c52717e14c962938b0ea64717ac31753218cde19b42dd42b786da03ac15b51d7821600b2470c8e311c13b3e21c84531d9d47467b391d709a6474298fc7910f321db2262c6bd09894c761cc83930a014c6e0868091028d4c663df876ea62f163437d83d10a414c562c68adf26121bec2905313a1c23c8c26e910c898b03542625311872e191c2dd530f8b5600840e5431386d60c4a986c18f02e6052a985c4d31a254c2602781caa60f162c2c684c2a60b17cc2f787aca60707cc18852ff8446395a8d0d2ff23414c0639f8312a343468426991a4a5ff139426c8129233d4a563df9294a5fb0e6426252fb81d60af2921c19f0bd6071a412d24310494be60528238862b0dac18a52f786d61cfc18a52f58c8e020410552f38f621b143ab424986de0922978c36903220e02737ce6f1cfe086474852ef8b86182a976c24525d719ec33b85ba8a5f142429743a187160e820f8c19b00d607c2547ca49151e02145a352dd84364b72764cec925d63adc21c8ee2a5d73b2497584371d754bae21e8ec99d9a3b242278eaea5d31e643c78728a5cf1ecc3ab52e381da147a91ac38f0c7a48d497152e5806a4b7a971c19b00de07c2970c6df0d6213f296fc5c9074d4b7622985c90c760e2c0cd806b006a07c440e83a690cf227c43347f1913e1fc296dc1a301d203340e585a904c51fce42787f2a5b3169c2d4874a95bf17d456f52d781ba04c296ac66906ce029411b48c591de23c446252d386a24b463e08386a59f19a4328868ca59b1ed41bb52cb871611142e483a2a593471c3de87aca58f0e542c7858d07c54b1638c87210f5907be03781eea5874b0c328865318794b0e5af864f16f94b0696085cf0b96477a960d00f0b8e404295fc0d509910a8e1b282a2a57b0e5402a80b307c541f60cd819d20f94aee1538adea38300b4079825b05753b468e084531da14ae603b8426a56f04440868426a56b23f441247f791e21fda8f3d24310fd471e39d87390b75027e31f867e8137026c009809e8393067c0e451b780ee10a256fc19f15bd3b0e881843921dd3ac676191c71d6246da761cec3087610e476b4ec3a3ce114c76152b38c8610a421280250e8216ea1c4c36907114ac62e986d50c554abe2e9871f0c554ab60ae80bea5571cf42ba87729d63110421c8eb0a55319a434752a78cd206b411c44798b1e02cc23c52a580ee10aa951c74109721542950c57506a61dd294fd29f238e114476b529f889e115475851c39da647d422991c2a53b0d3c3b7529b86ca06b4334823902c20a9294cc73702120bda94bc36b0e8e4a5633687aca527162c1b587490f594a4636a8770a51f1af406a826282a31ab42dd86f10dc1053e0a7816902a149f62cd927d0cb94a362f18047078d4a2e2058066a51319cc34e5287807a025a395c73f0f591c9e39587910e4d4a163df876ca50722ec40552818f96217a93fc5a30b3a10041ef527d916e23a4451527b832603f23f7c18f01f91f4643287d10fde037a93cc301030949de1d192758cba49ce43188bb91b622ea938c139012949ae09f8094903b49ac40e526f8dfe03dc15d526d8352180432c487590ea49ae474885ea4d31a0424d526790ea23a440352658b9a00e427983a6a4c71aec3a48264a4c31bfc07b851ea4bf1d5c06088ef11e21f8292ec8c10fdd496e43a88e90fb1496638a871b0f59495e02083b4a4ab19c434e525382da05ac12487a1057949463398248a49f1cf42a846a180ea025232fc397249d196e2f581e1055a015c0e545938cbe164c32d469b8d361e4c350524f8c8e0204214524d8b2e1822925c5190e0111e633e8478a4930dbc12347778b1e19f423e47758eea1e3c3bb52478b1e11e2922c81310e7227c439524391fa230a435c8e910e91f2e3e5886aa48323a440e523f90da21da91ec43d21b548ee0768184a47322bc46b923891171f4444548b18bbe0f123e6c7cd116148e630585990d9548de2ea887a905f1f44417486d8f9a21b291ac4170faa207a919c87511d222da918c7b30d1d21ee1c984050769090e1b782428fab1f5443d481191d220423f2c8cb0fc903d607880f5005903ce07980ef005948be07480e700590e1e1b48386975b1cf4088855095e702940604adf80b6072a372c34303220e1a1bcc36106f11b7e37285a10dbd2b5e56b82d105860b3c56f4ad795ae2eb41628af295af0b1c1698ad6a45b39bc1109078a457395c7e2821b1f3948a61108e92a44f0c8c5e25225821a0444215521fa43e45c4229915ea43f110421d91688353065c0d44281a43e0a0413e8fc6a4471e5c3c7810f062548867d982792129272621b85351391487e7d8828b2175486e86686852195121e90f921b1802121c614521f9872306c90ec48f0902295a90dc48d0906302290cc7970f2a485e02980570309485602083b8a427133c2708f7ea4230e2c27483a0a41f088c10c8e6ea41b086410f8f9ca417482c76f84512405482e229844f1db9) (ReplayFast.packedGroup 6 0xc5291dc58d24754eb646a8852a75706340449392a75312cc97153a780820eca9d2c243049219dc10553a3901e21a29d0d2b50fbd4e7e054845ea73b1f1c47c539b8e92155247cc19311f14e662aa8553096616029cbc0eb05754d963339364a72b02949c9c37927234dac05f538f8e86044c12e8316a71b07cc924538ba6be1a3247cc2e307111ff63fe88f89ceb088473a538982121cdc17c4e779cee0884847538782661fe63fc80be8a77042429d5385841a08b29c1c04f03914e063fd883ea6ff085481e52ada55a04ca9bec5eb03914dee9b58378a6f304442a953778bea0f829aed2830cb948460c7814891871cd4908866903d6230c95a884326ba08da9bac11b0e92154a348c3cb08f61e84290468b8d221df4345537383164dc63dd8378a6df1d643c1868ca6db03049b5c7e710b14da60938f1ea6cf03ac07e5365814e1172464c8c90d1d4d8e2228e80a6c31cf42a9535f90b6233a9aec15d05f14d6e9768066a6b3199c347535790fe1f7a9aac67324914d4e33e9248a6a319ac11c534187ca0fdc1f88fb51f6e4cf601f933580a2019a989d32d26254cae2ea83b0a62b03043f4868ea60704cc06187f98fca1fe297fc88b10c94bee3998538a5f342e483490a925ba39f2976c04b009a0612007c00f0ffd4b960c9838891a3059c46852df817e1a343f4c7e9119d4b6e3388696a59f0f2c29052cd814e03022e6cfb50b9a3f1a959c67304894a7e06a86bd04c909061b78240a3830db48e05277871649da123c19f048d4a560cf9340a5230db497d526b86de4bb291cc5c12471494e0cf9334a46b067c98a51d1a65a4742908c7b3259d470e94f91c2920b0dac99e49038b0a4caa480c45325c923fe39d929491fb01bc91a43b9872e0ee247dc21f25fd23c61b392f891df0dbc98148eb81d64b6a474c3612599238e1c592de83df18f40f748db8f8e1a7246cc16f24a522c61c688b0919700f493548a1872e4aca44fc03d2515106e3de929086f70d841bd423786ce08da1c7c38f083522660c68af287830e341e043c7871a0f1a152c365054906d60cc81b4836706640d941b7833206da11cc367047108d61b38234882f0e3c20b42a186ca0a8217ac36305e9095e0ce825686ef0d841bb437586c20dd21b9c36106e50e8e1c583a290bb00e4908439f87160e7a1d3c38b074d12be1c884ae87870e341e143c5871a0f121e4c38d079112ae1c884aa895b0e44256453b8b0a14ea22ec58908b9216e42e885a909b2174426484190ba21023f4c85d0fd1059e45081668ff722843fd487d914221f2440c8a11101213e45088988fcf22843f3480f909e203a3eec84f0fb9003e44f800e8fb7227c3ed404991960122464c8cb119120ae465882a9047232c41148a991c622a241ac8e31069229e47888a691ab23c4477489791e2225a422c8f1108920ce4788832904323c441048ab91fa22aa3e9c8fd0fa5225647e889490ff23f443f484391fa210a41bc8fd106d230646088d8913b230444e48939182224a442c8db110921e646d8878912323ac448488391d6220a402c8e910091f2647487c8910f23a4443478d920a1e32469c8ff0f192346481878c915b24043c648ab91f61e32355c8d50d5522a646986aa914f2344355459b9152166a452c8a70b35228e452859a900b228c2cd4803915a166a3ffc8ab0b35059e40281668faf200c0b347d38ffe059a024c7d70091003e3e9800e8f9f1f3c00747c98f92003a17bc36305ed0be61b182f88a73161429c450d8b0e1432288c5870a21143e2c3850e88bf162422f4415871e105220cc38f0831104e1c7841289630e44258521389d2484a994c36b2651493e2c5924ea613067c984521587264852971c58d25c54c460d09310a6030dac98052bb8bea4aea95bc397256d4ae61cb92b8a57f1af495f52a5872e4a92932c38b24c949fe028927ea4c7068c931529986c64a628dbc397236d4a361c6928ca4af0e4c92b52a38b164a8a928c36f24a12eb62ba8bac848b0dbc122424b86de092a23ec58f08f908160d082048413068410442078342081a9a7c39724290ede1c983b6876b0e4c1da454d8b1615321d9c39307654cce1c983b887630e4c1d8442d872e10b2213c397084d10961cb842488ef163c23b44758b1e11d223dc58f08f50ae61b682b8857b0db415e42bf86da0afa261c39909850c5e1b5831686230dac188430f86d60c3a0e5c19f0395071e0cf81c6839b067c0e6420b8342082a12fc1a304bd098e0d1826289930e6426441c5833e07121f0c39507c1148e2c685228a431634290451f8b1a147a15dc36d05751b961b586e484cf068c133426183460982132c1a304c908360d0820c87c70e541f143df872a0f7a1edc39507b50f761ca83dc88530e5c214442b872e10aa263c399098d146e2c6851a8a3b163428e438386d20e0a1c2c36907090e061b483808aab162c2aa45518b1615422a7c58b0a9d154e2c58552a44b0e5c912532f872a4cca987c2e1265d4c1e1cc9306a5eb068497a45b98b724c3a969c19125a549862c69260a51f068c947526f86da49ba91bc041246d196e0cf865aa69b174c36e534b80a60722123c1c5039617bc123534983061eb2400c80102cd4d1e01c83a4a68b174c31593438b521b7240cc8e310314d060769314911b2284446483b91c620ea99fc6730d31)) (q (ReplayFast.packedGroup 6 0xe9c9398658a9c707941755283828a0d62936c3a525fe12ba921c02304bd36d66da8cb4a47f16bc1304de1802a008c04b4db586d60db414782610d6636126b9c221035135769418658903f48fc20b47db903e1f6c0354d1f8d624bf20cecd1f1aba06726b4c5af041935761b6836f03c6490a68bc8730ffd207640e83a29a070dac1b6836f040e538c102419da9f6067468b85c50b86340a68bcde10ba2345a0ced4fb033a347a6abc5af0db934e601e8077028a025a0cec19d1a920dac1b6836f173b098412f85a9003a0732452c20d045506760ce8d7a84ab01d41064251828a08aa0ceccf91aa20674a5781df04d636d20cec2511aba54140ce863b1a6906761288d5d033a1aa412a48038f9a182212ac255039e52ba12ac03b29d20db41b7804f039a169ca8381a9101a219c6ab8d6907d60e8c22784531ae6536c645419d80760e2c5ce819d06d6200c40794af039e06a4135820f042a095497a81df1a71094601d838b173a067420784390c72095412887ff10062294433880f117649b41d14b9d86da0dbc2ed950084ab1e7c1b587a906da0dbc10795070b4e19240e6801b040909461b5836d04aa09445ce550786d60dbc1078215040e34d2a82c36b06de540e3238081041953ee68f836d06de53ec2ce9501809e0732a7fc4330cb153f631d8804a9f7532468f836d06de53ec03281c4a9f7013c68f54f98c7a105aa7bc015266553d62d38428a9e70dac1b694c4a9e3222c438526988b249a2a77c7cb116153b690e8c09090a2932a75c79f02ee13e427d8550a9d30db41b794e78bea016c0e654e58c421c8aa71c5a700360732a70c01b012d537e036880d0fb6023aa6ec5df0781536e29e92a4a9b301441f054d780de18f420c54d580da023aa68c5d729a1534e204932aa9a313ec90a54cf86d60db4a66c0d50d7a099aa65c5d5080a532601f83b4a98f0dac1b794baa98b1acc13054c3917e023a035c06b011d530603b8096a97f1ac4a5ec5d30dc152ee03a8204a973175c1d852ef87d6177c97754b78bd20f82a5ac6a9019612baa59c03f08120ed2a58c5d7007e4ccaa57c36d06de52b602781c4a9570cc44744bc1864e0cc45e054a986420394376824f05860a8c474883710a1529e3dd9393831a4e4a9d1d3a3035152960d0819f0489528e3e186230d314f2e35d93ca8eb31cd43ac5417805a4cc4a0b54a1810e0624099549f8bae495aa4ec6d10db24baa386c6e90a521c32a4dc66909261a3a9e7c0a9279d5266445859aa92f4b8ca4ac7910f421a62a49c1930701524608d87490aa1523e9b5837aa91b0404a45c73505ed52261a492f6a90f1bf415f5485869a0e1a90cc79324320922a41c6ed01ca0a92172c2e528f9520641d8846a8ff17441d2547d8f8a0e22a3dcfc503ae4472a3cc0f50a4151bea3792c316f151de2b1855d18b151d637582a4a8e73a3c1108fc2a8e339f41108fb0a8df4b0c635865518713946094812b1ca14d662ff9358a8db3efc88982211d1551ae07b8522a8d31ba438854678216051aa32c0d3019e0612a31c4bb0af947b68f68edf087647525c0c6530c9e2e02a30c4b30a35482e90591d2a8bf101c9ff545d881618c2625ca61090a312aa2dc36b021e06129fbc0b10ce24fdaa2cc10f0629515e33e80b308f551567d98e7f042641aaa13c0e5284d514e18e938983d64e22a28c2f906f2211442953db86964f6aa26d44d14c1513e0879300a89b31a42488c3aa8971acc37052d5831a4b543dd92b510a20deaa24c0851cad5066081855d25ad4b7e39b94188c6706243d9808725bd18c6318859d0c654ab60c487e70ff64ab29f1c10f27c5511e07286ed02ce20fc15141bf815e06fc12453dda7ba02faa22c03d0129510e259851ea86f50dc08a825ea88301dc9f654298cfa50a2a1fc243287b05ec15f5437a51e50dc130543b8c8a082aa1cc7330eb12abe557856b187550de35d8550a86b1e6493182baa867093c94c543181ee1482a17d331049150b61cc83970a9d50ae1279094a85302cc124541983d64b54a0c82f8a84f1bb4151542588f24bd49a9542380c248bc07e5357a6ae0302a10c553283f05d4923541d85ae0e24a05c7910f26502aa0dc7fd026550664228826a82f07d4924541581da4b3aa09c24d05755046427884aa81f040c29c540d82ea154aa05c1b9049205ec15e5409835a0b1482053af86824ebaa03c1f326a702cc9a95405811a500e3ee8868a3af163c23d8185079e475a9e6c36b279950068d58f5109e6462a9ffc03f07654ff62f883e09d873b0c86a53fb8b3e4fe62d786e0a7cb07e49f253f7879e11ea9fac3cb08194fce3fd8858a7e3029c05f53ef80ea4fb601e8098a5bf193c96f53eb831e051a9f4c7bf25114ebe9d881f3070e05a40b693aea7cf1e6c9c653e584b200b235bc6b70e014f8e0f992f6a7c3042c086802ca7bf03b429053dd8fca1f5a9edc10f25ed4f66085814aa7af1e443cc8772917f1f7445f53d590fe11729e9c43b21bd4f4637b87aca79f19ac22e53cd8e860c4c9e5c6b70f594f263e38386a78f19ac11b53c5831e052a9e1c7cd10114f06912847ca77f00d404753bda77a114421f90d2a77b436c21d90f2a777191410652df814a19a496f53b98d5a1b829dbc7c7266d4ed605280bea7671f0499b53b183e61e3c3c9831502ea4e329d7d38d0f36) (q (ReplayFast.packedGroup 6 0x13c6aa8cad1a4a55cc2e18039074a21843e6885f2482162c2c786b31a26065c14182891b66370c0ef8247054e33c438181c504c609842d392ef0466008c17d842d034a35040f78e049c9303240638d989a970b6407e4d159aaa32b469295730b8600e41d28865112614b468a95691a4a14246b54d159aaa32b469295730b8600e41d288690fe634840bf858d02e2162c07e8e4929320e6495f930b018a037c6a58de11a2952666568d5500723494ab985c3074a21944498d6b0a1214b2724c11f01be031406480c7261639246cc530b8b1a162c983c6b1099139263598cce9c871acc36e4d15990e049c68a4d4b84ee352a6c6ce4319fe0a246c64e4384ee09cc6804c278862309a708c00107493776a4c84ae9a87112c54d42478f2a05c402781df054e33c417585a904c20e1c15387ab0306091a699c2a719e216a46a14d2b89062c22656ccad1a5634cc6f484eb1bb934ce27984e91c7d34ae6958cad0996548c6ec84e91c5134ae65684dd09a63772656c4cb195a16842eb93071a56347426f8d109a57349465684cb0b424c1c2eb8e432a9600fca9b83b3080e34ac2699552995b132c69283b1080e4854a9b930b1a5613ac26995532a4638446568e49044234ca695c5c51c0a328c70c8d2b1c79554e2e28c9f1c0238547188d2b88b6558c695530b89964c2c6898d1109d6548c68e4e43aaa6390c26f8e2caaa713c426c8e32a65f175c90a4d5b854e0baa692cd251ab5350e130824785f6091a695c2211a85349e1448d269a4b163c2c6932f1a41348e01e8075012d176e2ed954d197217842ef85db1a56554c13b82831a46560c6924d238b1a163c691558383be56060278cf0aaff1b541af557d9176195a6d8c17f02e203f2691cd93265e348a692c58d0b1e36c49978d24aaf7077c98455538b1a163caa9557980ea0822abbc58d0b1e5472abac2a704c155ce1f883eb1bb93226644953d193553f60cd85bf29f955c61318316aadf4ae46b0556daa6635aaab5ce0f0a6a38c2ab4c4f72a45192e3258604aacf0bb496e4d478442084c6a3556588b65542aadd55b10c130562848c149a6716fc7128d331a86116cab1c8b710d6335aab0c58f0939557e2e281a8aaa717842ef8cf5265e3422a01d403074554862c584fb2aa65482254c76b0dc50efe25483bf0f9134ce2c6858f1a664cbc6fc555d8b16157461b555b8f9a1812aacc535186d34de3598d36aaaf01aca0188e2aaab162c2c792b8915b23844565521a9a205c40bc858b2a41554e3b58578aaa3011c2f183c4aa9f30f42bb8a9aaa9b0144963554b8f3a1e542c585790af605143b754f78b4253daaa4c4f92a4555162c6858f2a89551e218845b1851551602883fd07b9550e20394c8aa8316342c5858f084e1094011953f8b5e1322a9ec58b0b1e0204323842caa771acc1325539806203241c884dd0fa22402a9bc58b0b1e109c21280130b3e4ccaa9ac2fb06ad54ce2c6858b2a3d54c617d8354aa5f00ec9d183a6aa5b11441d353c781524f1aa95c52d11222182a94c58d14b616342c78c45090a30ca464c7bb0cce063424588c906f5549e3dd83749193232442b53ada75a1d5aa92c2771925548e3589306aa43051c2bd551f87324afaa8ec05107b9546e3a4811b062953a631c93bd8b9253a2764d3bd1d9154660c982e70711545e0cf81e6a6ef016c9bb5515892e11eaa89c4f9076154463e187288e571efc395550f85ba0af2a86c3f70b861c2c0ea860a8367011c0d954ff908a0bdaa63c5e907bd51ae17d92f4a4d31f0c3918db58f421a5a6d6c73d0a99369e2d481ca9b471b2c32786049b3f08242d381c89b2b191c2154d8ba78606a26c4c3530461360631c844119ae49a432c4d6d88b2335a046c06d088202326a8c579022216026a6c1110aa9350e31c868529fd34de17d82649a6b49841314cd780da18e466b41f18c76086c0f84cf1854e072a675c73f0edd337666e83c099c722c466ed4f10959335e2208416999f0a9c1314cc181da147265fc453074532ee37f946a9967167c2ce846107be006c2144c9180a20f8a04ec0230139032e67c8db50196324413882771981324665d82891b1515fe0f280fc8197322c67c8d51019636d42bf8ccf19760a3c6d6457f99ae132ca878c910afe33aa648c5d1007632441d38869101e337465d8cb3042a32fa66ec27719c634da648ccdd1922367a671c2151b113376671844f19d5324610a844f1a85032e0658d5098ff008c04c40cb9a9a33e46da80cb18fe36d413b8c908197032c66e84ef1a6933760658cdd09d235b266ecce32a1e33c42738cdc9a6b138466e40cb819634d466bc229298d032e6a480cb199f09e413b8cf08197174401d80cb199e32eca878ce3086e0e9c434880f197e08546754ccf9b4615fe13b8da68197032c6ca8277199d032e6c085d1007608546d18cbb197e201c406888710ce0e9c2278ce3028a1dac2bf85330a7a335c065950c997f174401d819d06da0da40d4826b039e074c65f82eb0e3e339a6d1c2152a1e367e13b8d898ba200ec0ce836d06d2367c22783a710d2203c0d48283039e074c6c482eb0e3e368aa87c36b06d205143b58358aa1b1aa42584d4d9a9a33e46da828904e232eaa85c85b11cd54263dc837aaa0f167c2d786da9b6b36d467c550584560262a80c63b0cb153ee00d8098a9d3) (ReplayFast.packedGroup 6 0x147ab0dc169070d1ff62b487fcac331b443b656178c8255e2b0ac5e50c55584e1e595fc9bb319e46ec4f819f02133c7b24b6796ce2d345aa85271695584625c92eeac1f16ecb06c399072a146aa0ec1a307321af42dd42d785ae50740dc88d892cf258c4b385baac170a3481a560984f63f5a5b9c737021214e25b6cb7b0a522dba5b3cb670a5214945b64b6796ce14ac5b956078bfa180c56456058aae1412b01c6b10dc1580625a92e2abff1dac36f55fd896a146aafdc52b17d957e617495108d871b0c3ab55f7816a0612419c24f0dd60a44419883102b657da419c291106220cc42188df05ee1de438755f7906e548aafac4551d693e162908f850a35309603c8208982330943638c10abe715540b985228ffb1d5c3fe8130abe31cd417a55ef96a22d942408b5eabdb0cdc53a55dd8f621b0caee53798aea4de2af5c2fb040d57a624c869aabcf021c53955e58046007405a53a581ee0afa813c0e50a193bceacc93a49c3b387477995e5207538b671690271dea09ec7e955e584f60a3c7ed4f8581e2131a7b4cf5f1ed20fac7c255e38aa6153408a92fcabc3235446f4ef39c3a3bea714ce291de50a9641d82a4ab3f567c0c255df8f521e9c3d082bf060e0612aeec5650eb9576e0688184a43f487c7528e9b08723a72aecc5e30791575e21c88e2abab03dc15e55d38f361e4c1a58772ab9b00ecae641b38bc606caad6c0d12b5957460c5833711d1573e44b8852ab9b4e8caa955cb80ea511209bd267083104d609a8153026d572601b81a8ab8f021c56055c587be02bc121400180020e8aae1c14506bd570602b81caab7f03e40c24ef3a0323bcc13d8fceab7b01dc04c55bba53e0afaadcc10d022e0d72734d00f1cd210ec80f558dab1a403c2238e68ab6f12dc01655b58ca2194c60355b382360c5a611cc230caa300a805d00b203e403c21b9036ab63016c0e442ad80ae0ab2583c6510ca62c1aaccc0ab2b3156bea858712ab3f05d4acf8242ab5b0bf413255ab849e548aad4c7930f421ca2ad3c7b10d8a1c42ad2c65b0309568e027804d057d566eacd8b2b05862d0aad0c2fb1a493e5613d8f9490e749cc4714813902621cc94642ad855a072a5a3cb570c9e2d1a22ec44108b949c60399270ab3f0c0403e93a4ab3b0c04105559b858e0b44591559980ea090aacbc5770135565633e849cab27051404d5591a8ca1322ac7c7930f421c8a80ec1b92a1d402e80e900b087a400a80ec439089e40725a2c40300a2531a566cacd0c9e2b025a0cb41168a193c59b4b33ab1e0cc418d8b32ab1f2cb41938b449cc3398480184411cb9398622984391cc15636222844d1cb947be8ef91ef08763ba2ac5c075013156260668262962f2b245818655162d561e02883deab0b18e493b5583847a081aab1c10b01ad505ea529416a88f161ca23555d8c7e10aa8e0c5b5238149de2e49276a9d310e4a7448c3a8e64472319c4910c650ca619488c2a72b06349ca4e1581a238526b9c0331ae50efe2e183be8e570dac395550d8bc25432a96c0352a5948660579218a54f0d9c95355538ba2554aaaac7c70711309e2658c26aa2b159caae550f81d6543aa89c5d72a2552363389514a7c70caca46490186924f8a1c5c38b120107be0cd81eea5370b34375929aa7ef125c9fb4bad8b162eb2aa9c03b0745267eaa99555133e0c7c49e555586420cdc4965553931626e4195892ea7231214053818d272223a2aa5c35706be043c18b55498a7a10aaaa3d3a5040950c637f9430aa6f17942f387aca9671754a5955298baa495aa42c191290952662b99498aa471bac151551980ea01c4924549989664bba9a3c023002a050404b52ef8222154295fc7a10f361afc990524182e605ac0a4521d8bda0f7a7c8c05503093dee90e8a55091230a27b6cf6d14be123452a4f6d8926123c61c4e379c6e3cc41388ef89c6f0a241398fd69c5b38b413b828f229938b67bd82791e5938a6714827904ee3db2714cf29051e44f270ece1d22aa0a3c79a4e1d84f209dc7c84e19a60a485c0e54e1582f205dc704d3cb04c938162c38c5e9c0312942ae8f7e8527093c1494de98c8e02042ba842a9bb319d42dd4d418f36491a22fc0a70916199c22f454580fe15142154d2580ea082a68ac7930f361db2651c7bd0e4530ae3e29518870b06441c24c2789a613ac2748de92a46376254cc43308b630aa54ac28f04f633fa1dfc3eb268d091e692838d02e205e42c5858f048e55246138d15194638a465c80312a42052471b81271b663804702953d084e35040348e3d0336086c22a808f15322a541df87d89c0314d421f8a989a2b091caa48d151c0254847164e019a2a349412385090bae5484aa195291c3934566928c270b1a05c40bc858b0aae345428481491b6630cc2b08c5a9b6716345544d158aae309c12395490bae05c40bc8c9f1972052409395431a863852613c2472a92175c692858f0bf25554a688c271a2a36cc70095432a8e38526d9c5d72a92534468a95550b1a162c28495431b6637f429a8c5a9b671e9c3ca858d0b1e30cc62284830d3e317268ad5551c5a382428495430b1a163c70e845b188932b63428c62984f091c2eb8d2529a238dcaa48e292aaa381429a8cad0b16163c22d8c26995b550c70c4247848e32e2216c5092969091e68a82471b3a09dc68942479a42)))) (q (q (ReplayFast.packedGroup 6 0x471aa28c0eb057d0c7618e81eb0f7619a4b64823702ae0574a2856c9904e4ad4422885105f2054c9b8482da78e4f3c440882cad8f185430e91c6848f091c6bf538b8f764e2c1ba56c58c465b0e3e1869ead8300fc03356bf85ce1b82095c12702563c3a9b4d3691d1d3b361ca8ecc98db594c636565b847a5acab08ce8f042641da81cc5d1207112d637b84b4ac031edcb2d55fd8dee57f29cfc66b273d560e32095829ae7172c6b955d58e8258429bcc73d26f156c637b9600a89f1bfcaea4ed78bea56c25dbc34b289d2e8676b8c1c95b32b645db8ba117d12ede16482d5176d2e861668ba0ad7b41340e88fc2961f2c3c57c521d88ce4872b4dc1d320813a7622684331d3945ce85c90a908a639f2766c5ed0b753ac67588eaf9d9a111422684331d5d41668b9905903a63f9a74fd69b1d3e11142268e9a9d3f3a7c2299160ad3745d48b484471d490e7e939839ea45b10cc8af522bad161c24385911e9cef48ac73b922d04263a42846c1d3209d3b5eb4d8c0c9ceb39d48468ed7042640927d2d6a11ce3139c2748f229cbb3974110821b1f49397673882151cb95aee0ed881910a95ae631f8424a37b1a146184ecd9d9a10d422391bc9d9b3aec2178ecca0bf469c82f81d31ff15ade7df911103a64122b5ac5ed08da561ab59c04f22f15ac63cd87a10a4605cc2a856af8ac2314a831d1ad20c6074c7ff505da0ba3fcc0e9918c9e073bc478181d31ec55a2674781d31cd5423e84790ca9a572c446958b0089db5a2479184ed1e215a2627884ef21c153e67dd910103a6411a847cfb303a6410a732ce65211d423673a908ca403480416482d5177d4d7e05492a68bdf17bc0e35083a6be5a42346c68d2d213ea631c863b210539d67d482151ce93ea6731821b1f513eae59b82c916492b665828ae905962b6273bd22b042a48b2732ce771f56086c732508fa11e3b7c1099032a6bf4d7cb44532d8d1a4dc2900cbf9059a2ea2346d35f0d19474603794f89eff134c27292009e8f13ac27184d11efd3d0672b8eeb024e3f02007c047001d3cee996903523a24cb4267902c89b73cec7a384db1e815ab610a9066ad571dbca6887728b9f173c89050398b92170c81c56a98b8a172c2e891dca2f317bc0e4501ba04a10e480d516b88723ee22e6c5cd0b9e17448705163a2c613cc26e9178a2c745ac26f916295333f147e18fb91f6e2a647dd56a7842a3c22b52d073042a444ab51d11509e63c6ab50d0e121b213ac788569f90be21ac20c409d802a0272b4ed103042a41c2b4dc52718255a664e6848d13f12c3e5898529161d39de10a8e76ad2f11b404f51678346459a9aec22126b92f9635e8be4a58317249605081a10208547f056959f7608847434a998d0a2a6283cd0792d2a43a41f490dcad2b0fc41fb90d0a0f3439c86c83eb222141ae83c906aad1b3f0c83b82152239483e219844521a541b683682151f6941be7db821520dd4836906968d21ba0f9c874520da1aa438c1f59100a0f3483483c82111f89085e10b920f20f141ae83590cd042a3ecab49cea5086a45c2b48c7bb06f55a3e74590d921e23efc21d95cd8ba25732346c7bb0d195a361f783f521a15a2e85991110e0e4452b44c7bb0d115a1e06a8500ad0b07cc087834706295a0ea21857cacb30454b2c560f89721602506c1010aae2832523c3532555285eb00960e866f285c19b8a46ad0318fc2318424a9ff53fca91567f8f521e9c320820d2cd201e40c2478d86c61bac163824f0f1a2104426967daa4659ee0ad82f6ace715c43b64a3d84be008cb3941b5808e06d2506d4a117cd0cde19b8a0d065628f2a7fd4ff10711d663278758ace7097c00e9672a2ff093c5e94b938f7245fa505c0a7014a2e4a19bc321066e282ab3cc4851891542ea859468978f1ccc5e34f399e72448c13b8fdeacef595c1155167a2ce00b2b3ac1e700ba0732b39c0b522cd290e1e594308903290451f848114852f9606a84c6891312242478be4abb3011caec4a1786620cbc50b56718032009c04b529d8f361e4c94e56138f42584c6ec566fa53e13f2b36c017004a025aa70c01129c158666f08264abe71e6c3c99618abb71e6c3d095f2a2ff1ec45fd51678f521e9c06695da9d4745fc751845322cd59ae15d81df057d59a603e9656accf17f470e56658f720dda636ca8b17920cac5fd4aaf955e31b2b31c6e10ed959862f683e2acbf10ec7b25659acb21552b2ec6b304c5596e3dc8bf6acb3154c25d8580acaf190410656558bda0f6aa3cd60d28f1594e18d8bd7067a2a02b28c22d04620d1c106562b8d6658aab27c1a104595936a13824f1791592eb2489fe97670b445d9564993e214a44e056478ad6158c61b56218db234529f9c18b065e58849f9812c956b0cbc1988ab4ac8b18fc214564380e601c40c2564180820252acfc7a90f4e08f411f959ea4f31ea43d39629184a49e2b1fc011002602d2b1ec0d105fa097ab1dc05507bd58e63208208ac6f093ca13563580fa0612b19c5ed2b0d58c613282beac5f18fc8db562d89fa141435886dcac57507428055b7873256dab14c641040d58462b99610a87f06840cf81a3287d50661979418ac4f32442065625835a520ab11c7930f4253922f2c5e50c5958860c5832f06ed19fe2d485af0cfd587e46a92f294df0cbc18d8a6eac3b189434d44b5896a) (ReplayFast.packedGroup 6 0x5d5c20a888318315d6637b847f08f60f2cbdb5757aeb25d5abdbc58508fe5ed692a9778af6716144fa48779bca38ec2748cec8def132c67d858308fe21dc923847b072e10741e583d51bde0ec437b92ff0b76354c1ce89bca5ff5c6c35892fe8def11fc23d83d5248e10741cb8cfb0b06382c4e685bb0dee4bfe356817d0a3d382e1cb86b1139a16ea6f7ccfb08fe175c2e986971a1637bc6ed8de307f21a1460d4def99f6175c68585d3088a5d646004d0b9bca38ec26784e11c5e14f4720487799f611fc33897b510ee175c2e984950a7a11b46f7840d1836300468592ff1bc9342e22288838d0a378a43bccfb08fe5ed435887a12c1a19d433c97b30b75125667d85d70ba65ec46c184151b9e376c6f183f90d0a125220ad759082a104c7058d0b0d0a5c7a20ac86b10be21dc44184152aa63462bd8ccfb0bae5ec4706842f1bc95ed63d0979b0a3e11b46a057b38ce21e84a0a96988def5e043d692470dee10742dd57b1886611146e757058f261e44b8257af8b5216b41ea97a4af5b188434f57ab8922296abd4c11500594c5e2c38589262e3112624c491189157f625995fd28c214743cc86fb02e603d42dd84230aa95e9ea648deeaf4b376423a847b083a05ecb9985ba9bdf5e946ed83e71bdd5e961f683f31b955e8e6b783f31aa55e863e186230f5a5b9cbc0579f8bd253626a0c17302f635042aa579d82ea11bc2aa5793af26305abcdc51d0a3605ec3d0847aaf3316142c38c5b0f424b8ab7bd6f70b755e5e33896c90f595e562c2979394ba5e462478c36af1f05ec291578d82ea1552bc5c49113995e262c38a5b092230cabc3c73d0aa9503623a84770f365032a0fc54d0a9e1e6ca0f539b82364e6abc2c9bd122e5e0e24789ccabb7576c23a57818e821d142dd577f8ce2491abbeca5b092231726f9cdf307ce378abbdc5871866304c2478a5a98f7160c2f485f118f61eb2bbccc172eef30dc2468c62aeeb01fc21557738f4211b42915699ad3226f2bb8c64f1bc95dbe2f386f70b755db63df869c994b1124226933300823292bb5c4f5007e0ee2bb4c3e52991530602094c0800716242c28002aecf16242c38c44aecb30dc2c384b318655d8e2258ca8aec300d46c3887507450e3e2c4858500de18f41c7575f8b1216142c38c5b0796311a6cdcbe51b3512562c48433082612544418876aebb16242c38c451c0a5d6e33896c2ae131f0cb8448b5912622d297fc4431c8110562c484450d0a1252001c86f0f9621e442f841500060e8a6c3c5890b0a4bfa67dcd8719f60a3c65b575987ea0fcc71c57579bc60fe46ed5755807a5302ba9c07700595d4603a802cae9f1f2c1e1574d8b0e134c2969745110e223aba5c07100ee491a209c5890b0a18e4209574989964ffaa6ec5890b0e5372ba3c03f0812079403352ff80da10521d0c03909ba0e8497f97458b0a161c06484acae871bcc971571f8b125c7aba0c7c10705106631c8418a9db53b4600573fac52540c923573d8d9a1b4c6ec573786da1bd43d64d958102365202dc05b2e6d5cee30c86110b7531fe00a8c7eae73005c0128098a42f485c0e64fcd9f9a0a3c13c8f26abcf0224af357378bea0f7ab9ace1d07e238a2b99c6fb0a415cc61cc84b7266150ee181943a9f9b3bc413d8fccae5f19cc9289721ae420912b96c5a70b3e18ba608d3cb04c127b660886c90d8a303a4f5c9eb13da1b1c50349eb8d921b144f555a5ab4a49427c6cf8d1eca10dc7ba572b8cbe5c8c21457298452026ab93c6b90d6a1eb2b92c6f70f5a1ae4291572381564922b90c0ab04155c7eaa98885910a1252b1dd4c70bd258ec02d9250ae3b05149434885910a218ab8dc6af0d5a1eb2b8cc3f722295c5e38f95feaa1706343dc950b06f55c560c4833f010a04cab89c73f062d5c463e19288a6a302a49a8570f8cd606b4478570d8de21bbc2dd549b89261eec44c87e929355c060c69700a62b063405387bb0cce122c98a55bb8dfe56eab85c2e125215c263798722ae0f1bccb82c3cb259e05ec23d57038c425442b80d48f01815bfe17481e6a553185c95456fd8daa328ab7dc41f08f94aa630f91c6a54f1ef43b648258bfe1edc05292a9104a4a9ab7cc40126695bde012842aadeb1b3465156f382925bc604180caaddf13e499956bd8de61482260c4c10aa9555e2299556ad375a6cb2ad6bd03ae07547c943db87b65954b76c5f10f59598ea9b86289693167c2d7966291932cd45aa8b53157e28a44648b48acc71cecb3156eb831a52a2b74d4a5005a4cc402782488497067c12556e7802e007c03356e5831a4cb2983c505260e13f2b71c18d06f15a8ea4780beabc357843aa537b831a4dec05c567bacf611d2b50c6b10985489e913832d06362cba913d22716713e967d296a32d415b86b708b3506622d5ab70c32d06762f8ab6fd37b01855b760c680bb26d60ddab6dc5a92c7513b627690db223613cc78e48c98bfe2322b6cc0670096014423d56d78916529ab4dd0b72d363ec2b3dc3e100aa491aad7d5af06f5442686d910909ba3c72a7fc6430849054e0aa815329fd0a8e42a88511076210cb3d82a2adab15dc3ba56d3869e4ecab68c79b0f1e1a6293ec6130c36471a0d3c1a724f956ee07b943124c23b5cadd56cf8f1e1e64391521ba436430ab66c7990ebe328ab65c79b0f1e1a72b64c6190c22)) (q (ReplayFast.packedGroup 6 0x1e4c3c787910b0e11fc46d8131292215449778173096a148c28f8ca1189e2aa42b38e2b09a63392291c4150f1e33ec35881310aa205cc3c885870a3e30ca25accfb0da21acc3c88587096a31846198aa917a615ac19e8da11b8a093c1ac8bbb06fe0aea098c41519f61acc2ab87650a4613ec2b986cf2b621e140af81590b0e31846198aa918be0cf497988f70ff604cc09884471b1e09dc6824523882a33ec3b285230a8e1f0c36f48db88ea5e7492345478b0e31746308c4f0d6230cc3278e3b1c5e134c6764523882a33ec358879125c511b6bc7847a882b33ec23f88db082a1ac4356846d0a46350428f452399f61ac42c1979925fd11b667d84150d62236c2c1847f25fe11b4bcd441591b633ec23f84150bae174c63985232f624fd4600452388fe33ec20a85d325b631cc60c852311b614f4bcd83cb2f6d105623f88db183231dc20a85830a8e279c259979b07965e1263bc399072e0e54aed45479bb25ebcbd297810b76107492381810a8e1eb260cc52311b6105467d858508fe314c27b86f72f35148e46d858508fe148c60c83cb2f6931ce67d85d718e5306623f85850a46236c20a8c5319f65e6c27c960d186d1bde1e597928a47236c20a8cfb08fe1bdca0f940d07321ac4259851307960f544f38c0d1832148c9234c1999f619d47668c1918e7174cbab46f791b6105467d85830dee05d40c0847108de5c6c29187990aa212cc4f397bb185d1bde20e88db19f611fc37b8c730f321e6c357847b07965e141cb8cfb0b76175c2e98c7d18ed31ce23f88db0dee0e5c20a8cfb0b0631ec63983cb08f65ac4259854913ce30bcbac8c7498e7160c67d88db18f611fc37b841d072e105466185bb0bae31ccb068c2e9987105400b85a513ce0ed46394c7b8d6215440b981772ee65c6a639c8db19f6160c23f84b30aa205cc0bb97732e3611ec1e58c730ba6583463bd757180131ce46d847f08f60f2c37b841d072e5e142dd48db882a33ec2c285830b0e11fc62d89f113de313c66188db18c21b4439e86d91bb2508420e85bb18e611ec1e685f118f6304c3d683f529d631da639c58713e227bc20a8c4f19f6236c63086d90da2161462d847f19861cf46ec9421083a16ec2c18175030211bc2a895372ef613e420648db8b0e31cc66184150b0e313c2c28c5b19f611fc46d8aa913e227bc3388e0b2baa044463a874d0dba184434f4c75af0216ec20e855291b711fc338874d1986047c19e8c751b4a236c1ac4da58b0e37142b58c3298eb161c67d858518b61d34338811f18ea11fc7058cc313de27c49ba9293083a5c3436e4cc3882a161c627858518b615c42b98c6115520cf467d84150b0e313c2c28c5b0ae215cc5548c3318c2155c360878502be1dfc3ab8ca591ee1feca508a5a98eb161c5548c610b0a316c2c186ad2e364a4c1b4833d06b231d2639d77d18651ff622684471bc9105620a87fd0e06132c36f8cfa98e3046c9cd84c51bdd10562c38415099631c46398c33190216142c3841518b6132c6388c730aea03745544c8199f633b42268445190253446634c738b0a161c62d873d0ee531c62c2858718b61cf467d847f0ed631c4619960d0bae4d3c65297631c8131c6af186b1283d1ff620a84cb19f61b043c285850b06057c0ac877f0b0e316c4f889ef1c0a31cc55480dd19860c643fe8c610e7a5cf436686d30ed6578c20e8c7102a21eb2661c587082a31cc55480dd1c0a132c67d8da5198545fe08d8def8e920c4a6d4c2e70705369619e832f18c22fc436686d32d7e0e0a639c4cb082a161c2c18cfb0b0a316c4f889ef1c0a063c9dc8da51b521b8c3578587082a381467d84cb0b06161462d89f113de063c9dc8da51b521b8c359930f17763534619841d02a237bc62e86712e364a4c8bf8c729bdf161cbd54da999f6161c23f85d70ba637bcbae8c5d1b525e4671784dd1bc936960c785850b0e316c0888e0519f6160c23f86b1098a4bf4371930f019e167c2e9975d18ba36943a48313062e516c1a380b318494ee6088873d2e7a1b4c9bc8575083a05440a487ad269e5bc26f7ccfb0b0e11fc2e9975d18ba33b46d4c6851af936962c38bd3177609841278da50d0a36a220ac41502f637bc9dc858514ba3194bca9791182d5e5637992cea77337bc20a817b099633ec2c2847f0e065e5460b83cb2f7e4ee496757959bde5e52705c5d30d2d37be20a81810b0633ecbd9971b08fe148c2a38475072e382cbc28def2f49382e20a97b30a465ee423f854708ea14f420e86fb0de606042c18cfb2e365ef470597bf8bae174c20657bd899633ecbdd85a50dc15eee1cb8cfb08fe5d64bd24ca199f638d4221844b1bb632842eb934eaf735ecc23f84150a46151cbcd57b7980229342488c1a8a8f1e64289979c8a4706040bd858308fe1eb4291839507aa11bc1e58cfb08fe5e14bc085d32f621a5c7b68c008a47148c2a38474af6710540bd87a108e61482bacc5d72c1b3e14b06571f944612445884c7d8b063e1463e87ad0a8658366ef84451c8131f663b844518f93e1622184491bc937ce222971e9833175c1db80170b75220e2e986da8def19e41ea847a87df37cc1fa83ef1b95105667d86f72eb21e8420a88778d624b8a20ac7a12c1a19d42658cfb1f0a0f2c23684150bae0edc00b8ecc882b19c467d85852f6637642e997b110ee) (q (ReplayFast.packedGroup 6 0x4dac05e4cc385c6524a654c31f26e5329e080832b026532963e28da899430814056973e8db7167c36d4c95802600f49c24c85a5c21b72640c4fb2bfd31f60a594d1028d31ee2d784c698ef16a42d0862e98e716349e84c65a796099a624c48b26591bde0c886f698331414aa4850097a7045425d854e977b13ec0abc5d72665030e5db83130e861b8a05ec0bd02ae030a5ddc4e509c63c8a5c0c0a72dad27be053935708bd279e21c923c93631f1c1c149a7869e5d024d2c27b1f8d1d663d9875892cb16742d486e2926f0c9c02448e9840a01e4b1a48e7835a029433488f12742030246dc2db0dea1ca2454c53f0985136e8b184da908321047748ebd088a3b6243bc9a7134a00b2225c44b08923aea420c841088e114c8fc4841a3be11348e4483d907a111c22991f6907b477422691c490631e84b5982bc854711141514223844639623fec2eb01f91fc67e6913904ee3d9a3e4c44708a640923c6ced1089a111475a478997022dfc32a8c6e8eab169c2cf862a8d5716ac2d1862a8d0716b42d2862a849706841254637a7c2051a25ad3210d3112c672e9089201e084c75d442388c22d12047c031024a023a1ebc5cb1aba35ca17ac5e10c110a8e1cd91c3088e110c77142a185423e1c8ea84dd23f90a867c084e909a6473a149c0eb06da1eb415f830b1c29058e16481ad2081057e31d865c825704ac72581291cfd003e0cc800e82a71e9c3ca8698820f3bb47ee8fd50192137c082c6a70961038e08a80d680930b1c12786eb0e6a1ec436282a307ae054c41888dd11da23a414982912b4e1c3c3ab8755006e065c27285bf0aae038c42393e305ee0bd40ae815b02be03fc08281070c760854a91878d107a21042ee81630c06074c06f87eb0fda224429682a1100a1f24355850900910a8649b89b112ca06441a6814a82c700dc0d4880d0fe2037a071c6c50e6a1ec412782c707ae23b43aa87570dd6237438785bf0bf220c414995a709ca0a44151815311d220ec1509523284e074c2f080e102c6038c3c686610d0618dc21184b50a8f0b8c93d44b5832e00dc5f68bf713622fc434c879125c6510c2518bf31152158c40287eb01bd108e5888aef083f1f1c34c4153858e093c0a943d7906e210cb3e43d38aba503a1e8c6d70d9e16ea1d5c36f0cf61eb2098c13107562d1409885890b0a311c2c38c45096a1bcc9d485870b1204c462284b50de633ec43b85870b1204c46228585188e151c25a86f325c612fc4ee83ab07a20f5c4ef85bb2f020f4c3c48063005a108c2a985890262310c20f8aa301ba3204614478980c6046225ac5870b1204c462283d719f61e2425a81730dc21ac4356851e896b0f5c09885890b0a311c4ef89dd0b0e31141d5854707a25e043fe8555096a004c3c48cfb27f210a23feccfb0f120f5cb0144b58f120f5c67d96030a8e0eac1fe85870b1204c46228c4307ae161462389df13ba0f44bc0841f19f6155497186ad0b76108c6858c29012e12d23c4c1310b1216146238587188a11fc25992e30f221e8452b8c290d2e312208cc1192f511c4601e97528a8f16240988c092f460f5ca6443ab87ae162409883ab2f4e30221d5c1310b12161c6228cfb07561ac4356851a875704c42c483d713be27742c38c450b0a311c67d8547075603b4b5e86e087570eacafe4547826216241eb8587188a11fc206931701da4f7c03296bd0f221e8434e862a883f107c2d48546883f107c2c4813107ae277c4ee8587188a33ec2dd86b10d5a4b8a37bc34d2791107e09885890b0a311c20f85750ae60f5c67d86db8b5e1b8a2a3c589026233ec2c28c47083e15d41eb85730dc5148e03d8428896b11342228c94883f107c1eb85890262277c4ee8587188a161462384b524ae010499994992bfa0f44bc044b58b1204c42c28c47092b0444908441f8b1204c4b068c28882b1f2c1e043d7892a0f5c1f28cfb0ba6175c2cf81310b1246dc20a8c2919f6175c3fe44159952329c6428c950d0a37ca1f7d41b0ead0f5e67d85d30bae167409885891812561c1f74131826231cc67d85d7082a1e4420f847f2e0a0f5c25a8c012c1a14f497144b5826231cc23f8415083e5c14bd88c008263105420f847f2e0a04c4236cf6d2f6d04c620a8791083e0f5c0988cfb27521f0c3df86da883f161c20a978918ba1efc20a8587083e04c4bc48c5d0f861b7467d441f87ae105467d878502be161c2eb8c332c1a3e143b28c61083e1b5c2b98c5f15520cf465292f2883f161c20a8cfb0bae11fc1eb8c731826174c619960d0eca318420697b108de107c4f789f10f2e1e4c2c08c4f1a161954226844516de32540498141245e475a1ebc4b5058216142c38c5b07ae148c5de926f17ca49821ebc58508fe105423684b50a8e305c63989f513ee161c62d82c10e061e4c3c88cfb01da4f7c97183d507ae13e425b8a1701fa5d5cb96816d00c2491c210802c8a47161423f841508da12d42a38c170596148c5f945478b0a161cb828c5a896b10542c2858708fe316c25a9705182d148e20a85850f8e5dda25ac46d0a4610542c281592eee1efc3e38c67096a2fca291ccfb0d821e243bf871107f21c3a25ac8e710b652aa236c41508da1e4c2c2847f18ca1f0cb83977888db16142c38c5a826304c42c2847f082a1e443c98cfb0d62161c62d86f708d904c667d86b1082a) (ReplayFast.packedGroup 6 0x506a08ec7c1004e16c41cb839912da0e1c1a2876304160474bc6935492db19cc1b7816d02e2503c92887ad055e16e24b0d6d31365140e37b86e52e5d0b9648c89b327f24b4c4b0819105ca140c4f2496193d64ce41b785b50042009c2d885ab12c219cc3e386f70dca082c3a5972f2492072c157934892c34ee44b094850f8a2544355849d140627ec4b689d5138617fc245910092db5034327910292c34ce44b0896d140a27244e9c65313b125861c9839712c24dcc76489d292c34ce44e4864f0ca225824e4c393072e0e6487b910b2232272486f45038b6a168c1c983990a0527ae4f285b50b460e4c1cc89eb0a071b7428149eb832251f24f2c5a325a627ac99c85b50dc627924f5d2d3185627aa4f2c393072e0e6427690f92236443429a89e4a8374cfc0f0972ea7f3009c00c809727f1503e01385b10f361cfc1059248823b00ac01080270b6216acb97820b023a072c9aa816d030605ec1c482af048136b61cb83991b59503624289dea7f30e4c1cb93f8a80b0d3c11854018f820d14b0d9300a7f33b244e853f5927215a44f453d18fce02f29dcc67d072a0e5c059847ca74b0e541cc8cc0a7470e64295852513fe5d0c4f853858ce211d299cc11128591dde0598776a447488c99c5373804e006404c536b8b3a16a430884b4a6af1884b84534fa74e0522996c2e126cd4c5e56f9428a5ff2af41688aca9cd3063ca2d4e619cc239a2970c03d266949ee0c987c7247b0b641c451fd8ad22a6a8fcd5fb17f147de9bb94292a393f767b68af89dff3bfc1458da09dff3f7477f82751dd93f76139828d1fb9475eb418580a3935c9c26351c5868e4cea8b6c2bd22c717c437f94d8a2ab0b6415b51539cee25028a7c5f10de653628a6c645060608327e6c6712c651f6e7e687daa297590cafb48038ba2200a8a4c6b10dc5451e7c48ef904f23cc28a2c7910711407e3c786bea01f1ef43945003a006403c217901ea00711142199002a27750a4b22913a9aaf167c6ab51439bde44fe06a9260a27b10e48b6513b8cbe0912814d0092052137477c513981e238a289ac03d06b208c2844c6b1098d39be0568e6ea0fb5aa481c900f0b7e4032812c6cd0da616ea808c34d25e1200e01d90108b2f20242cb8802a0234e8c1d24707a0621c1c81a48db8f8a236a7f8c16d01f93d56a008ff11e92139c7aa4ff189d213ac8c74fdba852197a675c7c119d53f6610482050c8a0c4a7eac1a100a20e5401e9750907b20f4772883d1faa3b527ebc38b006a50127eac83d088a3ae27e8c1450d413f3e2c0857d1f3f14f42804f85a8c616027c0d6590af93d9e1398fda9e6f12145f54dc58b5e3712794d51901313c962428b089db3141c2574ed18f7e1a7a766cfed0e0a3fc275dc23100ea08aa6dac7911b6939be21092469cbb19c4b304e2f8de61ca2714c6f30a3d38563de97969c171efc99f46898ea623143444e0581d6570210bc319042e39ba47dc8fb1f8a08747484def8dfe4e926eec40700cd1fc685282771e451f6e3f8901083e31f6c0f84dc583ee49aa6d4c327049e50cca40942681c7114c07190969b47579c5144cdd8c86150c21548d78c325c32451cd9526a6109a325c07b08ca109a1d7c5a90b4218a2071c0e3075e52cc79a43af8c960ebc071845527fe16fc79984fb09ea3cdc7988f2f07e20032325c0e3089a101c796400d8a12177c1c6870509a21a9c46b800d00120f1c43887cb10da230445788a30c961b2a1d7c0e3089a110466e8407089a110407183af19bb3cac7948f2d033732cc23083b50022004ca7a83de81c7038c20380e3089a066c1d7c3fd2275038e220844d01c6004c0cd83b50bae33747148cb31c59066e1d7819a91af1a9c2ef85c70a121c142578889110e1f3446b8da2875f0a3c6e2419b9b8a171c6d483af09ea0e3407184cb08823f547eb8fd101921a9c2848081095e3e7c44594b3033618ec2cd85df1fb537166d483af09f642921d7c44d08aa37148a985d7075d371622a828f1fb1041e23083de81c7038c2cf86351b52132c226844108aa0ebc27d84f51b8a44fc8a39145229a52cca6483fd0c8e0e4406485c70d4e452c89d907d020d37160718ce38b3e550a083c5090bbe3772071c44d0882115407181072a8637ba083c0e3089a115408383afaa864522083c0c901c636a4265844d088213ec083954307ca44fc8a3914d29660ff42158429229644ec29984590bbe14246e28104820f5324071cda909960e4c226844108aa16942eb85d5075e0ea4071802d0086041c8a1914d22aa382c21584291966453c2998459227a454406483f10a12338a083c44108aa041c1478e051fa9041e6d483a90baa175c226844109460a3c7e88fd3085610a4659853308b2041a071cda9075217542eb859d0996110422a8e1501c633767e8828f2285038e00e80c5085610a429980e308b203c41f08107051e453c8a89155227a0fc42ef850919b9041e7ed8fd71f9e3f5408383f10bbe14246e2cdc51111385627a84bb08564502705d1432a92454a702cfd92a923f426f9c5d70dc51016202932a9bdf452489f95492289371643683c09b53113422a945f007e45245de8e2c9b4b09e4145828f1e4936866d08277051244d26d0cf5504e23cda0dcc1b904910f4e252878307a5363e37a970a9abb149c3894d41831a0ccc04296de9a17))))) (q (q (q (ReplayFast.packedGroup 6 0x26344eb94a912f1265623289938f8649522a7c5550a9e1cf42c0499182f603f24bfc331065e2a9a4a8ce8521a6114c87b493f8f864cfa49dc7c329c924e6114943a926722649d088f092330d0c1c245b58d8e0b44a8545a38e7e0d2498c44cda232279c87944a5a3de3b3c8df84411d790e663388698872b41a47d8821521710e4e8348fb1042639f2013c0970459006649d93a500320e4c1cc84fd004e27a41ca84a514050e5600c89e9004e24e46d689f70aba0e52252d3f507290e5e1629624872b00641c9839901c1009e01389f081c3484c7b084d32399009e00c933907260e64013921313ee12947ae84e52399009e01389e88093199c6244027803224fa010c4cd1eb900669d280192c92592c4f889a1072a27049d189e9185626cc2da814513c215dc2b9931d12fe280c49989f70d8226444c9899d07d209dc7fa4019934201249d289f113f600844ff852713d2009c00c85a3012d0086013801900ca254448c809713aa00842c383970732051409d89e1194a25fc4d986ed0f760634164837b10aa214441d88ab284e1cb41268d4d062627dc39b8998809327444d08027072600641ca809701c205140a093c90aee26cc03289c913be01242068621132a503448c49df804e268400c809701c215dc0a28141279226cc4e48065010611fc24b89950e0624644ef8933014e4e4a4cac9a1010624640c680bd0fca215c1bd895105aa27fa070c9e91342009c00c8097028a05049e489b302764e944f88393072a149c48c89ff0c4201944f0840d12a225fc23f84970592277c4ca80a713ee5c0407089c98f6a280a4cac3970732129420889c91329278e85490ad087242e24d8cfb12b9a42a22dad6711341168e2da85a30aee26c24f0c1412659276e0c78147138705cc07e49a19342270c4e849718f6a5c02010c36106ce00844b849d9846208b41a0820c93ab199c33489df277225c24e1c393072a0e644e189d5132a11044ed8eb293870e541cc89d9138610ec76d85091d81276e2848eac932b0e4c1ca8397073226524eac453087227524ecc393072a0e648e78509236927561ca839707323afc2848ec493a7063c996493393fe280c1988932939313a47b749c3872a0e5c1cc91e90a1247824d8c6dd263926869d289f093230b0c4c8499d872a0e647a585091e9d266e26984e9231126568dc85092361264e1c983950732462428491849323155c4c788f31076509c4f8498f8e661ed43ab4989ad4a3efa4c2c1790f5925ee26c84ef239525ce7df81d12091258637a82b892b721d466b47f9a3220fac8d34135826a06243fc49578ba254ba49fc399072613f249dc393072e274449f893b12ae474c8f584392405255e99c8393073227dc2ac84fd13d124ee4e88fbf07260e5c49d82891ebe3dc421c8f86927724ec49f814513a20e4c1cb918b232e10e48d4493b92762742495c92b06b1251e14582891f1124fe4e880270032025c49dc393072e1fd2499cca5136524ae9cd857c8feb47b43fa91bb08823ad22a6d2630a99248e17082628feb10e42298ec68d5718e421c86588b7314043b584fc8b6317440d445aba1b210e48784503a5020e921c0c34d194906d62f181b482cf01bc31e969e823b1e643b740e1872e0e64bc34049872a0e5c9c2402b85b2059c17d8380804326cc02480e1004224e4015811d275e0d3496994850f8a140c66189568a0727fc49b8cc3128d0b961a19222823b00649dc8027093a026408e402b8532168c2da802b04c60b940d289b1069a52143e292d30dba36946d042e585ca00640e793b9004e0e541cb849d013252143e286ab15310b961c983971cc2274216bc0951ced008614c802105ae4e7449142d78f8e16c40c886f70dca5554b97941b0b7100863e380210b6216ac0e781cb0a0624e2070c04913660384172411d87260e5c75889d081c3038408e87f505ad249e15781ca8feb0b644bf42d7a02216d401580270b624bc40a283430416099473b816712b504762da802b072a0e64495819319760b5c16c95551266248c08e93af04ca059a08ec93b127e0e541cc8927034a194480b902b0a1240ca070c7c125a624ac0c9923c809326cc172811d12c24ebc48c93b90092029c4f1898f1856038449b89e0809325849d789190aae0124070c1890aae16d40158c2b04ca03840b38985131225cc3d886c50e6a0cac1f7808712f5059e0c982d901d6451415d40e180560e5c1cc80ff020604044ca89730aaa0b64075943480934ee407093af072e0e641b2804901fe040c08089951342263c2aa8c2b0e5a1e3c4ce833d0f621bac97982c70d8a23cc47688e111561c3c33385f9267e266a070c3950732161c2c48cc113b501269d781891856059c07080e50fea270c615832b009227fa3fac395073214744c941678b6a168c36e83650fa6059c3fa883f109627244d0833d25ae4c744c849c99392281c16395aa9393093c9f149c3a74a27ca4b0c961136316d42d185b10b56259a4b0c11f004e006404a891912c225440d2944892c34e7448c8085023e009c00c809513f63a4432889d2823b26cc17289611232047c08e93b90f824cdc2ab8319068a06242da85a30b6216ac4b389df133227ec04280a7091604049c3496d8f824b9208ec0270b620474aaa89b102da0d141059354823b1f042da802b0b62047416b82632802) (ReplayFast.packedGroup 6 0xf12182c30506b1459e3d9864f2871204e1a9814e8c1f204c0da460d8c1e164430650258bda5bb200cc0192049455600c936aa28b0064a1748d78032235a6e2c0191b890f4600c83d08e2300643884c75803231d289bc0192f01432600c976e896b006425a41198032046231bc0190c6d41c600c96e8a0a700649f0503380325b1a815c01925513fd600c96c89fcf0064b864f9b80325cf27cac01924f93e1e00c973a9eff00648b34f7b80324f927b8c0192c25376600c8dd89edf006495f4f5d803252727a7c019282d3d2e00c92ea9dff0064a114edb8032494a767c01926413b1e00c926a9d8b006496441518032054275fc019238d03ce00c80f29d7b006491740f5803203d2016c019005916ee00c85ba9d6b197c45196b92e453a5e00c92590c8a0f424ebc9d71d6a067c78049d7804e068c74b8e1d03a626964d28fae804f067cb4d8ead004e083c4eb4027936600940d0801712c60d4c0134eb59dd6074c78f4ead8b4a16dc36e824b05c23ab4759c1ad12f93ab60d1819f207e3e4c13b8f009d2f068c0cf8e971f3609dc8294e978346067c1478f9493a31f0c4e84e6f8f361a7a4c2c177130932ee2d08cba93bf1ed44ef4e2186323bfa015c1930055377601f8ddc854711fc1514e1f88765d8270dc73d2ce52a9e7bd94ec9533567c553499d8b6e2a62454c113133916c601d85b08d731ae445441b98ce606e2260c18d2d21045608a84c09c2f1bbcb7a493980ea24e270ac6751cdd066e1fd819a99ab04c466a4d65826235926e9c1311ba5384e0988e1e9bf704c470d4dad826238826d2c1311bf536860988e129a9b04c470b4cc3803208cc1259330941b0c945064cbb8b5258aa419c2c710653126160922a954f190493c4aa186ca511a54cc6f92381281e2b396ae940b13ac7bf4a03831650624ffc6232bf127eeb4e8fba93ef172432b49f382124b7a4f8d13701c63a5a4f4c3730f720b044b089fc936726cc0d0906a91f323e449a49e590b20dca4e3d6e3122d26ce4d9896292df04442b9921092d304449e2495d806a01aa47cc56b0ac6271a16dc1a3033e0b6a179c969126e257216dc2db12c10bc60d1819f22a90b5e2ff868e853f03b4b5e429d841e00940d0801705ad092e14e896f049627c424e429d92de092c4ee89e9129e27c44fc86670b12068c0cf81a1294a090c48b89e50f421e4c3cd80a102ea50fc18b897d132e0a7447c89ae853b0d940d1819f03421eec0c6909b20e2411c17882f3053a0a7c46849f1833e068495949e992de067c0d092b313d127aeb89835493d325bc0e7824b033e27744fc891713ca3eec82394f903a61a0c6159315135d279648b896f0496122c4ee49e19fa63f9c1368ef48a771cd42af84110a7501260c6804893bf0c84b71424b816619f412549d783425ce473b49d58fee214c1b949d18c424b6a4e4c1a303420d2499449c58106593a4e0c34f1367068411549a18d065a6a484c11b1211267e17386de8ebb1ee4b80475b8eba1de43ad499d84b20c5a4ccc5eb03c64c224cac6452af1264e9928b0a931b4ddc4bcd1632521259e1a5814a927b3efc2698fbc926717842e281d30c151afe01c86be925f3c6c5dd8f1c925b25344a9864f12a9243e37885f68fa300e406486bf8fa20e922b4c01905ce0ba405880ad030205ec0ba858f0f8619c42b4890f0b5216842db86ef2e4e5c6c9e586bf238e5e0406b8743005a24bc2bc8063125924be0b681750292052c0498356925b5b04280490f8ad219c405980b10b1e243c496847f092e11a4232892f05c20ba417382c101422f7c57c8a4d17622e34b8081ad0efa24ca497c2e92d8211fc17082e905ce06040b681750142019c00a803d0292051c49785730992140438f907892631ed49d68374925f1f0c160892f0f5a1d8c2bc9293126224f45f38bf10a4a1fd249ec93d14b625c4630493d8a4a1fd452a8bb5179e5bac61e493198b22f446278a5917725bac5f6492f8e3241e2496c6710f861a7c00c8671016206042c78719258a1884308861907c211d432197a12ded243e174817b2f2a5b9c00c817b2d7a11a41ea846f05c25d0c25187c30b1e060433886f30f5a5e542b4811f05d202c40b681750d3e186448f97812e8e5b6400a803d098e3ac40a381490632155caa78c37176a2f3c084943328224bea2b4c17b0ad25af4234899290ef21dc1978be690ef2a141988aa08ad319c448a890f0ce21f0c17382e905c202cc058818102f605b42c78719258a1c7c2b48877123e304444f835904620d7c4748e77166624a691090ce923f00643a187472e7521de17387190ce206042c792c50ad205d40d081a32cda21dc187964f06bd15a600c86190c2206042c78e1511fe1ce40d0966d1cee593c4b3400f8bc6003a2aec55d0ad2319a095c12b2191243e4878671016202b40c0858f2eb64b14310861107c211d4321842a921f0064487891f0e8a1d04b9d86711229247e33881810b1e4b1448ac7c30d3124460c581891489243e4ca8175005216dc487890910ee1cf42a985550ae24bf2484c1a303421d2418b487785ce0b8443b8909125e24b449e89292dd624c2487c01705d205ecbca93352d7921de173890f016202b443b490f831606244884877acda0b9c4cf835905c2243c43b80871cfd243e4868911123e243ca54891490ef00a400b8877138a)) (q (ReplayFast.packedGroup 6 0x55842d94431886215642c7858b084a3582218c58f0b161564212843d086e10c40a9843f2a52379a218c431086e101c6aa4431886e10c43d387951baa102434f45b7802253ea2acc79505e610fc2d985590b6e383c21b8de68b6f113c21e8dd08b6716cc224843d1bf916ce70784311c4515662cf85b30b5e48dc25a443f8ab232ac21f8e0e8ab3115421e8c9a85e7167c2d3858b0b1e550495c842700364b1c179855702e205e40a485591c7a33bc7188cab1bee14240938db28ab3112422a954319390bce1798de708aa325a179c44f08a232aa178c58b05e22a9454d855915550bc62c59515140e30ba172c2e10dea363c39485eb27050b6e7a5914485731bb4813429d80fa03ecadf429b891631520f6ced72861059e21c81672aa504b62e9871f1c850116947939a804f03fc3968316804b1ed49ca4017804a5b9c0228017092e19c434e812d004a005c01381a3033e1e443e3945105e504b602280170ce21f0c09684972f5904b6b738025802e01141728065004a27f206dc45521bd009648b8017273a009412580a5137a26bcbc1875c804b005c0d1819f0582545c311939d056e036c01282d112e9036e14c82c7004b260c16189b6802f009c00b891b004a2474096890b0d06036a096c0171236009448e8027034604b40329667122504b60f28017004a16942d6812d2a2e0194314412d833e26844854025802e009c12581a3261e243416d8025035a0a74174890a802f0ae40d1819f002e0adc16e868313ae253a06dc1a30bfe387200bc017004e0ae4179806505e1005e0f6812d004e092c16d81ad002e009414e82e31299009616d81a30535005e09682990572009c00b85b70112021c012964f124900964d98351069a0d0c06d40179366009400b9739069a025a096c02705720a64179824b05b606b4032812c8b6f068c194ce571cf609e474942f385d62b5c14e412d804e0b6c178894b025a124c4a942f1857216b42d286290496029401389b3063208cc0d196750582387447c818d06e621643f3969901810ae601381a3033e30ac98782db0572019417496ff053a17e4178829b853642941428fae85e3092c4ba8981293625da15cc02705b6068c987824b1d66253a096c24b014a26cc18c82f1035a25d44c0818d057219a409692d50d1a529c10d895885e3092c05289b3063225244a9818d057219a409692d50d1a529c10d894085b7068c0cf82f085730b3c1618942853b068c129d0bb1f6209e4849402793660c6412585b70b4a1f3c15c802705e61b7448b89fd053a26bc16d87b904a50a764d989c106a20a744b142f3808a0b9633886232d8a125c91042db849602944d9831913fa258c4e687b92755009e15c8045003e005c4a7802700ce19c4310849705e50ae63e789b30632092c0d0890905b60ae44a9890b12921eec9ca812d0106454a15cc9090346067c15c42db92120b944d985ad069e0d4414e8941004e1a0c95782db0fc22562172c9090f9e26cc18c824b0b6e068c2d2819f0dba0b940138ead0bf225843f08981121a261c33487b30d1e233c42d96e3185625d2172c9b30632092c0d1895312162554334892112820ca4328829d128a5b9417289489243242c12589530cd225544d98319129a24b431996e512420d344a449098f9e068c03284a1120f426c7dd82771e2d23e64db89a30bfa26d2416c18f13864842413c42b08f91fde2b191968f9f11fc02287cf0fee19c4b6282f28fef27e4bc589168f9f068c0cf87cf129e0ae601386830e3e1c5415c897d0fc3092c0cf94088f9f11fc02280170ce20bcc3e1869f0c425b62179c5b70b4a5db436e42f1a07e3e4c13c9050808b245c02289cd090a2772096c24b014a26cc18c812c832b3c8c78582791dd504b64e294a6808b26cc0228917032a265c1a089c9025a28020cac917008a06544d9831913ba258c4cb89af121227d48e089cc832b245c02281951366092c4b18997126a0214484834503124ed44fa8a010fc2040c47c87f72e290116022891684a727149ca404584a606544d983190346067c4ee8935031201144d782f312fa0bc44f489c685e3092c0c480a510b21f9c17880be85e7092c05289b306320b0c1b988590fce271405f4045920e2704500804505e3021c4e64253922e065412589dd12c624d40f58189010a4f1c9d093b4832b26cc0ca8351140226cc0ca8343069a092c18c89dd12c6265c0f593c7104e2114af8824f03db0bc44be4195922e26cc125812d032a28044ee834b06a6265c4b181eb105a4f1c207882726f22114a2989f4832b26cc18c824b135226e41a583531316257c0f5882d278e103c4139379108a4e244d5412d93660c641259203135d036e4b582f312b1011608081890b12092c05289b306320d9c0ca80bf27ba1f7c3f092b5108621fc3fb93c726a24f8c9e78ca7025a07b402282530ac615ac06d87cf10f2535a910c19f2dfe5b9a901c7b523df5b8c8f6c8590fce22620b7c17702de5bca8f5c5d30dc547a625d84fc9f2301647c851e18c3e185c2dd51cf810e4ab28e6c0852725472e8298148a38f0204323820892cf043c4b351c1814e063404493ab082246fe05f877d27aa1f7a8ddc42b0c861dca8dcc0b1005946d618b818504764d2a4b4c57312d146c6049809101e9465e08192fb2b9e57428c8c0772313010404c4d179a2e) (q (ReplayFast.packedGroup 6 0x5362d486e0821332e413c81090b1e15640c1814d168a52cc28081530a1237e41478d0882a7042413c855909a61634627414d829a1e9c3ca815308fe1a7c032858f090d054e084858f00ca054c24f817e829b04243ca87a30e461e9c0a6818304f216342c788a7161e1404203869f1a56359a0c1c1091c7e0a3c689417f9c4a0a3c687414d821210c41bb8db10f56060c0e7829b1a42013c699410986ee36c40848d772ad21dac65c814d0a6e233c2c1812d1afe091c2ed8d111a26341c26e80390b860e9442f88610f961f3420d8d092a9a16740bf458391a6053467f4537829a0ddc0848d770ed6234c29b84fb0bae1b8c3598cfe8a6f05341bb81091aee1dac6d888d30b0614dc6bf812d19fd14de1f283f70a6d160e0a68d1285e3088422995cc829b0bc46aa8377021235dc0a68d7f05e2162c12381d30b8a176c3b5956911a6320427d85d72a8a1c0c371860b0d6622bc6cc8d9d0b061f2c20d458b821235dc1f28537087f13eca5c42f1829a35fc1cd843f07ca55cc1fb82f0887f35c41cd814d048e35fc0e985c50b1632e401b8377021235dc3b59569184e0e94401885f10d221843e5880f0f9a24cc38186051c861674aa6843f0442327c20d8c988c0b05341238d7f03a6162c4698c931ae636aa0a6ccb9006e0ddc0848d770ed636c4ab488d30b1e1c7c2e99717025a320436e84cb1b3236743358e490d4617440f28b4518ee05341f2926c8b17162c1bbc3771a9e0a2465c437786ee346a0bfce430e0605fa1bbc90b1a26243412382791a2235fc0848d770c0a13ec68383f70b8632e401c84d3074a217c3e5841b1a12163c2c6951d0802343c43188bb1a020ddc34284450cae0cec32c46059216344c4698cff121a32e413c82471afe233c68383f71a3616fc6888d1309a6176c2c6858f1a0e247401c83a52a9a5474430859d08021f34a258d0f0e061a14302490d9226243468949139236242c0848d77122e244c27d84cb0b1e2d1413c891d006e0a246df8dbb1b720fa420d85d10a0524766888d091a36341c1f4841b0b9200e4281491b9b62245c6c689091a4e33d248bc90b021235dc48984fb0996163c5a28db104f2234c6578ce1199a336c65e8cc907d200ec2e883a510be1f2c20d89091961244e48585d31b621c7c469944b1b1a32f2486cdc305123382485c90b1a3a37241448cf29217242c680828f1989242e145828d195d24260f085eb2b0109e60848d77094655a413c48f98046082a469ccb904ee33f23b8c3f10ee1233e08495211aed162e0848d770ed6162c0a2857c914f1634422c99316251f8610d95568f3b08540af47718a12106ca7894b48cd7364413b8cc88b6717ac3164583999a09dc6c94537aae616342c7951d1b9905fe0bf860a887f38c46fb841b8a124a3213cc58b0b1a09e4a8f855919b50dde31c863b1a1a54f467b42f98bfa180453542f38b8600e41d342f1aaee37c214dcd7f02ff074c67e41798536310a0b8c529189d05366cc85091b250426084858b05e630dc0bf858f0aae05e46b585351ac24ae4908410985e605345e782f917ce155c3ce879505e214dc54d818b0212233c61d410986360d842c68c330dd20b443dc9665021221420a6c2f305f22f9c0bf858b186e10fc0bc814d0a6e2a6c1a49489065e54f46df85351b790536179817f0b1630dc21f855702e205e42c78347029a4ae44228d6a82ff0bcc0bf8be705f310fc3ca8171070e52141a7853682ff0bcca9985b3179e1634619836102fe0c6c20d8c3b0dd21ee408488510fc20dda084c58b186e042439b858f1852060c2c1884311560be4333866b03d230e49aa8b90883754cc0bf82f30b662f3c2ab879d0f2a16342c588a7187a234c3b8841b2d41234e179843f2a6616cc5e7817f114e30f42ab879d0f2a0d4c17888cf8daa1db2453c58b186e16346198da9261e2ed22d9c43f0f3a05e41898349068e14da0bfc2f302fe1e8c16082bb05862ed221fc58b0b1a10fca8f82f3186e2d7c2c785b3257255b4422c5351ac110fe13c855702e205e421f8845261631fc0a448458b160bcc61b8b5f114e16ce2d988452a7a351c68d821b19ed2116ab582211089229e2c582f3186e163c95c8845114e14d46cc827719b5229e6cb827719a516ce6558c87193e085429a8c88887f0bcc17885370daa30ec5af858b0b1e16cc21f953d257239da2d9c2f315364c2c04e88a70b66321a453c127197116cea928c82887f162c1798c3716be10fc42281a516024e742c582f3186e55ac5af82211536040c3ce87950aae14dc3b98be705a21ee49f982770b6614d46cb485b914e234a422cd0d0a6a34423f0c18d14a91f3e01e94fb00cd1a0e00d8066887f32e42ab817902e210fc0a482f31536049c647453785e6162c61e8c370ac62a6a21fccb90aae10fca99853728de36ac13b8d1a8a6f1e743ca876d18fe4c2a21fc58b0b1e4ae417985570f3a1e542c68583087e35ac3418c791c1e51bc3b687730daa0c646868c3316be30a461b8c391876085429b87b70cce1ba413b8d3d11a6365c42282fb25322f3a341cd6b05e6162caac45b385e60d5413b8d9905f634fc10a8b5e887f16cc2c582f3087e35aa2d9c58b0b1e55ba2acce33051e344221fc53509b230b213cc43119e632bc13c8cbc88632a546d782771a390bce218858b0b1e0bcc21244318862) (ReplayFast.packedGroup 6 0x26cc00c876ea06f1efc34b879b2d553b2e83f8fdf042a456a40fd37f1f2518f62198eca86b726e41ad40f381ea03cc804445b885e01be31e806f08b6207cab24211a10e08448ad50359d7a03f2818c645040d003e1c6800e9d3b3a74b495027843a3a92812c21f04423a6280bd0a71f62087c85c5015ab1e1a62186c5d7076903de1b680f70dfe0614186866a842f085ca2a5013a0da437a804c5e70e014006b14841e9fdb15dc2824fe39e1e0a3c8674fadaa924c4a7d3d113043e3efa7c8d11107ea436247dc8fb1f6639fc11090cc9e8b0064ac74f3f8b8616fc86f4f2580723baa777c3f921b9173e2e585ce9d8b064caaa4ec399fa4e5a49ac36f00c603ec66189348cb705ec32d8248932305b44c84ec1807a019a759c07d2b393ab6a1e92509d2f33f415f4e738c9216ea737c4b70a3939a6b07857c8e871d1c3a191e09ccf24349574e5fa646521a389c7b70e2539563d88c6a9b270c5c3a18d929c9f174c49086dc9c9301dc23e4e3f85f64a3c2a886489c7b248449285009c671e843c987249c63032c4694e25a27e49ba711c5e92e6538761b5866b1b571b0c6d54e198c924322707c743062d37f63cc8dfc9a37346c4744e099fce1c8a6f3c6451bcd37f63248cfc9bf3033453547498e9256ca6fbc7bf0d3137c633683d12c45379e18182069bab1b145fc4dd18f1e39ba4afc95f07c1373649086e10b3a1c026e4c05703893716155866a9b1b15447644d038ec6363248ecd0302da30942d3891c9b8733f43354dbf8f320bfc15d4dbd86de091492480531b6136ee02981ca99e7006c6794d3f9fde34fc7a24db991aa1d6a6d9c0eb04760afa6d8c7ab039536be06b802c9b571d0c2dd4cf3802233ca639cc730df616ea641cc8317f1275e8a389d72c1240d26cec5af041536666cc900107e240326ccc3f707d240526cbc55b17e5364e3a385ba9b23234c97e4d8d8ed219aa6bfd65f1ee935de7268e550872393a67ec6fd0df216ea0ffc23304960dbc0ff830119f935c63b0866a9ad744dc6b3c1190aa53586119824b0cf619dc1e8958e9aab1ef4119824b0e2e0eac00c4d4f8c8619aa6a3c3f728d934fe13b912a9a7b1c5c38e866a9a673f847f683eb1fc5349e9478cc09a4340c480483eb2025347618083549a370c040c24d13a852126228ccb9f058e2f8202cc0590a31344603c80b48f2f1e5c3d486989a1f343c8c683f12309343e1f483f72325343690991a509de3d42459d57d1165283e0458089141d3426ad494a29a0f197c7584d018f7e3e543b74cff831e18da493c5f3124d33f675e818499ef1ef43b74cf58396414c079818499e700748384cef82ea33860b6814a99b7050409d818499a7031406f4ccd89d21afa664c18f2475331612e85ba961f2c3c8ce4cbd9fce1e8a65cc47d093932c6020958a995f077c9c14cab81f603e44964ca781f603e40c2429d80f20a7264fc92d01312696829818487df040c39983ee8fe31fc44d24c9d8bae13e48a44c9b9d7e1db264cc283050e3f1a2c5c58b07a1325e1418fba992724b40164c8f9d7a1fba644c05d031e321e829814a84070964101802c99070b1c5d44c799f8e48a48904c65ad2a440a625d3df138130d63c887a10d3930b607380d6984f37142dd4c23845a0c0411847f1851e1fc2608d06f21d52db6a3890b8968f088431c83d68b1b0f442c641378c7204da587c28f1e992a5614791aa94d7242c1314a07a522363c2f3862e94072e245f5935f1751271e4e38a031d82084c8454a03842a08847394a01ad760dea48fc36b123e19aa4fecfbf1e3609dc84e49f9a53e4dd4a8f49f58b1e13fa4f4c2e70f8a1c924eec28905163c8a4ebd147051e09dc8a849d593aa0a0c1358f2c93ab3cfc13b9126939309dc1419128938f397c80b821b1f4d27167d68e67043640da4e0cb6d16a126f6469802c9373045c089802c936f19c42f245198a324ff24dacec3135f483c87b842f21bd03be07780d693570db4075818485cb0b8437a87bd201e1c9430b861f0c4e00643d1867705c926a68649478934710743a2978d08f9268617d929e932f03b407e405780ae014c0c2499382ea4adc912867508f5262e06a86bd199d261e27b96a09307175cb774981816652324bec07d030925de0c8810f0686051a4bac96b168e2d4a4b5d5b51845154621484270c8615424b1c23d2cad258608b8184821304248da495f82123e424acc10920490a76084829c92ab042474b4953821230424a7c1092295253608491c89297042473448e9821223a24a4c10918c90eae08483aa85270424149494582125c924a1c1091c1125060849662926b0424ad2492d8212590a492c1092e4d2486084971a87b704241ed491d8212485a48dc10926b5245e08497369227042470c490d821254da395c1090e55242e08493ca91ff0424a2d48d382125192467c1092799229e08492ec8483042412047ad821223fa3d5c10926091e9e08492c48f470424762479582124962361c109252d19ae08487ac830b04240c246058f621b0a2edc18b065e2754501458f82125c9cac8458d9fce1c922c5c1090c823a5a2c1c03300623bba2acc5a90d6a0afcb3593828a6f3c9451144318e0a14c21bbc04f03c64df214dcc4b187509e61f887050b8214240068c34848f16a42d0862c8307178c402417f8b4218aa0a9c6a729f9)))) (q (q (ReplayFast.packedGroup 6 0x50349e74f359e6a3d9c7fd4c9999323baca2dc2851e45515613b909aa8a70a3c7db5449851a3f1a6c5c9330b8a362a64bcc971e2d511e7a58830a82350447e15443a83e3eea1d5c28f1e2d0ab61d582ad048150fe0e99050a87b013cb2d9434a8731d84b675435922e36c2a17c1f306b13bbea178eef21a950be1f9942d87ee44027f1cfe31f65508e23b847528ae05b40bd967e9cd339a42805421a6720992a0fcf17051e4412a0dc6450c8234f281fc1d31e0209dc81f54119e3e0a3c88f41958fe20652743c505185d3a167438e8528223a42742c44d08663a12743ce8721de11048815411886a43da9e5d3cb2201393601d8e4ca7e71184a7a95869b870db46e153d3a2764fca3a2c74527a63a42450c8a10cd51d1621c9410884f591421484270e8a34f298bd31728ad3b7676e81251f05506697e9312a82f591466e866aa8231104740540fa1b23a2c22991129943328473b4d69860e35a413353c783ee4f1a97ad35325ea1ddaa06c03b279950262d3859f0c59393601980371c99500652a8c29091630e29fec10f24f90fb61fc83eca11b42347e253f9a8da1e342758c78a7eb266456f840ca7e736548bf9502a7cb471c73b417f8b5205fa1f6c3ed21d14f868548f0d09ba42c249ec93d1dd52eee5dd892f09d6446a9e5d04721c6426c3b890faa097412c88b81d31f812ace9e590dc85f30be4559860314d13126624968b216e1c1485d53dd9bb211ea9eacf4b04914f3e74080311e2108767478fc3043a432a9e6c0351cad2a7e0df8f4e953b2a742ff8a9ea79741140e98fb487cf42bc8549041215641a41f390aca78f07042dd53b9880250c28c6cfbf1d160874863439f8c720e7a899c4cb23193cd6899828904e23cd2899d13304ee3d4a850cf1f1f8609dc85053b58b86556c1d2524b82d6051a48fc7c3123d080e0d0820285cb0db417251cd866647327e8c0eb2c6116d629385b48fa313743e8400d87e2003231bc9b30c6d29be1968a6e88b717c492543e787ce116a6fcc2291fa137c63378df0923b05f46fc46bd847624722acc6bd0ab11e762e5879ca2cf157c8b351e98ae647a28a2d4a522891f8601a87e0997716bc65d4ec7802e3b1a845c6bb211539563db8e54934719d44d153af807651fa99ec3fd26794d9624593648e83100cbcf41158e8204529d6c53d09ea167c21580230b42131a9d5c01700591eae0d587aa8d131ecc34440c3821e030a006c5c100194d663db935883e3086c0f843d784420f5a7bdc1a31ef54b7e7868fb1051e42ea8f8d2df15493e9e7d390c6a2eb3ed486f82211d011e367758f210442392a223c78d23aa3b7c22391f0a27b45d4222913ca2eb45c4217917484ab01d41148255062b00b4089c11306294e967db8fb91f263eec0378f9ca12f3c447da8277212d39ce00b8e72a74741140e88fb4a7433c6c7df9389851e44529bfc5010a0a15cc2645373a1c23ed41478f10a5bb444c86c907325ba3a2a998c03d012e1a0e0098682a45f1acc9175325a64a0cc49984bc1aca62f029b5c6930d2a26129b1c44f21fd397e5fd8be70aca2fb25e0cbc117c52fa672f862e960b2fa416882cf16092fa657482d317d14d7e116933904194d6e9ad8e9126c63a1a9add35b21aa114c881535b889a111c86f531da63a42ba9a5c425084e169c9a4c01b03914ce611682fb04614cc619e8a8aa64b2ac41978bfa97df2fbc19e8a86a64316042be85410a012ece6ea8bfa915322a41ac45b986924a7c2dc45198a320b0c5d9531da17211148544925924a147a98ac5d72a854c2e96f8ab10aca2a928b7c3490419331621c916e862b26cc6628314a60b03440c252fb9c3a0d620b8c17118ad4bb63e18724a5d7008c08b9570a29703b49ef87a522954b96972832f064a2f22972ca8b06362a0296fc5670ad63162964cadd162a2c4c49b8ae4a58f15ac5544e379c6e3d447fc827722614b1662c8bd106422fb295fd73513ad1ec63d886c50e1d4abe36c8ecea553188c7a24cc583f633141894f6f8f523dba94bc5af0c8a402433540f581ea147a739cecf1ce545564d98ff50e3e4c627a2c7bf22aa1a643368f44a4fb01f41064d5d8dd2357293cc5810a7e1402936d67f045949ae59a82d116a9498e819866a98e731cc33552599fea1e9a929c7c322a948f63df8772a45f1ac406b5055a0aa2cfa915c6730bdd2d0e16982cf1685422e17f8260a0df50c41754b27a11641bc87383e721b12c7e03f842682c72c9c59c8163163d48a602b81c8a4473bac0e98f00a443186c2dd521785fe250a4b9c9732165483e29f8578a4070d7c85351c9965206b459051c18c4236d4b8151b5924252f28cbcb6b16a214ac5bd50618f361dca82ad5ed16f93e5e82a8fdf1f2e07547fd5055a0aa075c0e8906086eb1ee41ba4e198f3238625b7cb6b16f6149c5b749eb93d60d7a1cfc5c9073e19621add05306b527d6b1089f4a2b306ac0e387ab833a1eaa4fad5f31d9d07b61b689f503da37ba82ad05503a645628c6c4c526250c4618a811314d60c428c2c1192ee907ae0f59066a2a71584600514b928a5ccc2dd51498df617da8a3c0f11cdd3dfe33996b29edf3dfc01688d31edd44fe7498fc7042641ea895d6891cad44a67dd8f17224f0a0c857508ba1c643541f490fca10f3eec82381d1215d41fe1b58184a0df0fcc1f690d0a0db) (q (ReplayFast.packedGroup 6 0x4d4ca00805b0b3a57127c4cc3d0ac2319a022c04504c13386a819422862b26cca8180810629264e23d899319c13d367ed95029e5b3d3414482711e5909d613a91ab1f1209cc8a842439986090a898ca5914c6156c52e427584ea0a3413d913084eb3cc413a8f50a57b4af41245581a51e0652884d3531b2a1dda575c0e12212441c26a90d88a0f141c1e34a2195a22bac58692d5144155f60489577812600b2ab9d0d910063efa5cec2a7173955c613989511f5d55be9bb926129cd2f165e28325150d33f667e8c5ea2f311dc23a80b122f150069a9805b1d8e5b6c121448389065002ab6ce5710063a02ab5c577102555a60ba816d028d55966b08244aac3330c924430b85520aac185898503093ffe1dd845e9ff73fec7fc87051ffd556e1398ef4a8a33b5c0e285ef00a611f28dcd28f09f93cde7ad88031de9120e79b8a570906297a635ca63092231aa5e1c0ad23712a165428325178517de3c985f69a1b03846864c5fa8a20baa292c52b0a4a317a8a4c3d5229145c62a29170822b045412f4321864224c2aacc6bb28b10c2e0c2830b1d312f5e00e8cf097572eac198831b17ad555eba1926105d555562ff868a9b2f365c5fd554d9562156c55551f1a3e230ba0b8c1711741491604380bc836b49140da55498a02535e9478e20a5ff2ab4509848b154531ce3cc87a10f4a31ca83fd07f04c544ce8998e208897535c2254b4396864bfaaa2d5150b0155060a0813b129d3a86750865887330e6434d4555a26e1552007c6a9001d0e661cc8498aa7f5254948553da5222b5a82ac33516bd3b2e7658b0086670ccc82a433f946a021c53a433594aa021454d433386662fec19f8a8a86670cd41998ab0a3fb47f461e4c83987614a46194bbf99060b0c1688bbeaa6f33f4948487397b22ff45248c050b6a2ffa2c9c8730b2554ce00e83e092fb01e44be4be1891e28d2595cb2b17c1368e6128d1a951f2a3c507ca0f1b4552ae8199284a7a742a47d883952b994bbe767869ca45b007405a9304a2e311940c24a65861254ca504ca0914ca021450f4e4980e2392229bc53711c5458604093d2a2bf19c4ba5513d8c764ef2864c07b08553b2e2478a229d4349cc1d14e9b998606125bfcb7f1d361144229917a9d373a942278ea0811702240458a12998b1cfc1aa4437886e3a6c2278cc4886f45a48bd843722e127de25d92ee8a6f49cc4fb42198a6e2c02108c21104323b2a7d0c6d10db216ea28ac5010a2a3e8274dd165087a457a711c92d012d2dfe8b4916508aa3a6a57ed4ab2151249671185bb2192249257bc673153d16ae2d5911295cf3adc5f34acd8ce645123e2c7c515ce0b4457e4a97a27a45a4916916094a718045bf4a1d959a2b22508ca1d011602245084a1d952e02145294049943a2b9c57b804915f543de21b90f6aa6719143a54add8f5648a228bc5171b210b1e56e82c716252b6e56d82c315d5016602c847caa5f03b4a1897330395549624e8c6492ab06844aa4fdfae3e2c025f0cacb058e2ae24afc5e912bd1f1616782d317c10a0614087c51fbe433a4aac95523b52cae16982c516555486058937caa2f24342dd4a09811602245044fa18a02141428991d6843f19ac4ac87008433086410f8fa0a04f174c3155025a3c22c5e32086450f2908461088fee8447088c58b90271fdd088e58b90250445484e06286bea3b71c6c38a87a3124247aa8e1d3770a37498456f851b0a3a17ccae0515b84de3eba7efc2851f653a6698282648f8b0a0485343858f8a0e1258bce991fbe08848ad4b07960e2c5a5f7cdd908e90c7e5528bed063e2f425f1c54909fd25fe4bf8bee95272a4c5f1833d150544b613b912c81c3484c070802189ca00828d3c71d1242545a7afcf5f1efa13547c14d0d9a1a462a549c331065e2a4a5d5cbc9064e2fea5c5cbab15e206b45c5512f8a12183a587d1a9161e469a7a6d12f04ee3d32587c6852335112e5878ff68547470c151844a9e6f1244b3c4eb79e6e2912225c44b23b6113475b46978d2e4b6cb224c4d98d6298c2458c4ca58f4b1c6304f798f965542782cf051ef2074c77a55178e9634f2710ce2112511f26ac687c8a49719f4b30417382e6492aa8ac143027a06126cccd99216d53f688083f121c5150628285410a0153ee7848eeb042a3c8240fc81f209d53d63429118a9e31a1479054ed996a361413d8d48a9d704fc09c81849bfb1e846fe53438b3a4d0aa72c2650cfe250aa6bcf17051a4412a5ac8031e215126a248eeaa957200c7d854a9a226436422290fca60b03349824d998d0a42e2690cd991a4135fea0d83d096a72afc5aa85ff16a535de6bb8d7f0882114c7ac542f845a50bc11854a59a9e1092a50c64f18b14266789826d213152769ba929ea8a73c4ca2990eca93714042828c190a7a54faa4cd65d0d6641fe06880cd20fe0982a44cc9925bd4da69b491168a8315042644e919a9e10aa4a8c28912a110b67db8fbd085a3eba0dbc5e1036d036e7488e8101b6436a748d489089e11447485489a232114c74650959cee0bec47d495184ee42523a2c74512a13e467d988032179398e27484cf1e311f2680287c91cc53bbe7778f90a90b42cc854947f89d23c32a3ecfb11e1a09dc8494f9f9f3e1412a32c67f1241353e31f8d4ea8c712fc71453e5841e4f92450d64511414f3e01f8bbc9ecf) (ReplayFast.packedGroup 6 0x7ec11540ef9f2a5b42015c02b097a587407787bf0a02005c34d869d2512184c30d866d06ee50741b78cfc897b188493440ef81de0dbc1759431005612e6201869a81df03bc015858f06de0bac07585010a0a1a6c61a96cb0c2612e425e835f06ae04f40a185732a3e042475644bd9c42547c94f941d0402546a25cc50106ee0afcb438cbb2a3e4a7c7cf84b926fe026a25cd0951d622d7a077c36f05d603ac28085050056005c34d8c352d96184c30d86e50f2612e425e806301f62a7cb4380d318be03bc0849283045912f60158c350d3603ac1b68501002e017c031837701f6156420182bf2b5a5a1c94f93392b4a253a25cc017005614041b782eb01d61b943c9869b0c3630d42828797276206fc94f8c5f046208ac9e384b9097a15f23cbc02b0d360db4280822b08061a6c30d86132d96017c03180fb137a0c549c246e58d36186c175869d25121564767458f8c3617621b7c7c70056140434d869d0c26186c336941d032900ae5308505005615dc3df8e1b0a020dbca8f93b9251d0dbe24b840b01361efc3cb9495294a1d1482a832880570dbcb21802b0b1e0194200906e8b1f1404a8f819486df1414280802b14c2125c23f8f9f0ae6163c1b78e9a8b1f590c160809b141500ae372802a8993163caf284c88dcb14046758d008057298400b8505005615f43e386e51a021402015c501097214142b98f9f2c861f1c1b49219252639a40159296a5271f1c2ec84b4a4330d749db4f85a5260aac8bf4a618a0229842d18d01a53e0652530c40b2c8634042828501092e11fc16096d10f2e3e14041929d0ae60244049813b028a050495c93210ce64cfcb4292191e9e1ebc46980a1175629845f396dd14a9298653096dd17662facb188bf294c3298c52e8a6114ae1b14b18c41123314c8628280171d7a017caa0529d9f0a3404282929d0ce65464943529da6420194a7087972c86125c17580eb01f6253a7c2d4952c8634042808497002e3e140c791c5253e019402f806305d6317c82989ab204608b27c2d6431a021404282849708fe0b047e78f8500ca0bac94e8a0b8e8a2f9c52a8c3b14161d7294ec06315ed340600b9631253a0d3c680841eac63590c3e386f706d2141400b963105b24a5ab18c0170bb258c2b21c6212c85591e61a93dea393472456344438886437a74dc0fb01f2018c9908f851d35590ea4a893aa52f1a4c30d86130a0a140471e8fcf0afa16ec73484b3252d58d607d80f9007a388a93cc063005939a6309861b1cd215f493c8e72ac631bdc20f8e691d9d3dce22784391ee5508e86a942321f94a36874928d20995846b088fc281eb008c25b80f49a4f50c4693562b8136050464f562784e23c2ab12ca7b08955646b438a6a92a33c3c4a88fb2a7e7005c01693f3012929aeac88a6aac473c7484f827b223539769aa8dbb04891a7e3df8e5d0d3d28b65b793a0815302940548a2cac372ee40d68b94ac271e84924560f82f61fbab06c71f2689582e7dd90c305123c5a77bc4cf1ded17de3c885f69b5f414c6d755fd97e6157c5f3548f951a2a6c558855f155546ae0c6948f017139a67348580a33f29642428c4281df2a7c07793c699ff005c031805f19fd12f6049809120a600b4077c4bd01dd408e11d8d1089bf46ac8cf84df1ea107560ea9022aa9b3f9c39486170b19533e03d93dca7e7414c06b4a1798e6285a6b4c07d1ad14f5620093f2a42f005c9ea4b338f1e485a19dc33b1665343e0298d0ea29319e48a449f78ae627da675c34519d5518e07894628d7b05d435e52538b5a494a71fc6412bf90bf617e8e3e84ab068412a52798e7a49e267ac19f19e937363c88dcc82130dac084538783124e1a68bc38d1a2d38663d08e18a52f190494b43ef8ac60fba8ddc0772375485e3cd9216a0db1ef48364c8780be321aa66d54d154905e60bc8a5897970f3cad24a7b96f228d42458b6486470ce4537832314f50cee196832306762f2a4b0c5012d0e533ca668bc312c200b22b0c56114e928be0438a2e84cf31fc04d93db04cd57e6a148c2508ed47eeafc8b5ea0a347ec828560984c6098406892f69fb73f6c8e355dfabbe3a62afec23f184957ee0318c9eabf328d42488b78abef3d2c92455f380c6323aaf8d4672bdb018caf3c05f005931ce3c88c72abc71274b134f8984c6044c1304bf5a60a097a54aca95128e582c77c4a8dac8e3e22544cbf515122a3283ac1810f52491a7fcc3cd0cf211d2293c52718652a567a88a951ff123f683a88fd21e52eee02796c0925f2eec497911509e2443a65cccb90941576e01180d7097610aaae8c175230a11daa28cadf0eee51428bcc4791dae45e2ae7d5ad0291571626984eb23452fd62b0856b17e948167ef90fca3f73c041478f929513157c5444f839f06481426f91fa9a1f08ec0e241bb83763d3a65cc3fb197107367a781cc99fb33f417547f99a1e1fe48c555c1999e16a467855bf8bfe14c209ac087026926f600b829d1a2226f2adac1df2d65090e00b802d053a090aad9c0471f6d56c615582ff0cd556ae24195a5978611ea7a4cf49051e463aacfd59d1e2e43ec26e90d4ab3b43544ab8fbaab230dac12f455582321552ac6c1f5048550b6028840124393bbe777942c8d6f17c435b542da1fa50b486a542389d23c5aa00cbc30e2211da6e1cdc305d53a1e2768e86a2a3))) (q (ReplayFast.packedGroup 6 0x4a4e1b283611645482e01981d31b1546ee36a857709fd46c63c882ab14d523be9f388ee950b1ee416a95ae94fb2a14197831b14f9466e97495a9286945560bd803d193d4496ac3920ca06f0a6c57382d5043140a6144919a9fc7100c99a4f3d83c63afe0278ec09b1300f493886831196246a4eecfe313ba5122685cd0b0981321e7789028914b0d4c4d988a50bae362404994d124ae063c6434dc3a8d22fc2644cf3d224a09dc7f24a479e96595a452c35304620d4cb6a945f1149264e11d822a914b0d4cb6a80cb206e477c9d392a1114a167c952865d0906112a32ec3fd08e9032e1a980cb0eea36240a08091012618ac4d98ebd0afd032e315806501950ebe75e8cda81970d4c4d980cb0e3e531c6c440cb81961974ab583ae8cbb032c32e8577075d19761a989b30c56024c644462b86a63624049865d012226cc315871f191d18ae1a980cb2966362432e96f10ba626cc3aa86312c2a18ac52385e908160d4c4c98ff90906370a4c9c993236d370e1f2874d041e2e9686a89b522063c5c87780392b0919761a980cb1b12024c3ba813b02822e9431892a10eaa4a948ef94b3041e1d34a2e840308ea120c32e411d8f2204725d2ccf7174a1e7c48d4ba59366482a56dcba515b5291e3b2875f1242545a452c0932665032e3df83531366032c7ca87730aee4c6430d86250c424fec37b87bf06a626cca73951d1b850a4e4da959e81970a4c1a98231148e15dc99586710f7e0d4c04180cb114a4a4c98c495f9fca10e47f748a5948e15dc99580830196050409d80910ce20d4c4d9873f0e763374452818508fa46c44af48a581662292523c6710f7e291c1a989b30eea1dcc40985d31d7e46ec2f48cef08f90a4e24c93e9052505de0bb80cb01064faa149c3770dee1efc1a994e722aa0794175951d06da063c075931b1ea20614149879927ae1be498c85772979556e02f8ebd129d5476a7386f706a626cc3d4867320c2477c338866d0cde006417580eb1b1202447a88cdaaa37407c13254e786a6537e4d98231298f024ca48c091191d521e36684b4a8cb005ca0ecff52da13e3600b8015003a31fc8e54f73ab9e053a64dc5a70b3e4fec64d4f619a4a50727accf8d1ee63d8421e8f589e573cac21c8f26a86f00f448d541d9d6605224aece4d074d22fe45f895ca80700cca6f9264a79b50ec71f866aa78f01ac45f815e816f057405b8132a77f1f1c99f4f879f0e5b3a02cc17b00b128be5178b5aa00f04ac53a4ecd9d9a1c2c384903a9def0194250430b861641fa5ebc5a10b3a2f5c6674e51829e394453a4ef19de213a477b4ef1a00e134c77843f58d0a0fd475053b9a51e5244a1b41538722054a9aed4292c75433e47f90cea643101ca5c50e59e261f4487252b99d325794132468d8df6330222ec68d10b21f9c440845d017d4a7658887b716254a5e1ff94c691f339dc84a88f904bd482e8158cf6a3ab00d4a0193be9c9b39349e65165a152255c7d84feb9fd6255c8b24edf9dbe482a830c79320c13b7e76f95f523a94a4e3ca91b4a51750b420f52838036004c9454edf88a2113c76f41078bd20ffc0835273a4c2147cb0994e6974319ac15589528a4b1894311817182e214945d05265806606a28d2c1df2851407e00a801d00cd3d4602580b49e9347a4abe4edd82ea12f250bc3d5142d04be0c48087025d2c1e02b8926943b2c1c50e4ea98f22407a246c48d16a139467548e511db93aa67a88ea9024e469232ed0d521de441478b9103136a18e432e4de79e923fca2f6c5ed26e912362468b5e9883379c54c866a8bdb17b4b4b448d891a2de2538c2a91b3a06123c4c7891882194461f45558aaa15e2537c6f319450c8e537832314e1433e74c82be84f3431486390cd217e432c13c90ce94cb242c532866a8b8f171c2df911ea47f144c2f886b50e0148660bf94bca3d74d148f5871b28c9477e3c9879b0edd477681592a68f031e0438750e780fa506c105509d8b964d746b9416382c62b12007d0d9209243c484e90e7220e3c6c88985c90c72031c007517b87ee425a896c95907c1406e6f7948707c50ebe1d794bc8a97406c802446388c6152a884c47d0a9701fc2a58984974b0b3c1628ba4a1331cfc67b421f8ebe1d9410f4d718ece35c2536c65114d942168428feb042a45ea6e6cdcd0cd5152e2a5842a9fa70b3c1628b22829b16740a64d9d80fa0c1c6ce8e98907b1accb044447888e0fe441e4f9fa3ee44227b2d47d13fa425c1f4909895072a0c7b24b35860e2fd2541c28d23bd19762e3865d24e64992539ca8314e60cbc59a4b53a25a3fca541c32d06722a0a57ec44f12ad27861ca8afc8be717cc9c149d593aa278255fc9c71cca0fa425844a5a43e12941428e6094a72afc5a9960714a52cb6a3d90b894e32cb41928a709dcb16bc7e84ee19f3e3ae4772844f1dc13e7e7cf91dd08a2481a7cfc45508a64762756c17702ea4c14b2e46fbaa3a561c37d92e29d37252c74d814b02ee3a6274dc13913560982365c5c10d9539a62e78fc50b7e3f0a2b0cb770ac22d7a680c5a107692b2e99c923f26bd2afe5659607157d1b2e38286ca98d310cc8e84a9f830a4c146b44a6199f2352413b8cb494173cb47e9955b1fed26f647d89c08f2f306c62e852918d11b961a293b28b1f175ca64455996222c043278b14897b05ec06b8bc286df) (q (ReplayFast.packedGroup 6 0x3c0c7932d03fa531438b82e702fa07acb7e8357067625420f5c1fd05ce003c0c7932d298a07fc913895103fa0194173817d001e063c99694c503fe29841ab94391a7a385c00b86d31e9658a438e91591f3642841388317207e09dc5688ae303d62b12138c179093a3eea0ffc1fd00ca0b9c007818f265a53140be8017214227f4138835728721dac70b86d30c2e07fc7754617862e09dc272909e862f1c7465a8f0b1e4234f47a591592c5240fc78482151572093c55d4271a98a0c5c4a88289067609c470b82611e15162e0c780170296053c039810b007a579a18bceeb1f7e24f427484e50d623ed47e08c7d193a15d408584c683ff13947e041fd83fe1004032818f01fa03a46ee801700c63af407380ed02f605f439395a9265a0f946158317041e02447a79499295a08b4487969b010207f4b47874507a226c468f890115b50c5e0ff840100ca063c996800f062e52b497a849c862f05f403281ff0802005c0c780fd00c6039c074817b2b525a6c8a2831708fa1c449f28ac6862f12740ffd12900ca05f400b818f01fa018c07395a9265a3f7c0ff933d2b5507fe9fa969a82fb063c032800f002e07fc18b871f01fa05f4205840300c63af4615858b2252185c4ed92410ed60d5a30bc0e701d2005ca0084828b17100c205871b0e3e187c00b862b012208b458b81f50102553423b91ea862f07fc20584090806522400b806300be414c0c7932d001e03e40c287a908f653b47d28d6304c232ec0bc41ff831e4cb4007817503022644453974708161c7c39081ff1f4a06040ca895304c232ec238831683ff2644205871f0093120ca21400f831e005c1b5810f265a012400781ff129603f42bf88a72e8e1c642c5891907ca187c20587430c2e018c3d387ed198600b45e1829d0cfe4baa3f6c11f02263e943f64113868e044a3f6c0c50b9a005c71f938f0fda376453d94429233407c12382630329162e00b8621123e19c4339868301690c5e4da8c2e83ff003c07c948881870bec0ca400f8092063c38f80fd062e03b43a0932d1332039c0bd871b1232174c087836b002e52645db858b0db625940618d1f0dc6534c6c991db27de07fc4b880611ece3af40348081001e25d448093e092eb3d945a58bdd175e0b0c5b641ff81da1d040bd80170c42102c0318ebd03fe0204afc867e92e3091c34186730411162e024871f021e005c2c586110c2e11b425089d48b17174c1b5858b1b2501260c7825d01fa0c5cad4891500912406778828304d63c9c2678f2e862f063c00b8347238a4c6c0498ebc8093063c996825d0e4e4ba407e817b062e4fbc4ed82fb06960c64920897701da56a4087836b12e2018c01f8061120209248fb930920f225944ba8573217251ec7cf804892e3063c12e80fd265a1c9c974817b062e4fbc92089db05f60d2c087836b002e3af40ff8bbd01021d1448080652cea5bfc2fa8913a0f23002480cdc92d36287485c90a304d63f1218bc10f2541097612e831703291f863e19014862f1f8412e818f265a03e44a58901021e0dac38b871d12264fac0a487491c1e0c5c498c4fb1be51d2603c93cc862f063c99680f9129624043f082e705d2043c48993eb06320524360825d05820c5c73b87490d061cb42ab8cdd12611d26087825d062e1e6c39682e70fc20ba41b5818f265a03e44a58901122639dc3a481490aae4fac18c87170d82229c160897100f624c63a28b6312622cda4b8c063002e00b4ab18987246a505412280b492271f840c780f912960dac8aa490588de10323f6d0130d7e53ea3f0c25d031e4cb407c894b1202043c00b8347238a4c6c482809302960c4c8bf8f512d9e15e427b84bc84bb063c99680f91296043c1b588a705ce0ba400b87e10b5e168412e86b31c121f0c3f68347238a4c6cabb47ed831e229c35985af002e1fb401f96c1005a2f0c2038cab288623e453d47ed8d6616bc2d4928f2aae063c4538cbb26261fb4031803d07c223e483c8b4a8fdb229c00b802d195623e45b547e185d2063c9968263203e0b9c947955728920d1c17d82ff12261fb4203907d08020f9401180c501f2252c48080a1021e0dac45382c1023e1c0c3f086810f8615a49f680b50ce634f4ac8931316d6271c25896111c9a177c9da47e1a1ca25c43f08eeb127a1afc7da4971a20e3c6466690d68fc31f8486c90130a122dd4518897116751f863e88f1b1e123c8428484cf0fc208545b88a311a162cea872d0e521a11fb6174901f07ca031408f870321fa440478b90fb1f7600dc26985c501be1afc3f690d511220ff429790e29227512417f82fb05d2063c9968263203e008c947891296cb2d7c51a848516c9244e23f82e705d2555c07c894b031e043c1b588a7265a005ca34871d1a7a244c9258f5108e711cca618dd8a497492c76394c38bae1032a34c47f068e063c99680f912960ba4ac796c328d252b40598482a8d30914a3481451cee47eaa34c4ff125e2c2cb0d9050a89327740c7810f028e4cb41318c7f031e043c63e82e9265a098c80f802301f2252c115836b061207cc69e8f5108e611ac2064901821e0dac00b87bd06962edc39f93db1c2e051c03c826318fe1dbc4808d3d1f363d429f4c06d29854f9e23a8e3f08ed4a86a4c8316963b58444e383eb09612466173891895833ac45928b1d035a2b02185c90b0615) (ReplayFast.packedGroup 6 0x309604b8ebb01352f2e1fd92570b3a4e9c34694d896eb3f0c5718b7505163d4a5bacce72e3a01cc0388ca7050a3d0a583c4f528bd2b8e87a843d0872476421991f315c64c549044ae3a1ea10f47c5828f1f85243e2bb857517c91a3620384f519821a34a168469121e32e2523d1391a691ea627d93208e931d942c0463d8e92113431e47498f523b52036c5cb00d906060c087488f4b068452346ab8b921aaa28bc7a5160d03d600a80f4803f007c571416b82d6145a5b8c7a12361274624b89d096df039cab140598f4201625b1c0ad2df52cce0b48eac8f3f014c81140d181a235a23a3c79f1665067e0e585a9033e1674afb81c485fb1d1c17e425584aa55e258bc03d28010dae2e48ea086230dac1884ae380222f2a568c3192ae1145e0bd8516958303847af49558ba62552530d4af287906d60da9550947b1b549534a31819628263df839893ab19c424c49c792fa08224d8c23106650da6b68801706d125d601f84071a0241fa1b4c7bf0eda1b4425a40b5816a1a6c1b48407083e19c4af44369816a107c76280f912ea49ec9ce922b0ce252543e3933f18564edc0c98369138e27544d88c411cee2dbcb5b8ac69363064c9db80b50f8e4cfc20f86711d8a03e44d889d586d227524e3c41f0ce21f1c99f8369138e2756496803d1ea253ac04b49c789961a6c20f942d245652543e3933f06d21a044d88c4120f23d9c73b8ac720fa39dc559912b074a218c45d91c9207a413c229950093630d049364975816a52549ef80b525161a6a456c8ad0e1d242e13d828f1f5d0c2e103820b0cb625f205acec5276e02d4b69834525a64e7461587c724f60da400b830b0ec2174ca62890d0c5e102c34e9289186a19b4b148ecf1f421ac4971806313fa2dbc73b8cab01290c2e05a93b70f8e0d1493d836903260c2c349895303290c2e34e928924aa28f40ca40b586d21f1c4ba8693273a4edc93d8ec5032626c44a9908b14d60c2c48582fb25d600746de80b5092e407a4d8cc2b06d21f1c4ba86931c9e06524bad39d18561f1c93d925512ea31dc80f934d04c62a9c7164975986a1f1c92a8b4527be52cc76280f90d3a4a24615819306d2005c30d806300be3b3c4ba86b10d6632144d88cab2a824a1a4d8c7c72d96495461a939d276e49ec0c98369002e26c401694172ac63e024d8c69d24564954944897d045a39dcadc818500f62b045b2904692eb4954944869d005625d4655897d045a39dc5164975802e3d447b74961a03e29aa2f8ca0914ea571c50c44258856533c2124235a56a08d21efc51f0a3a17c41ef4797831e472a34fcf77205240821eccc1d0f722f7a10fc679248e05ec7f8821f0cf211d41ec85e90bea3fe421a924708ea0ba499e85691d6211b4632942329f2567221ac03d05d2019a10fc679248e05b423a83d50bd217d47fc907508f2116410f897522aa39dc4e096b71cca3a2c88890f11f7e43f48398033086a4744933955e8c2f132ca0c421f8cf2491c05684790b52169c2ce821f0c2e4d7c36e81948c2f169c2d6c23122de08b210fcff90cf211d41ea9247015a05d42f883d90bd217d483a85ad0b52167401e802d00ce543c4b086dd029a1a7c10f861726c213e44528c2d298a0d24b0589b124361e5c86349b193623c841448fc4936326c478a8f1d1e3e3c6429a8cac93630a247e08fc3130f04a43428aac92c33fe433c847507b200f403385f50be2543c2d6924707aa05ec0b6859d130e495c4b08194930f05c49d046178cf211d401e9247015a4a1c2f48eef0c2d25d633c85a7238e30949234971ae964fb230bc3d90b5a00b4062859d079a495c08f85e920fa11b430b455b82f231342ad9131188e122c631493d940a3e0a48cd2e92b5219221d1c031074621a43f9891923a9023e018808f024a246600580de8ac7536c29e85af0c96131c9a388d2826f4a8c63a406d888201b46b981370c72110411094030ac64272487c4f5292d0ebe03b8017007a0ebcbaa47ed8b8a1a14226924d07ad045613590a4808b4a3c022939b02291ea622091e48f1f307c2b58a908e87079c3d596748e4305d40b6814889c3053c53a42bb82f60aec6dd44d5889e43da010c4d50042436226ac4d509c2441a25ec51f2aae1e4499b41eb80ee4f520cecfc11d1a088488c417d8f361e3c309869882ef349c262416f82de07ac107817d07ca1c0c0bb819d19f2322c9058d7a82ef005c031805f20a605bc0c791cb00ca07f407c81eb02ee0d4c007932d298a0b9c0be867f097a34f493686b9847e08b225ec0170d5e24c435c89650db61d2c29f9557097a578a35cc6af1262005c27b85732aae12f496c95e28cff063c00b806300be03e4a8a91ca8c3f005c0bd80af0156558c93c431784ee39ea0b7c1eb02ee0d4c107800f031e4cb4a62817d00ca0f9400b808302720244049814504523af402f802d018a558c64e816f1c620c5c05994ad212e187c315c62b09de13a4887462b9e36138478e461f823e425c83e86bf1e3e3bac78e8f21207e2bf230bd42321aa1afc78b4317802e556c241849d27ea5594a7c9423161505de0f5800f031e4cb40fe94c502fa0f9408f80172636162c13894d101263af402f817720fa38dc0168cdb018a558c18b8483093a3cb48028ccd1de90c5e27b8717282a02cc35c96771a7909c60c780172be107fe0078baa83d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2acc27e855306be511416c8121247e41e22a9c82302ea047c0a4803d1b12330c1f292128a3f208c54c82491a35051e411969b053a03e407d871d0e2e506c0a3827f15324f34124414790465a6ca0d82e71b1e03ec0a38ca7166a0c0493e9429127e09243cd8d611aaa0d6409e811102de412c2ad849f120d051e411969b053a1c7438b851f2836005c0ba81470b5a3d448a696511a7a19e423886a92096154ca4746a987a216020a3c82302ea0a7438e87170a3e506c1738d8f01f203eca1481f3047e248469e87610e960d640a489310ae6051c371451f904600f41149271279a329a1e3c03f071a4c8427c842c8243030c090912b024600c4a1481cf2d6e06c4850903f211a3ebc2df80c7078e412c09386bf01be3ed43f5803f071a175c443863908590f1e09180c71f2606c4b5b8c810ed657fc27b8ab326863ef41c587710d52217c7db888700a23b641f141b182465adc26584e52bfe412a090c8232d3603ec35982fb04c23a6413282e105b20aac11f80c51ae2048c36e83590dbe16f42eb811f09961afc55940c3839e5a6cb5b80f90186407c0ca8b7113420bec12f851f05c247dca08905103a63f1c7db8fbd0e0a3052061c0c310465a6c14e80f901f6048454c820b287616bc0ca882317421e441bf953106ae340c7b9412190465a6c031805f0486048c07d81210d724c140ca4123a4463c7a090c1cf2d36017c121942902420ff4b7c8c211f4a510c68381952d0e50448de908c824344ac0188e6904920284b4d805f048650a4119812102462acc7d283a510be50448288811036e074cad941219cd203140908123880e1a6c0244121806259545598fa5074a1afc42f941120a2065409081230f96074c2f081b1049a3edc55083c680b7016c78f4c3f9d02049485e4c318d36120a616c4a127b93086b7c869a980f300c06d4c05985e300e411874522e24d6a5ffc0db185d2f2e12c825d05d5016e02d8f228487208c1214b759046327a581c0c515f72a147114af5904657ea571d05318f92a1608f86be8c6f063c31b4a71816a0baa1d1c451024e0e8a523c823234e1b7a517d457238e4f9a40ec22b20d657ba0f7c5c9087220740f749c7842a540213fc823138d09a613e826904fe3bb2508c6031509281601985cb278d23be5088a2f14e90c3e0f9830f02ea23ba383cecd0e0e3fa24eac8230082388a49ecebb250e08c2460c5cb0b8a447230fcfc51f7210cc9d245a5a08a086c81e45438ce656520a3c8230bb21b5c3698d51114e16842c0800f04c215e42d2920f0a862dbc0a3803d1925051e41188a70b42003c13085d90da616740a38357118224fc30f849d224a3ac460048c19a2208b245fc16f094122f64ea84a082a717840a948b98c4a4caa414c05d00c200b2411ccb51052208c6a44829a9e636141478cf8904709dc67c421b8b92086c45f950086d718ec1b547818dbe32946c7897f001e5312365cc3314b6121462246578ebe1d943d5463989f2580a278c6950d26393a26cc93d140a13c426c91fe8c0f062ca8445dfa3261c148ca45078216152463d922489eb031401644d187ca4cd43fc44299f5a13b21c6c05107fa019a0c1c38d0305089e4118226879f29c483f42a5854a20a21d6d2b5106e4a6a02cd1c711d240c4b1480590cd50afe8b182be86db429c7d982df85063c3a16bc7b705ad0a5614b82950582504a0cbc36d0dfe1eb2082c7790f0103c6679806680b73c6c382805b1e22139c1fb8eeb275e21843e689331e022b8c360819480b7175c775805b039e075c0e98f0d1e0201b65eb819480b73c842eb8f1b1e461c1402d84071e2e1a142fc869b075201b461f8b0318621c9c16f84d12b023c62036c3ad07ca175c7918f2100da03c42038f1681e31c142d2859f08921a1422684331e3a18347258f15115e536c03b92a5110e3c64016853309a20314082406d87520f942eb8f231e42167c00d806d1e260fec1e78f17085210cc78a406d803a010c38285a10b7a177c006860b1e3222bc97e87cb0a0d016e79085d71e463bac078805b1e3a1d3c4978f1b0e0a16942cf806d08aa112421e8e4b1e2e3c5402093a700ee4a948db8cb309fe12ec22c8f13005a0fc402194ef247103c60e781d317763c02036c0f100da1a04250406d81e23c842eb8f2300b63c743a785a500da32cc7898f1b0e0a0fc46038af5180a4aa4601406d9e42175c791805b1e3a1d3c77585bd1e2a18e403686571c9622f445c93a711821f342658f1b0e0a1b2c2cc860681e33c842fc8f170d361a1460183f91e35016e9ff85d71e463c842d0859d0bf213d478d8f190e0a016c78b869b0d0a0fe457d8c2118061c9c16f800d1e260654523953304c5016e2eb8f2309ea3c6478d8f21032a016c7898d2707e200342848bfe80b7175c2de8f2309ea3c64353948913ba06541c88eeb032e3c842d085f903363c5431c805b1e02178440288071ae62f2c725405b80b64ddc667957508d203c417d92728c17177c1f8860a95c73bac1cd86c11f4a3c6c1fb82851e1a077c95d8f1315c61b0477593af10ca224c1428f0d1e3614bc78c898b03292b8e3828f1a89531acc25447a9a75a5daa31ed0f5087211045ba8eb90c7a2b8c7e18e53051e1ea47734b75a1ea10e486e8ae31f862dd4a688e471e460a0c8c080fb01f224b4b8e828923592dd67e1828f16e9) (ReplayFast.packedGroup 6 0x43a4284850b03065544397866710b504a6411812300d63f0c047806f1566073cb5b84e90512423c850828f223e447483b901f1b1254ecab3912a80df01bc0358121a992175ca08406f80d600fc0e7838d21d2023cb468fc320ee4134091969b01f2005c1f2805f080e53e434d806f21ea048411687112982042c452828f223e175c917816f0db904861f2869b1182447409081291456122c5b041298d360f942f18047223a18ec46081992aa2345c43786a311760a3ca80911f0512486c2eb86dd0dc60b9c0b7957e82431d340af8a7b116e11647bc40c3824601ac7e18289211d01ae04781232d6e04a4895817d00d62acc83e83f700620e9443188bb10ca224c0908e77211a114cadf950080d705f40918129225600c40478121039e5adc101904b024e39dc84681b10b7e11540f88407278e01ac176901f0e9e1f6406188872a7640fc1e342039046073cb4d803f071a03ec0d884071bba246ca64804b0b3e151424c88bd08f906c6094808f045a423473b912b29f21a6c342844d16c105f6091808f039e5adc26584eb09d213940618ab32096175ca5c9321007e0e341dc83e529f2187c81f81d3051212a4821412982465adc09484eb09d213940618ab329a2412a094c129028f208c01e969b1956023ca82412990465a6c01e80f901f6388c41181cf2d3604a484680f929d60514025904b1bba53e422486850d3630e2094c8232d3632ac01e81232d6e03e400b8ab320fa0fdc094811f29d61afc02584f48253208cb1a969a824340f40e98f9c81873f1ca1f911e811f208c04781cf2d360a74b5b80fb28222774828819503a617849a0819913420bec7e38fbd0b820e4435381212256030ca81820d211a3ee431a85af0ffe4ae43ea8d6c824300f41148098811f208c0e7969b053a048cb5b80fb002e0484847808f02520a245688fc30d664d040be8231007a06c402f8147005a2acc06290391046073cb4d96b7024613a401e82891f864d0407c80fb15f506c6411901f12360c1c132417d90461acc14e80f901f6082447483cf1aae0c1c02593b305d6080c031803d27d629ca0a3c05f007a423484781232d3603ec00b94d1080e2b8c82594f90d36261a094c823011e048484781cf2d360a740918d8f283608340948f5115a2208c00b86b304c60c2480f8d3d08d611ca094c8232d36023c6c78121211e048c07c80fb153e2b42047c8230242423cb4d80fb011e363c173941b02521e6c11f8d55194e2cd40be825d175504a641181cf2d36023c1738d8f0e3a048484780171a7a0924679892102ea04a436a8d7f028e407c21a93eb04c605f6636830f0665051eb4d82e702fa05bc9924129a11e048cb5b81292d9a24c455984e90f022b42094d08f02465adc8258cef02521394552408f8242423c0918ad1036216842ce81cf2d365adc0918121011e051c55984e920fa423c07c80fb043a0b641318261018a407c0f983e515ea1afc092912a843b051c07c80fb05d60aac0db8249043a1d9436f84f7097a4af483c824303e60964b7080631985090ea9d8c6d018a2a1210ec8230cd60c243af953b18da1b7c8f48a64836f208c11f95de8363208c04781212d36073c00b81b10d66390c7a593b30eca1d7c6e282ea836304848478ad10245051e00b85d709f64fec36f944b276633f2047d4290242423c09181cf2d3603ec00b904b0252023c01e81b10bae051c00e8ddd15c653e434d92fe8363048404781cf2d365adc091904b09ca423c0948ab320fa06c4062901f07ca1afa0d8c03d01f203ec00b8fd51986090c8a2814720f2017c3c9879b0b420e1c3b98ad11d362a4a047d6b70246412c272908f025208cc895803103622acc83e84512a5a217c43488110fe61f7406f808f05122b4400480c5043a3e4c3598263053206da0d8c1cf2d36053c89581232096423c09480fb002e00fc2eb8147003a37746a194f8828f451416d87a10f261acc1c38c5e8243073cb5b814705f208a40d8942903e604841f2901f2a7610b401f838d159a0fb424f94f8885b5adc55983f7214106c641182f904525a6c0a381b1039e0a74b5b80f901f6005c28f8c810ed657fc27b8ab320fa355c4ec820d26be0bac6118ca701ae3d445e18c0300c6257415f885f110e10b481f90a08a3f208c17c82292256083cb4d81470362073c14e812301f2005c825851f1aae27649af82eb19fa16f42eb8ab307460f9415f90788a3f208c17c82292256048c82581272d360a748a6814701f203ec3b38349102659fc34c8ba10a3e428217cc823028e5a6c14e812301f203ec17c820911d2167c9fd8d570ed60d2c1b4904b288a44ac0938a751186147e846845515390be641181cf2d3603ec07c851f053a50ec54c81470362048c2a9859f04024fec6ab876b0ece0da48258ba10ab651148958121024e0be4850455b904605d409181cf2d3603ec08f8149007a362466183e523120314559907d0d7d154e41181472d36073c14e820b05f619e42ad85530f220dfc62f455b9046051cb4d86790dbe0a7410582fb285203ec07c851f02ea2a6427d84f701ae4514031803d0df6156a33cc823039e5a6c14e820b05f650a407d80f90a3e012c0a38017068a0d2c1758cfd288a406c2eb855ba0f204822a9c823039e5a6c07c80fb15320a74a1d866b1242147c0a381b102461b7c36e85bd0bae)) (q (ReplayFast.packedGroup 6 0x51645a1842d19ee0cea56ed4df15724d6c566c40b09412ae63e79441081626d21c2c1cf05820e14a498b04870b0b046c7838515723eac564c8fb27de41aa55cc2c129bd292ea59806e921b23fc3ff47fd9fc2114c7f744df885a292c36f44c39e1e571426f42ad89960ab49ff42f984be53dc13042ad89962ae455d94d3031e00fc1fe840700be019499981570c6e16742d08351055a130c076829f28621ff2156c05f0c6e1da43b1834b002e414c032818f19822b240bd80fd159a0be434d8add00de243449382ac95bb21149024acd84c20652564c67f29112aee265818f002e4ffc01f805f23952ae6265818f002e15e4ba4805f00c6472a510c50b27d927b64f68a211815152e801854a95670634b514a478db6291a550c03d0276138254fc251045927267ab83f11ec524069f08c87120209ac4e48f30953b005c030805d03612a4e00b846900a206c2542d3d111ed29ee07687ee94230634508406b8bf201aa532c0570d71292e90c8a418f7e229a3b8d093216642c485b90ab0ee24102510cbdd1496542c60744d98eea33143b644d789ae13647a38f22940b040417b49e994ea062c0c48a2689af13647c18f2309ae3df24ecc95d2875208e06d8de90e89075682c81d503a2075c83241d583aa3e622b1c8230ac50c2e411830a80b3208c02c44f1904613c24d2c823194d19fe411867e875f208c1d74987904632aa4bec8232a812576411897c92b3208c8aa4955904650da4a9c823219d253e411919a929b208c6c4494990462e824a2c8232259250e4118dcc9283208c59a493190463672496c82314c924964118bf49243208cad8491b904658aa486c8232451132641184c891d3208c71148db90465512469c82322e123064118924914f208c8da48a19046336a443c8231b4505ae411816a90b7208c56e48139046469a3ffc8231d311f6641189548fab208c74847ad90464c123d3c8232a291e8e4118d908f3b208ca754795904622823c0c8231a9d1d3e41194a4884f208c2134725904650d237dc82324b11b0e4118d028d7b208c71e46b9904636c2354c8231a791a9e4118cc88d47208c65e40579046015a33cc82319e919ae4118958853b208c14e46619046254a2f2c823129d1786411894c8b83208c474455d904625222adc8231289154e41189428a3f208c4a0450b904624b227ac82312410f6e41183da89c3208c48d44bd904648ea254c8231219122641188d28903208c453447390461eb2235c8230f4d117641187a2885b208c3ca43ed904619aa0c2c82303090f3e4118017250a1eb47d043bd8d361f0c3109255077a12042448bdb090a2f621dec7c324aa1a6c31097110c462d141bb829f1b1e0f3c5d38b9f17460ef487143cf97122bbc0d690468343208c0d0902486275334a3b855d18a5097641194e5004648b2103c82312fa083208bcb4b169a38045a740ab9946208c3de838d002e1b5436986cd201e0b0417482e701561e6c7a5915900de09740f4941b040e58e4b0b8023022e5974189876b158e51b40ce878d09ca288212ed00f05d20e343de80ab0f361b4c36680171e964564037825d001e4bac56394451ced0e46b04932884bb403c174838d0f7a02ac3cd86d30d9a005c7a5915900de3e6c330838d298a0b9c17482c10e9a0e4418c8355023e34ac12e89fb02de127a12ecabd14322b2455b8abb15722b0c9c587bb04ba4b549ca824f140a3eba1c8d06b157a2aec55c831b285502ae411900f05d234f439f9439015640c48358391078f01bc5634391871a52b2055c823201e34f4b6694390e761cfc36686d307220f1c92480ab018633bca2243c790460e3435e90e7194d0e46b909216871b0e3417086f5201e208c00b838d05f2363c37a85eb07223fd43d6906c8723363c00b838d05ca1ef417c930f0772363c2f5873f20da078ca04438d87220be4652833b07190ee641181e3203e09944a18f7f048d0e4617c8ca5001e0ccc1c6c2e106d90be617086f505f2403c46d830e85f330ac987838d0d660e441ab835504ca1dac17c43918dea0e3438d8d8f0bd64c3c35980170ba616ec07582e1001e36fc361835f122e0b940f185e4871b0b8437a89e90e4a1ef4187c35f001e0d5a17cc18f1f1909760c68667014e11742604243a19a39fc22990bc843b1e646d54203904658d20f8c2e306fe07c405a88231cce1d84b0641f1985602d4a2e91fb288504ae00b8673025506660098198837706240c58a408363208c0c789a48333008cac64183837645120bec0eb0fdd057e7cf8498828f1b04675412ba92a04a641187bf24c61a62061c8fb02561382047c06f039e2eea037c823039e5a6c07d806b223a01bc31e808f29f2048c5598453089e44ac8258cab2e3a030a091c823007e101caa1945f0d06246c2cf85d7085615145f1408f80d64474037863d088a113422490dd2256412ca608145028d01be411808f00d63f0c4608123039e5a6cb5b80f901f6005c0378ab309d20a3c88f90a105121acc84795ad114e04a4116803d1956246c01683e5160504a641181cf2d3601ac047968d00de2acc7e196b7024613a4850828f223e1acc144908f2b5a329c83b911d118200dc1d3886311761e7442f886b04ee44f431d812907ca018c0af96f929f205f463490f508de2d620bec48b1455057e3d987cb209a06646bc8d7d251a) (q (ReplayFast.packedGroup 6 0x1d5c47688430a57093c502443b99f6359400380350b0e0bbc61981590b1230a423383bf074230042288c8d185e16043a4854f0e7a1dac4c286f3187614ac66f81251b810efe27b853f0a261d241f6415987420bbc01a80071aca33ec1df84f70a7e30bc3a488bd180216242c38c33000e35940ac8c8d07da128419a86f30d02360c61d86ab0a56380a1dfc2ef15550e861778589185200d46b2853d08c22aaa177c451000e35940ac8c8d0876114c04383bf0742125c1778a4c877f3234228808702b2114c01a80071aca0e6c67d8587002e0e8452d84a107ca0f2c5568ced1bea14f420e9791077e296472285d315b911466468159000e2a6c22985891546161c55480351aca0e6c22884a1155a0f941e5853d19da37d4bc883bf15f51146646815908a610ec00385891546359424b82ef15210e862c48aa31852021c52b40358742001c52e803515350e860038c8d02b2114c54d8cb7024e35d219fc33f16bd00d66468ced024e3902003c585000e297424a8c36800f11446b28159000e0e84088857314be00d46018d58806b114400383a10ae6056401a850798020fa46b740359aca05641cd8c8d0876114c7068ced08c214f46fa9791006a30321d0cd6502b232342c28c37182e10ec22982ef9c1a11846fa803587d238ea003c1590736323467d8585000e30dc2298aad19da36546a280350aee4f6c3b58c5317aa371cbc884e905de366a01ad75f0b0a161c62d8cfb0af213dc660400788a2359424b83e50aae047c0ac8c8d19f61b043c587850b0e15d40038aad186630e461e83cb006a383434485c31c3d00d66468159006a16242c385c90b4a194470f885f23aa141c6f540078aea15cc2288d65092e0f942ab811f191a056401a85890b0e118429e86870b92114c2d2946f10be083c3e591d5000e0f0c66583a11bd91a1e0ac839b19f61b04098878b0f0a1dfc6768df52f220efc62a8c590d0e23143a9445182b20e6c64685890b0a311c2288c2908a62ac429e857318865e446764ab18b12297461444518b0a16246238159191a30a421d845119a215cc62184e91c0511460ac8c8d087611447034aad82b2323421d84531c192aae6608b4e94bf161c609858718660e746274a5d82b2323422984511c81141e003974e8967161461b8aab010e29720accd5319f6175cbb481588323174c34a842d095218ba0b2c461093105665ec8de5191a2f646638bf51aca06440ac8165092e12cc6ed8a5f0b0a141c2b9857718ce193c6314507991a2f646638bf51aca06440ac8165092e12cc52f8b350b0a141c6298c550aea5282283cc8d17b2331c5fa8d65032205640b284970966297c67d8c0b09a615e46eb876b0a0e4faa52fc11f0062161461b8c390aea15cc61e8c2f1bca134c3288dd717c614f46e744b397b206445fa8165079635946468159198e377c9208ddb0a3a13945d08de482cb32346b28bd917ea06440ac8cc70b1230a42c48585188e379422a8b351bbe14f42b98dd71886134c6ed4159998e33ec2c4858502b2311c5518127024a377c6db876b0b02376c259974d1bad056667d86c102621e140ac81650efe297c52a8a9b024e04946ef8db70ed6497c61e4a5f892e33ec52f8aad1bca11543278ddf15621dac5d1cdb70512341252fc49719f6049c09280871bbe36dc52f876b2ee2298a0c8cc8d0b0e2e8c5fa8bd91aca06442c2858718b65d9c2ba849718663184bb88c5c83232fd45ec8d650322377a5facbf5191a2a44600808714992fd65ec8cc7191a16145fa8c17180215cc6068ddb1817134c6eb853d166a3792601c4690d4d2fd62c28495182d06462ab814f06323234098878b0b0a161c62d8c332ece044422a84970292317452d81912dca2fc25eccbd91ac92f8e6c3925b29a9223eba68dec882b164420a888e97b70fdc2e183a497b34c5467d4bc78b860fdca9583a495730fac1dfcab9077d0e3e03b8075071d2bd62c4858707d214b444788930f96219457a487590ea360a5d3c3af08ca126243ac41310ea575a5d0c45517412e8e6198aa9010e296a5d0cc2f173f1614bb24b4f8b0e30ca5a6c5890b0e576259ac44108a6373a581c5870a592bee2058e44871f34ec1c78dce95eb38441e14ae3802e3f9a56ecc7328c12ae694094dc936f0faca6e46ab99ae48cc355497d806a16962e48cbe882710e42094141828204ec240897c854b0a9447843858e6a2f1a102c1cf031e01bc00b82c1070a081401e81391fc61384240840b2be6421c0118b17090602d43109036840b01bc5258017023e0b0455c85a5040a07449d18fc51cae1724566908708da120c7b684032be602b4034847727ca4752102ca4b03a23ed4a068e5715723f141c281cf00de047c340821b1f3a2b744db840b25060814104800f2e5926de0e782c1136e421a56ec11f04363e7410783472a063ee49f486aa8b4b3e4c55c838500de292c0e7904f1cd608842d29047136e47ec2368483068e08b42018ce0936f0b0405a8c3525222b64b8186190f862a9c4db869c8b4b073c08f82c108164a0c45e849909421a0434a80b50b4a45341f68add1f56081417d82b695bb0b041a38b052a06453cb07847c9573292c55c93a3209e114c7354ab983a23f1472b84531f690e160378a4b039e0e1416094df05822b749788ab911f6036c9ad82430e8a4a0c3498fdb19ba) (ReplayFast.packedGroup 6 0x5240ba8a9c80b31efc177834b06a6090408e80cf0f321e8498f9495186a25242bb814303c2189420284992852016473b8b6b16be2d441ce87da819f1efc177834b06a6090408e8017063a345433886730aea15dc3a796291cee2dac5af8195019e517c742431d8d8652ac6fb42ef848255a40b98a9d0239033e06784ec848327741a5819506a6047463f82dd04bd06065a1838d030106d6120885a83033f4c563411da91204740da83a113ba0d2c18e82ef0f7a1c641c68999129a1a0c73b81812a8d0bbe96989dd069606d418e818f023a0e84175972d01d60bbc4a68e7687831754a64431d836a0c74a598fec863b0f940da83a113ba0d2c08f831d29a639dc63c878d0b9a45d441187d109e62bfc0d28195253e3ef218ec18f036a277400b92d3028a04e418e89ab23ba0baa18ec11d031e25620dac1b503290aa61ee8394836b522496989dd07420c743c987bf0f7a04741a583c107be0fac09f82eb05522e7414c879d0a1601bc40f8f51129a11641f281b5182211a47ef944287d709146ad948887bf27741e0813f023a0d2c18e8769297634942d78195253e1ffc26b823b00de13fc58543dda72e2b5a1e4c23b0cf10f064ee831d074204743b48e77031e05240ba893103290c761ef83dd063a0f041d089dd069604740c780eb13b2170454c83c928521a64695952487bf0c7473b83a087bb0f041e1806e879308ec3d3876c863b0e844ee814507824b4c1a5831d078706541539488863b0c640378d150eda1a64396873d127209140ca8c99049a0c7450d8ae115e22bb44f98ace863b2c44a93885110862b9418e929915a50f061e083a113ba047468a8145032a39dc32088f8878327741a586610329015e02b81ca877f507448b43a1832a27741a5811d253e2eb41df89dd06964a7c1e0811d25a60e848dd8b38874304744ee831906964a7c51a83c1031a0f0c428884323760e821e1c373059e2b1a1e0c9dd06960c6408e92d316860f0451b8a27144a0dd40ca8851049a4a7c4218bad253228ca1e0c9dd06960c6408e92d3167e2cc45bd818d0f720de40ca8851049a4a7c4218bad25322dda1dfd31309ae051415643a186962cbc18c824d253e4a645d68b68871f03ac01e891a85df257410541598b6e005c677930d007a06c208ed4e701960d4c08e96d50eea063c98d801725a6328c175823101262a8402f802d02b20bac153819482b301bc8a188451529041e07581b0819f243c9894035966e0b0c592400987be0f72002c7c30da6005ca4340038ba613d42dd40019ade000c0008d19196e001427480390b0e2f1a003c017080200f40044003800232dc00284e900060fdc6be40018002014465b800509d200e46b2810710ea357a000c0011ab1001665b8001000e33ec0028dcb0bae010492b815707ca13e44474005800a354a004cebd250e2a4c24c4005996e001c67d85d70082001401a83e52e9a5bbc6d0400587f6495a001c5872a564eba000ccb70012033c00281591c4e353471c83eb1572132c2778003000238ea0acc0090b12161c1f484e90a5a105457a4009819e00240038de31bb60fc4a6e886f10f20e3c0ac8cc72e3a2e8a0acc0091bbe002466380091bb6033c6f183f129ba21c4449858709ca14b2067c0cf1b5a102c0678e3b001237941f480070b0e3cf46988b4d10e2224c67684e90a59033e0048005000e033c6eb8da11c4e0fa42058001180237fc2278ba71c55033e0048cfb0d62033c6e98d4d07d200046d2815909ee2e7c2278dfa82b3001cbaa9441019601dc0048dd3002e00f41dd8cfb11061c6c38a94790f02478452f40cf99f61ac400b85d30776001c0ac80cf1bc25d5469192fd1c324f7a067ccfb08160bbc68f80cf203e0cae0c7857e85df001c177807100e61a9a177c017000e00f467d85d307764fb4a3c89a901961bcca834159800e102c79e800519f6132c27b82ef0b920cac22781591c6a34bc01c83e90a062d32195c40b0a0d0bbe67d84f70996005c003803d001216146948ddf169a21c4437889d10f20e3c943811f093215b42b7843d0ea2373c6db84651d7a1e720acccfb19b213dc6724003800e38d42b18e02800316242c385c90872104c001886b0786217c00041319d7e01ba004c009006b33ec2eb9257000d0026003804119f6001420389831b41001667d8009000a175caa18d4c800b00240028dda8013001400484cb09a600d2004c0050b0e0024444886d11222d340ac8d29026214b20acccfb0bae550c67d85d700122224436800724ae52cc1f294dd1c2504c600383e507e23cf46f14009800a16242c285872e8a12b425580090b320f24438889316060fc40038cc719aa48dc6744035800e33ec9978cc6800b16242c285870262133c1f48159095a12ac002803482b316242c38889111621b443283c10786164470841318262137466f413182625d1466f4131911221b45a689b7000e35346968e3908163cf201ac0090b2a140c1e14007806a001c2598c8c806b00d46b285890b0e0bbc6198c2902b2125c52a8c39065614f425f85871866162461483cb0eee2e444e6813114862ed49ef829f0f4230ec23e882517860184580432b8b0e30cc2c48c29079633020acc58905de30a42c38c3308a200d42ab80071aca33ec36087850efe0e840ac8467077e4e6c9308bcf176a10ec2b88c3d0656)))) (q (q (ReplayFast.packedGroup 6 0x104c16d86b32b5a1dac00980d5249e0964011801506920bec2eb83fb0092068c36a9543076a10548a38c7307960bf220ac6b70e02169c2158475090639d42b091f523c63b4c2208b5e88271acc3b5801300460d241a282fb0bae0fec18c80490346376473b8a75093a104a009d3150d66098c2eb87670d66068c977804906920fec17d8e7714ea175c3598013068a56b43b587670ec20c640d18413122e18e420a44139bb259147428b3714562d845ac848b170243fc0938f1680271acc3b385d700260d2417d83fb2b5a1dac02481a31cee104c98a815709f210568fd924f0ac243fa209c0131d9e12d443d869c880b189ca5e43fb80920fec1a4809a87f71acc0249618879f174c254862c871f1eac0e442a988561fd2133c0a5156506d600b8ece815f08cc1258f4a809301240578761071d02be0c781b50aee259c02486d50da2016405792d304ce0aa41c782db079e0fec908882d1ee619fc08682eb055e551c37f89fd1cee27021e7c04904ce0aa40c781b50aee0e3c16d876700b24b4c36a86d906d21b4426580af002e04e401e83cf01d603b49f780f91d7a116c48e944114ca2b5c12287711c924de426443cf831e04e404180fd0f3a0b0428b80a100de4a7451191ab15dd0e3e02c92d3036a012436a818f0aee259c368801727ae053c677930d007a06c43ff80fd2b460baa154c1b50aee012436c83690daa1b440c78059015e005c96987932ba63d746ec962904ba1e84b59806f18be0aa45634267836a15dc02c8049071e12a413392b10f420f3a1c7c049036a1b542bb80590f7e1d9c2c5863084cf01240da86d50db2016425483ed256218bc0e1c40b186906d613380af009206d40e193db18fe54ea0e1c267031e02bc024807503864fec692810f0696052c63f838f2cb9070e02486b3015e1ef4369838d001e1e9433041b5836a099c024812b028a4cbc3159096836b099c0c78059015e012496981c30d62101420982eb297a03ac09587670ec204e40da82af087506d60da8c5e88271c5c38f80050155101602c92d302fa2b6ca3e41c3815e4b4c5db826700b201245b781c328fa2b6c1c69397056e1bf49fd87a1007a4e0c6929560838702bc024801703861c5c38f841483872dbc9698267031e016402482eb01d610140ba84130a2e1e443cc87a1038610ee0378b0a8827053462f803d1db510163ce812a84cf063c057804904ce0fec4a5818502161014a9d812b05b62a6473b841316d510567a280aa88270124133818f07f60614085894b2a7604ac3b5811121122aec57544058092099c0c783fb12961ab43ff812b031e0124356826707f6252c3ff805925a602bc3c887990f42070c34c8185021a1dac2098011082a39dc20244158f421e643c88f612a8e1c949fd441380921e84133818f07f60614086810b129602bc2098e7720e21702209c049031e1ab413383fb12961ffc02c92d3015e1e443cc87a103861a64202c18128fa428438b867f14a50fee0ba95690ed605221f5c74516bd0f7e8518fc504ee3c82000c00111590f7600088d08793000440043a180021f5a1b6c0010fa50c7600088aa85b71d9c3b083ec84cf05cc3b59240840f11fc61841bd93122bacab9405984ce02bc0de80f9031e01620dec267040e04e402487610ece02bc0c78017037a0fb416d89ab1dfe01d403b95190c921d0c2f3800285df0bbc7928fb485df00ec01b8f10837b099c05781bd05b701c40308098837b02bc1338207027201243b087670696063c00b92d30f3a26ac07380e905b63bcc33981bd0cfa19dc2a195830906006485789fb2b350b6e25e89ab002e1d0c0328741117a2c5c5539128840f081c149ccef261a2a72133c0cf040f081c024876b048305ccab48a9c840f02bc1c78049040e1acc9f78266840f01243b5812a838710b4453412b92a22b44b138eea823b047488184432231047608e90d50892436a08ec44526c502be1a9823106a608ac049811d009202bc323812b02a315dc9fd41439e223c5421c8f2082570d4c1b785af023a01249fd818f06a6052c085801726363af467781b127ae032c08e88a5041e012496984cb2a76013c0378fd1153a317c56b843722c902be00b8353031e4c6c0498ebd009202bc2bb86d90da24f647d08cef029600b44a5927d03860b6a057c01706a6063c98d80931d7a02bc0e7812b27fa081c0a58bb71bd2243c03288a5041e28c4250846d052504ae00b8353031e4c6c75e80cb114a083c3a6812b00ba06c4059823f2e5612742418eef174902be024811d029a032c00b8353031e4c6c0498ebd0286382c0a8801d015e2284830907082a3005c75e818f03620f24059806f04321274b054143823a032c00b8353031e4c6c75e92d327fa081c5db8143005a3dec5e58ad71f623c34144836c8287063c240411d80921b3406587bd002e1b4c25a83532556063c452820f0e9a047438b81431dde4c6c0b787d508da2e920a1c8bf0091047602486cd01961ef400b86d3096a22fc02486d30daa1ef406588a5002e0474717900f081a05443788c911c2a57ca08ec0490d9a032c3de80170da612d41a9846d215e430c13e8fba80930124a44405980c22dd2024c2ef06a60d2c02c8143023a5094024411d8286016408e91a50939050e02c811d1dee0164177835306960904a2191fb1942120a067d241031e) (ReplayFast.packedGroup 6 0xebc30e86250c2a005c92b825d043a14949ce832b013624f4baa8229136a386434a812925f50cae1d7821d0a4a03b4195421da73a18941d78623002e079401e81d5043a063c64789970122270210ec6250c3a495c12e8615002e026c49e9755045226d434a86bd1ce608748198358875f187431284c524ae52a42d590d9222612642278465075e443a262d1131d163efca0784551172443c78d84fb271112ce12790a489631dac49e44ab92be3f82233c07722c2541222dc22d232d114616d8c8488873c341358f0a84bb1e4c349867104b91056890821520f5104e024809a880b047c1af43e3802e0d5c10e954a87b70ccca2c833a87af012c3ce43b78846156c988434ba67215721a2c4651ea10bf6141945a83ab52cc0f181e50c4a073c340820f05fa2db473b878d22ea23ec7ed81d509d20a0c72b8fb91f8a0e2c42f886b19ae11645a283451f6e047c1f48a8e868b54e47de826d13423eba17ec20f2966187430a8017007a510404d85b718fe562c04c898920a641ac03895930d4e35ac9838524857b52cc0f281cf056a083c1ca93ef16d90ad6a42916485530794894425d8d3a58bc4da4259a0a61792111ca0f07ad07563fa8e8b1f7e444c5a390f0837b0bbc84b853707bd06dea2097551e9a2a7a0d1ca410dbd068610782232b9608420b1cdd91ea102be1978b38813f008c12c820c804346347284013806a1b5426580210ed60fec00991b90b7259bc17682fb068a425404f82ab00ca2d0c97c409f813e00841fd876b006a004cb3786d90b7242541a291b90daa1accad681a305b63b3c6ec80652c2a2d0c0379291134a4a746958a19157a0284b80409f813e00843b387610f5601949c1409f8ed600d4009966f05f646e436c86b3015e3b1c15982da806b1acc04f81a30ed61d9c64d94bd002600d4010804902c60fec06d81a1298a4ee447c834503a906863d081a125220ac403280fd2cb6064c73b835516860bb4a4292f883430a9c03782d906aa425416e8ac682c71acc04f94bd0ece0b6c0d1876b19360534009803500420f94ad6876107f6058c0d09589298a098c947894311f24c2417d8345004614741e59557168601bc6c693d283430aac37f82b50566131407e806f11b22114af581bc82c70194010409f802600d4010876b0ece1d8435981a30da6027c0d0891705b61aa4a628263251e4ee47f382fb068a008c00e864907f642540b188a30e85058e48b8dbd0e4a058a0d0c7670da6068c35987610ed6008401a8013013e12d4066c7a10155027e35981a3095210b40d084050e3e18846ec8f4b013e09741bb840308162bac1f3838d18562b6a01ac6b30692099406680230ed609843b38761034600d448b82db1292326c15983fb0b5a236407e40358d660d2413280cd004609843d080350b3e0fec11685ad12c606dc07d82bc806b1acc1a482610042068c17286e080431d9c3b080210da600d448b811705520fec11642a9806a0e34010425d81aa4a7c0bb85ed098d045e35982fb1a6e008c3d2403580421b4c3b58761147a1acc1318015076e53141a48767003a4a3cac48e29128a0d1417d93b900920fec01a80e116d62afc60640359dbe399401a40218ed61acc01094c527720d2c1a48345022e097437085d707f63b7ca3681d484bb00843b5825c822f0084359876b022e1b8412ec0132371045e01094c506921acc131802305f61dac9dc928f0b3e174c36c85d707f603848cb84b12c2210ac1fb8ec917f9008635995ad0ed60bf401082db05560ad4159825d0ba61b642eb84c5249e0aa402483fb22da05c426290b307b651b453a8b4b01ba045a154c6b32b5a1dac17e825d0db2131492785d70ba6167c01082db05561d9c3b0820f06920994011801d128a0fec80f81cf02e242cc15483db07c630344bd8ac087c7474cae6902e87b734841418f6884bb004c3b586b30dc259bc17d82ed0b72132c17e83fb212a270496e402185fa1dac3b387610d66068c1fd801307c60084767851f0dc237642dc966f07b60bec1a2825d212a41e4464402180260fec3b586d900421acca8d43e380260fec02482fd0d6656b43b587670ec20f8c2e986d9098a493c010826500460074066955d128a3b24209834f20f221ca209c54706a900861a482fb05da131484a8b67221e008496e43e3839e004c1fd82fd0ed61d9c3b086b303463b3c28f86e11bb2132c1ed85b92cde0d1484a907901b649ac16e916485fb1bfc16d943124c24a7c3b586b301aa0bf426396b526e90bf635987670ec250c433586ff05b6068c36c8dd92b0d09760c08b1d0f8900d653a8b3716ba2d6c01a85da83ab566c53a8b3716ba176c5ad416395d6058a009c1d50d66004c130825d05b6175c3b38761034625241328023002a0bf423f83e327ba05b481a42fd8d66004c130825d05b60acc3b3876112924a7ca59829904ca007400a82fc87c70ff48b142fd80de079c6ee933d082507563b386b3002609843b0825d05b61bf41598949253e4984a5982fd0532099400e801507c6127424181d503ce104e03390e321fa411c87d83e5225d09762eb86b30026099400a82fd034637641da8f4b0ece097413080cd01f60194a2342fd8d66004c13285d70ece068c7678015076a102434c40138026005417e86b30bae068c767841310f637da209c7670d390bf6009801502ae)) (q (ReplayFast.packedGroup 6 0x16431441f780823092078c0a11565034ea2b8ce0812b06fc04a80d30ce633cc7a7803d02be01640318c77284202d432d82eb17d2174c0ca40d3812a016405a81bf02be005c80f861b0c26034c484825b184d034e02c901f081619ccbb681bf01e202d4679865b02be005c07b80d30616065207bc01501ae2dbc4dc835881e3025402c80b5037e03ec3398cf32966196c0af801701ee03c47a7840b0c36184c944822b046207dc04185bb04b60924917810b0405096e12d82ea84933aa467e823b1c6103de01e8230812b01643398cf3296606fc0af80f704924a243df82bb012a0ebc096812b00c602d43398cf30cb6005c1ad830b12690ebe0158a2c861748bc9a6409580b2057c3398cf301ee09243a082bb00c652cc59382ef002e0c2c87e911321b23c6ca368fa713124b2ca8c80951bf221a4016811f0c561fcc669430b80b2057c3398cf3037e03dc12487410576018ca598b271e52018c94487bf29660bbc05a867319e6005c9ad88fb22ea1e341ad84e910ba24d443480c50fe6101406f42bba9661d045938ec126b62d4415e946c849301640af8673002e1a54205972d04920aecb9785eb00060f0a15dc1bf0492102c0af80592e5a1a5433982bb09e2065449089dc85771a5402c8673002e1cac29682ab032909260af805914e206fa07bc1bf00b2057c05a824908165cb407b906e856742543c6890b18f103de205869500b203ec3398cf3252e108c8a8935d0166514407b830a849306fc02c815f016a19cc32d8017251230d43df8521168a100ca12942901664c5c63b82a712960d7c2108333125106fe02c815f04921e4434a81bf01da14842018466837f01640df94b304921a5433986810e82515c59382b321523ec485790b9263a1744aa988631176271c83482bb16da2d9215dccf3002e3b04ae595192be50ace02c81bf04921efc3e38791056617ac70287ef06be0aec47d95cb20d50aee02c81bf04921f1c0c041bf84921efc3e3879100b219cc15d82b30bd615740be899126aa4e340fa81f7226a06fa15dc55d04921e449cb92910bd626449aa81f503ee06fc00a803d046234dc96f41bf8ce606fc02c801701e2267491042b382be54f2124c2b3251252cc124805902be19cc941840b203e2644928899924de47dc15d817113ad0aeea4d83af09310926944805902be19cc2e9840b26460922159c2b325120164339840b12c10ace339928900b2102c075901f01fa05b446c935505660fb4184855282bf19cc00b87c3127e016430886210c320efc0af858d0ac61bd448b891f0c8a4d5495983b90575057e49f867308d65c44310815f0c8a4d4c24c415f927e184430c80170ce611ac89b865b2e2218843e188c102bd0efe49f86190c2201643e18673002e0efc37d87190e3e11ac89b856d1cba24b40ca456d85c20efe49f86190f8619cc00b85630dea0efc48b92ed0d5e1b8a2b1c93f0abb19cc4cc8249932209222add0c707ee42f22a7c5cb0442500a2a1c543262a42ea2a1cf0d051e3ec229fc28f1e190596200816483d7550c2ce945f080e07aca6c868d09fd06660cc913a832301640c8453d85b64d0a29bc2d9292514b600181910bd61cfcb974527a11658f453245258e2e0b6c36686d31e95147e4ee94c5025514760ba91088a2f1c543c08002838f073c3109253267e071c03745078ebe1d941f6436980b237dcb1083688a07016434d44f3a1be279c86944d382d2270a0e1ca0703864a42267cc2f0a4e30ea264c19301d6352a262c65712c9034623f87c324aa30d4b88868306ee3d446c792ed134a0654b1e80d11039119e00b8c77291210869a685d30f7e4bba1c4d31703890b1e0c983890f8230aca4984672912355c36f84cb058e1084b2e8e4305da0d041a182fb013a175c97c88f916550b1e0c983890f8202d46159489268a119c9a1930900de0b1ca3e446783264d9a210c99112490f5e0cf806e876f132c3d1931284cf538402683d683ab075402c8d0905d207560ea87c30d3256a41018421012602443e181d50d3219c449f801704ce3d4402f80f90361099e3e1839903ab188434986190c22099c3e180170932392423383af03aa1bbc1db88d688cf099c34986210932392400b87c3007a227c80f9287001e3af402585530f3a119c23e44218b6e227c2108914889f5c249bf44218d2656a41ffc98727d90ede1d787810c86119498886f5249245621d7c47d0eee5482195cc8f250d0b2e3dc8ab2855318ac78884e521b1099e13387c3002e0aa41ff8df10d310aa645e94a325c1099e1338023000d099e3e1801700a2099c308861907fe1a4ca5b81e307da44dc2f092e284cf01443e18401243a1a620f1c7990de625120d1c04b08f903ce5c6826714990166079861d0c46073c9ce81e30346132ca5990d91f7e255c10796a528da3e9c4fe9531028a0164b1641a38c3a18941d880f3185e0aa4338862303463e92154c62509322a9c15441e381e6189431181e3057b320c60041e381e64e7431182bd03ca078ca278be7176a0b2c61d425d86b24ce41af421d8026390a0eac3ed226e1f52079c25d043a0ebc30e86230c4a185400b94b300c201740ea935b0e8a1a54349849902ca1af42dd93110f02108411680f3005a39bc4e0425d843a0ebc30e86230c4a1854995852526b61d1407686950d260edc0ea845a843b) (q (ReplayFast.packedGroup 6 0x26c943820f00e201cc4d290a904d707bc40140c983d64a1c038807307de09ac2818477090603221f7c1eb07fa080ca4f85431e1a140c147846d22ed09ae4d2854283d74a1c0388167267a5d54341840708ee10240f541678406059c24f41efa8fe42ca0ddc4f72111059e04d8167063224f20b3c203250e01d40dd81670d0506eebaa809b250e1a0c0388075041e080c6f081ef127a026a0b3c3e50136083cbaa80831e1a00dc7d492df290a41a485690a90d8253a421c8167153649dc16381bb0f660fba0f7c2c707ca09ac17e8283095a2c1422182ef1e223c54784965d03de57346c7823303ae0ddc78f44ad9e563d64009965d01d6236c27b892a893f3c841f5c28321710646349819087c72ebc1618bdc84273b8c10990908717127c1a5433b8676036a1a5c48707550cee9ad82850e89094e129811522b63f1a117c5251945070ea1085af26bd057e18c89b0822f395c7dc8fb512b60e2a068c4a1006b016401a82e70e3e0b84341901f002e057c06881170d260eaa08bc71f0e32186430887c308d61bec70e8a6b277608b41f1833b125100d602c8117071a08bc2698683203e005c615815f006a186430887c314d6070c3ec819483870f8c02489ea806b186430887c30f3619b471996390b1a006401a954a822f08bca5986190c221f0c00b822d038619c4b1986411c661a4c76781170b1a1ac459389011819070e116861900b215bc0e1901f0c221f0c3ec834b032908be118822f00b2134c4c88683203e0e344cc87c302be551cb1c8fd9119e098a117c0590d0612b410b822f0186016434194b30c3218443e1801707d6337430787150a2e19c43ca460f8ede3f3a2f7c6f3002e51e4028802c87331f0c1cc407f978600b403f92468b073c342c180371cb1136626c835e8bdb0ccc1af81768bc3101c25045df8ce619bc33893492c8917560bb8f9080ff01fc0c245d1812a0dda2e0d19f185d16ce23f846d270a2a9a2ccc6730ce25792193c4cb02ae24ba00dc01b0022232c938848085ef1cd4127832705ed123636287870f0657843d843899dae17bc23d42858cbe191c469417782ee52cc1c4840705090e262c789dc850b081c86141eb8d3613120bbc1eb080e0ff4a2b8409007e26cc787806500be05dca46847708f619d4b599185134a05e47cb8fde82ef26cc0bb81eb132200fc5e1817b02ea017c032840707fa515c204828500de32bc8bc83890b4e0a9caed428583d610242cc4279af363dc425b95a483d707ac06181eb2992175c2cf85b302ee26cc14084ff01f603e428589d5050a33bc4b4882683d707aca6485d7007e0a04787848d0b3e16f42d980fb01f2234c0d18067039e23ec7d995c9100e202c43588bb051e46bc7558d81233107aea6485d7296605dc140848d160e16cc5d381eb03461a3421a82788b6722f4246c48d2a521a6c2d2c46d07550a1601f80512b6e0a12246d4c90bae175434d8f0f091a46741478ff6891b08c447d848c898b120c1d5417782ee00fc0ab8280877f2fbc23b86b10d663b720bccff70506455a0bbd4d302ee423c2d293ff080e3c3c90d869b00ca2c3406e8a6882ef16940bb82e127fe0ff4203804f03be55ec0e283892a5e03ec78785a9077e131406189872c8208ac68787a302f2430a262c4c503ee08c447d96248b4b05dc170803f0b4a013cabd86370b3a48522d2d4d3211e4ffc2ccc40724361a6c261c065162105de01f815727fe01941fe94d30b323fec7878e21152a0a3c69381770bbe21148d691a320c6130c2ff8509054e29c462845999c4205dc2618c5682f34bfc8d081788b2b0ba499e454d8ba6092229ac231137913e67878f39050609b47e541a380a2068a257c03d0036323a256c9b313b600f464744259e1e3cd471b83f716a5106e5e9854c8757241c06485a5075644142cc85d72c16325c00990af1c861c7420d806f054e03ec293441b875644142cc85d7120e582c0098e430e06106c27c90fb099616948808fbb0b8a032487e933d29fa438c29788b50c15106e1d5910529621662064cf171f7651540648599075644142eb960b006b1acc01a86e281933c5c2cc81cf0b660f941fe801701923eec0ef9126819343f41d591050b3213e487d90e30a123c5c06484fb21fe132c2d291010bae411c9e5841b0c1e1acc43887cb0532222c45784af095a165429985350c1643bc3818d95084a2ccc6ab94c500264bda2d9c3ab220a163c2cc45a5a966166689485a50b323c5a2d2cf171f7651548948fbb21aa508c87e8f17007244045ed88610f9a3bbc1d591050d661694823806f1266200c381960b041e004c4fd8c651aae56822d2c1df054e333c9fa901e87570eac7dd45999f76507c7dd960b04ee426c1d0c013025908de1d0882b046d164607595888b13021c0448a748b0f1a2c3f492448b0b2444545457f8666480a2bcc0492dc1058e00b8f4b02c515be02785b3012a4df22b6c18d014e46fc9c945638b4e167c12444bf897e2dba2aec4a90491154e04394a68a5b1ef470d45218f721ed463740c38462030a278ce57262a3a4c1478e4a801311a40044467889a3a3a211c6e9142110161c7806e824f049c54d43b9a9ea445a1d7cb75030a264c2f2435b84be5564131430b84324e147ef42bb985e31ac3278c54850b53242ce94d884b735cc9e187ec822b0a1408a42498c5e) (ReplayFast.packedGroup 6 0xd6e13881150a762f7c5fd896f17e60d6c18c8a45031e15545e4800f021e0d1c5d98149167e155c5f3848f08e1155616089371b5250cc5fc8bf1109603b4ba196bd109e128c2ca960516e514ee5fd896f17e60d6c08a82c104e20c640c780170aaa0d1c5e4853b17f24cb41748ba915de36a4a198bf110921bcc076974326ae20ac96780630cfe5cc45018bf68a7709c41a38bc90e6a017c08a8319002e018c33f87970aae15cc5f392f317e623dc476884f10862dcc29d929909462fac1268edc8aab09c41ab8b3f17f60d6c522800f17662f9c04486551dd10d6e08a827106321b041ad8bf90aaa155c09e85770ae613ec5fd8d5717262fcc399875711da210c5f38bf304e20c644d290c91d5e35dc730843d04ee0d1c94c8bc88aab137c08a818f0292043c5e4835b17f209c449b8ba905ba2bbc3a6849517e605d416083190cfe2f7c286d5fd0a190d6e08a82c1031e4cb4007804905d21c7c5d48bc917f62bbc2aa849517e636a41ad8bf08aab01245fd800f1792063c9968ba90ae613dc5f98509ae8636a45f8411584e20c64522818f002e265c5f88115105a155c2bb857317f62fcc5f380fd01d62ea4284800f0dae1b3c5e494331b52212c42182c5109e23b4577853b0eb22fac5fb8dd9294514265d48be717f62fe45df893717920d1c59f80890caa3a9208ac82d031e265c5f882710aae15dc2b98bfb17e62f9c3998509068e2f242aa932d0e4e26445d48925296600d46d48115159a1f222aacbfb031e2fe42a5c93726ce2ea2284cbfb04e20c645228b3f06ae022432a800f17f22ecc9798f231d4e23d4141822684e301241388bed27d604440c7946726762eac78781771eaa4224a9d899b1c6d09c60c7933b029e15dc5d58be727d604445f98bc9021a155cab48173148a276c13882c1153a2f7c577848f0a1a4cb43078509141514365fd873717f22ecc5c992f30c0623cc47b88e1109e1c3c3868b730dce2fc425192e28a1305dc0688424855b2294156443d948a1c0c18c843d09bf01245fd415982b2053a21ecb3f011219546ea843d0e9a0d7c1ab810f031e155cafe814928824dd224fc88d0fce14340b08155017d11c60448655087b2a143ad443b83aa1a6a217c49d1486128220cc43d08310f362478be6870f158c0374381825604b44ee427980de3f7c1d54169a02205a40c7834d26364f242c58271027603e40c2827901660a36241849e84f30d340b4818f263609c4808858b05b20b8c9e48381295a0e1c217827929a211c44b48577268a355c952828d1eb640141449186851b0d349e48fdf289a1864806854b0bfe30e213cc387069a05a40c7931b04e2404407c858b02820b8c16c8093002e4f241c083cd08963f7ca268a951c42552494783a902ee52cc1fe8279051a3c8c382828b1df50a36a268289051a406481d902d0bfe142462e43cd869a388421d84df085e0e1c1a68169031e4c6c138901101f2162c0a0801700be04ec0c282d927924a3c1e680cb07560aec5418de6879b024c20685d908de0f3402485548877137c80882e305b252b4a69843a89bf0e1c1a68169031e404417182d9295a4f241c084cb08e2137ca6983fd1c42349c0378fdf108a1a7a26fd4d7262510be217834d2022137c1a68f0f099640442de84711ce116f677c8471128d137e26584e9152a11c6024899e885f083c1a68381031e4f240b483e52022162c98d82710126005c02f802d018a0e1c2de839b01f2050417182d9295a04ec0c2811f0c2210bc35f85cd243240e2217cf0f085e112c90c8f04885f30bc222842f1dfa3c1c7ba828b03a633742388f2309be3e3a308c20f069a0e040c793c902d20f94808858b263609c4049801700be00b406283870b7a0e6c17182d9295a55242bb934500dd16f61cd82e3023e3f7c2258a0b0092390c4cf85bd09961afc79b4387869a05a480882e305b252b41f2820f080e102c20083870c2a0124308806f1005184626586108c2b05a41a6840b080e063c80882e305b252b49e486148c2318444cf8d271c411866781828920b91856024806f0ab2437a1c3c34d02d2101c205907d031e4c6c80882710802024c00b805f005a03141f2811f00920e1c3c893df0c223ed435f8eea8c23132c4cf91328c1f23fc4924169a022063c1a693c905c60b64250846d02d2282a1add29500dd05a680f834d06b6097c0b48977012613822d2c4a10b4908560688630842727141098215044239e2295c0650a5601642d2452b80b21282196c32f065a29d220ac4151f8d12b64d984ac864b0c9429540d1881603422a7c4410a9d086e229821a806b188401a45218f761482296c6d50a5915be2eb863882d305d40b440f582ea15ba014c02901e9007e00e801e82d71ad40b545c3841e23e218ac315238d0fd62e183f4873f10e41cf458d82da256205bc189016d118e3c0846282d305a44a0456f82d224c228bcecb15f112b68ef86d1255d127e24e83aa88ef52cc23b83ab0d3611b4241899100ca0ff47ef945708f65acc0374477880e110ea6485d729110fbe8fe91f087830f042c7872683c7078c39142b586ae01241aa42a5835a0a92064d75503d6073c064809b041e110c1f781e5056a07944f143ef81920fbc9434443a50e52cc1f7c07300e2269485b40c987de0324943807100e6269485983f721510fbe06481eb039e))))) (q (q (q (ReplayFast.packedGroup 6 0x7264c8819e838f040439a83dc82b718c4123892282ab1cd419041158ad6473a071c55f131d035e0ea80d0817734546fb4089a6160fba003c23304963d7416d4001809202ec003800115de01945ef8089007a038c5fc818f176644542948bf101da2dd205dc0bb000e022401e818f0d6616445ba40bb800e0004577806517be0174044803d01c62fe40c78017009202ec07c89fd032a142c9f986df0a5200b425b8bf081770004577806517be0174044803d01c62fe40c78017132e2fc429490b31322041c5df40078092005c044803d01223af40008aef00ba55f40328bdf20a6038c5fc818f17f6001c06b80bb05ba2ea449b8bc9068e38dc0a58e2109ee47e205dc017298e0222003cbfb00022bbc00b8089007a0244126800705ba323a003c00115de005c044803d01223af454e80a1148a01945ef8be7091e0174abe80e317f2020c5d48bbf0dd602ec3d895a70bfa14a48fc8bf717e20cac0f291470052001c6da40bb91ca23743f3883701760554a914001831e022408a80f90002288208ac115039e00040718089148a063c00b87cf01fa12bc4c895f301d64fbc56b8be70756067cacc8ae7092241048af8b8a8277073c1eb4115822a02240e780010f9d04560448115027204ec2c54115800202240c7805f0b1a26ac0e793ef27da4a0c1eb40e9802e0962073c0171d7a017c7a881b08003039c00b80890122024c75e8be7039e2914000847f1d6e123c3388bdf27ee5b2c34d802d0362186c30980b302260724201840908ea06dc08e40018756022404981cf01c6063c00088bd093213840338ebf03460e1c912400181ce073c00085f900d65b4424b8beb00922fec00b80890122024c75e80e3031e017c6ee8f7f20a6323c2f282eb054e03a40a2811511465cac7a4950709da2fb208acbe71ace3d648058bf32bfa09dc208914081d3063c00b9053075d000607380890802125c00b809101263af40e780e317f2063c02f8ddd0816414c647806f2da21794160952f2d0a2fc4374804917f62f2439a836317f22e4c5f3809117662eac3d8800111be123446a863d0eae228c7a48e5e81cf2f9c0718bf9148a2fdc2ff849100920eac5fd84a10c9e102c88e40e381ce038c2508a4501c62f7c0738bf709260eaa073c0e70111038e0c78065265a2bbc07187c3038d038e071816f13b9038e04480e70632038c5f9800f17922fdc156884311da03a41a98bfb22ce2f9a074c00f04e1039e0ea83bc81c70444007818f01c60c645d585750295038e088818f01c6052c4b4857517da2fec36480e700ca056c07494810229039e5f38bed011229145ef93a7091e0e748c780e7230d056e0078bc9031e2bbc0ad932d1751056e14c824f058a4574a629122822b003c5e48111031e038c0a5857517f61cd44b48bed0d92155c0448a4505820b8417480e917522bbc41c82f711aa056c3ab92e70ef61df43d78bf703aa4a241528b8881c704440078bc90112051407182e11752093c113811484e301241ab422780be03a441f888d05c24ee45d481110112005c07c803d130e00b406b84bf094612ec5f88bed0dda039415c85110776089c85284eb09c63cca113c0490e3e05bc64e81d508190456044818f090210d2071c00f01c60222074c00f0112063c16082e1175259345f880ed28c6142c01e85ee81cf075445f40e3831e005c07e80e701d255f4388937906ad02260c78271063204545f6835b044e226c4268089001e2f241568bf3092a155c2ba8bfb0d92038a156d299286609349878ba881130d6c4168bf9044e2254476835b022a2fb41388319148a155caff82ad17f64bcc39a8bc9068e2cfc0448be6855b04545f686c704e20d4c2ba8be7055a10f423f8840844f137c1ad811517da063c36483850aae089c071c4710966265c08a8be7001e2fb4364835b04e20c640c78bf1265a2f245d494c5049e58dc74a883901c636e2259cbe7001e2f2408a8bed13a62ea4a62824f058a2bbc0328bdf29720e744f84471801e04545f6818f1e4611c417e826d214a4cb494f82f91e7511c60078bc906b604545f689d31752093c852928f05f2136a113c11517da1d341ad8271063229140c78bf90dbe2f9c0448b3f068e152c5e440898d92022432a8ea72bba0bf411388f4870b04545f686c90e9a0d6c0c78149092a033c07f810f17e6365c1c28aef0a722f2448184a317e25d0c5fc86df05a645f21adc11517da09c418c818f00922fec364847102921254085810f17e6365c1c28bc909660d6c1708bf90c0a23dc4278b730946135a259cbfb05821b7c17084b3175111c6024811504e2063c09e84710dbe2594b8b82e105d22bbc02b806e89672fcc844850888e304545f6804917f61b2479187f104e204545f6804917f61b2423882dd17520ba45fc893717920d1c59f82fb227d11c608a8bed00922fec3648f230fe22f9c08a8bed00922fec3648271148a11c41a38b3f01123a4a238c47100920b845fc8b9304e2155c08a8bed17f61b24160831917924a7c39a860511e62384aab93271b8511c608a8bed00922fec3648ba905d6003c5e4824f214a4a3c17c931286b72ea4b1e84b2822b01244b78bf3022a0b041388319031e2fec29d873317be0d6c5d482e105ba2fe4577860308e20d1c2868bc888e32bbc5fd8319167e0d5c0d2810f03ba052440b85572c3d) (ReplayFast.packedGroup 6 0x1b6c4b285ba824703ec09144538bc2114a0bac175080e00fc27044538756114c225843d002e120c32e87a90b2a11ec01f8edc88a711b4716444ba9664f3cac741f9959608b40fc9242887b112c204843c88974f3c393443da96610fc39344358e2e1c74b408781102510861a49098882306aca148b9087df3f14890828f1e410826a148208868f45ac7da40d388de28bc1a380d2849708cc125898b1c5a282c64e85250add0f7615394ac87af12149f843bd88a63f5a1adc35906b50ebe736905b08a6415a096c23102590eb63fe8e5887432a5c03b8e9e873b3e6c22e43879f2a48f21aac24901950c7e55782bd0f1e14a496342f7a39e2792124c71f04920e8405842498e3e01642e980b505d603ac12480171aae174474b42498ba602d402c871f05d603ac00b87bf0492229c9fd867306ee3a5a124c0b500b21c7c17585d301d62fa400b86d1081610820f0d6a71dd5062e0c6818b142901b62f582492912078403642718006032a0f8c5eb00b2381206bc0171fea10b2019d29f18bd000e00183e50f7e4954138400380060f9402480592661000e1f280d7299607c40df80030ac60164340874d0d0616b405a82091cee060485990b91cfa45cc8548fb1217600cc273859283e30f9400194cb03e2036c74341f187ca000c0f885a301ae02c434987bf0ec625240ca41f187ca000ca6586810e9a07c4a0790d928da444ca068fa50b2507c606b80b107ca158c0f88e77012a03e407d888683e3016406b80b114e2012434989c10dfe1cac0f883548007035c0c88761016206443b087bf0d26035c2b18017000617a42f380590ba64c8cba0914b25222b5c29a90b2826716a42d785a10d4631da07fc0ff009204ca07fcc2b17da29641d68bd118b2277c42988d510a2210c42c87e7258a04cc0c68c55031e0c7c1c38bb905ee03fc0a4855707390e1e62a930f05c209340fe948b181a057424980c0863f04cc0c783ad17a230ac52c8bed01060c7c9968bb8863f277c428884310b21f9c0c682f702ba02e2099cc5514b230ac1d68bd1154a0c7c1c38bed1952214442188590ff6215441d810114b2063400b8b810266310c2ab83af18b20f5c1de8bb887af32a4428884310b20ebc62c87e705ca303424980bc877b1ef416183252c6e1cb462787730eda1bcc7cd82da875f04049f182f7049a4c3c5dc43ad94b231541d683ae804f093401343af98aa30ac52c83af172a003c5528bed0f760ef40538c431a82501c5b543bd97da063462a800f154a0cbc9b69370875f003c5528bed14b2063419791ed26e10eb62488c2e873b1d6461740b783120dcc42c87e70ff6021c92280b723550e260769794870f021c61743858ef21e0c347438185b60d621b1d41126e60fdc9d04361893209c21adcc6d02ed0d5e06a84fe8657026c7d288ef1d150c862ad90ca862b01bc57c42c997521bb45f842b989164b32156c24f236e036a040c0030e36153203cc079010211f2154d31700a50a960ba93c084e32a9c1d54053838a014c1c442598c560aa486d424f849e13320d7ce191bfa40220d3c07507cd05fe4c8847a81972b341d58acd034e52cc9ad8017090611b403181af00be100c5668065058209643aa95d1134a2f0c0bf94b3034e080c63f80cb269a04740a289dc835f11b402f840309062b3400b8271035e2b340d394b326b509c623680651fbe017c0318acd0906100ca2b8377034e005ca598c8f00462c5c1028e9e84b311b456684830806069ca5982590e3e26bc4ee811d1a724d6a12cc05f002e07f474f81af9bc22c5a0d3c27108da01947ef81a7176a06bc16682c9289a30ac5f341af84e211b40328fdf034e2ed456684830806515c5c881ad0bf2076c40a8837290606bc61980ed13221a420d7c27108da01947ef81a7176a2b34241840328ae2e440d68377035e1c7c82841af84e211b40328fdf034e2ed456684830806515c5c8944d075a30e20d3c27108da01947ef805f00c62b34241840328ae0ddc00b85f92862363c3aa95d104b20a9416c89a501425134b008c3914aa2f9c1b0818d140213048d589cb139e2e4461981af10aa214433492d50dd22064470831d210618ec0ee87b10e1e1a9411081a6854b515c1bb8d8f01d650c400b94b32a6e0adc41882a521650966138846d00ca2b34241840328ae0ddc6c7875501d650c47ef8063002e52cc16082592a6e0adc41882a5899e174cb4395a484e32b341d54259959a0eac1608acd090611b4201945706ee25ca10ac40b0429093e26a84f2841b198412f8599124902c60a0824f00b229c42b1812d1d7608ac1558227012a02c410686950d263e14496424f844e016463b934d1c4102c602c8141025a02c49708230816304b4118814100b2093c338847b01623b02127c2270282016463b934d154e112a0a0c059016a0bac075840b2d96186c309812d045608c404a824f0126162c02f840302820c549c2424f825a080c1184227825a012449e412da966089c04d812d13b9091e4c39444844f01241c041bd841e2b22096c12d0ba61c7c3df82270ebe15740de840b0d3906f60de85d30e3e12b4a25812a844f030c0dec74d0d02174c38f876b043a036c11382470c6a06f2123c71f0ed6089c3df87610952005c0018fa10d2619c42e083aa844f132ca5f8aea825b1c7c9a686ad025a02d402c85d118bd)) (q (ReplayFast.packedGroup 6 0x7dc4bc898d22c649bc6fb869b2da21184712882900f201cc9cc956f23ae523c5f284cb00fa150c21b8fea80fb3f3402c89791bee01c41b0869b08c22634b6880171c4a20a4104939d03ee458c03c8073273249bcab78be5291e03ac8eb8ebb08b201f469184770a2a54ec17688fd1eb20a0c805407da4de4e7412e407380e601f4116407981d60d7c04d91d7200d01c6038805900ca4e7405580791f9a05f411a836100c2019454980ed01c34ddc0f3407980e201941b0807100c2005c33880e1191e09e403c8a9e81c302ac038806504124e740c7824126ce566a055c07100b21a6c038805d002e018405580650482150c829818f132245cc14840ab80e2018400b949100e201941208209216602ac4e04071831e01c407081f1021e120414b8ec12d8245ca14bc0e100e2005c14b84072be645cc03b89e2852f0384038801703a60e84af941f181c201c40f883610ce20a5cb6c8245007e3a7a14bc0e10a8601c40f8868301c2005c14b8011191d0a5e760917283e30a5c7bf820500be005c031905300e2063c4c895f301fa26ac70281f1295a2b7c4c0869b080e1a642d387bf26865464b9584a4852f005c07080712be60a5c0e983a0852f05f4102840b0092084603792c8840b017c1f280e100e21c0c3e1862113a25c0c4a78db5080e07542c1806f243e0ebc1d68ea30cbe0e4c6c540e181c2090431094952e0503860c7936705f101c6038817d05f2038402f80710f8618844a7893f040a2c02070c0710482026605a8b0480e30264070805f00c6005c829818f00e247144c895f31356008c12f947c81c3063c12084d313220a4204cc071002e531a038c4771e1a063c00b82ff007a1f3c2db809918fe510403a807107ca29ec8298069135642cc5af8211052e564c274885d01c24214617885f251e4c1c4358d3f191214cc20c42ff96da2d7a159d70524a90a5e8409168841750a41b042098412082c159829705f302d456b420984120e62105c20b0412079a159c20b041254fa11ad6c3177d082e1048297041e013c105803d1d824e7421d816d046a562c14cd68d20260fdc4c442358412013c1058ec10d3600f410780171962495c04d8c7f117a55844c8859d020e59d2105c443041639dc107838d0f860824b68823514c1082e14b8209016a230c8ba8d4702d9082600b80590d060a6401a856304123dfc2f58081041e39dc159820a84130a6401a856300b21a0c1078361041239da14cc059041e1f3a14bc20f16da405c1b082412882564c12290b30156150c21b82bc852312f415e90b284e70164a4a93df00c20d843388017132211f413c8291076609ca148c3610ce2264423e801700c209e4baa8059292a4f7c13994c9045a175c03c8d9509fe12ec4144279819e3924647427386c219c46fb841f04825d545bf8ee11dbe05b41f883f7063e46ca134c3610ce2392412bd287007a092e00b8c8e848b00f433885032db109061b086710732090402c81d5007a5b62120c0350731038627e80e1185d08de1d592db154d08d60e280592da21d0a117c2e1251d074ea59869a82ab175c10e4105aa22312a06cc08707ad02de363818d0582542442988d510a24ad442a88e1106a1ee416e8299137e26ec57c8331045e4bcc3ad81550e5a1e0c08287310e5e16fc5e685fb0bfe166c402882f116e03640d281d316a2196447880b7171a5a1454840d9852e0a4406c8256845f1594600417586ce08da0b6c51905821f140b6817503ef0164a05933e82db05b41ec851901d61f1405281f7041e08bc5ef818d239a018457987e510ae0de418c8a91031e2dd4120422f82c61f120fbc7c502c62f7c0b680a507b214643e28059058249aca4a9291035647bc18c889904561f7c0f48234838b016499f4175970e0b445c7416d947e0b44527416388fe140a0afd14b02e103a600b9536815729ec04d405389f209a4786828904e63f22022c0ab094202ac0af82e9008a4c3c07483ab07163f740ca805306aa01ba074c0ab02be0ba4022930f262e121c2c78e2c81570054055858b03ee030a055c03f02be52cc20380ab00be0ba41738045261e005400b80e90f2e05b40e2816282db50bc0b68525263d05b6117942e81d302ac114815f05d2261c07c803f2966101c02f8045261e005c4748daf02de06c4ac7816d01d2014c0b1416d81660914241824a82c70ba413c40ab808a06540af82e702de0d5438b80ab0bd9057e1e0805f00ca264499e8ddd081256a423d84c4808b4cb402285d70d66057c173965d29325314011800f02c61aa439f82ff061208ac2f6415f808a1acc2c880fc808b4cb4022801527724a3c27f84d729665b3c953815f001e0be20afcc55002a0c4c1dc83aa808b0054022932d02be4a3c27f84d701fd057e9969498808b05d41748990802b10f41748015008a05b40ba4045802a10f422582e112ea03ec21e4015887a0b842258453008a003ca628261031e097c35d85a10b5e005449294b305f20ed44fb958f07fa432423a84c4808b114c22594b3087a0ba417080450f7a385cb668263003a1ae413c40458afa10f4170844b08a652cc17380452982057c12e921b046223ec5bc445388a600545de94b30fc1114e3e1844b296610f41708a6b2cba2dc4338893b2bd1112e00b843d0896117422987c329661a6222ec7170e3a13ec2eb850709ea) (q (ReplayFast.packedGroup 6 0x80c0a28041027204fc1f2934f293e13fc27082dd2b010c26a5a8eea860f187c1d542ff89d2444a0bed75501920d1a0a9d1152092444c839911102a6441a00bc01702f90be600b95ec82bf005c0af42f5802e36ba179c01707390bb600b88288103005c04042e5802e0efa03fc01700fd03de00b80f685a3005ca2342ad802e55f2083c017020d0a5e00b95f28363005c0d84137802e04da148c0171f0d09e600b8a1684eb005cad24269802e2c5a124c017178508e600b8fa0846b005c7614227802e0b9200cc0170031089600b83d08447005c388421b802e40aa10bc0171f3507de00b947883cf005c6ec41c5802e3af20dcc68508cd06be3298c2e834f1f0c34b417d8f8612d20b3cf6913920fa41fb8f6a82c700e406f925d10ca0bcc471911c82af005c2d385af07c230b2099c0170dde453c616404d816a019c02589a501f60b04026901f05d650c42a0861702e209d448687ff0b4625fc26889ec81e702e4014907881e34384b8c911e81df02e460d40bb807611141fa4005882602ec002834f044e269a002c413009224f402494e1017601643df8005113e4a22002c04929c202ec02c80050c363b02002c7bf000a012405d876329c201649be97292eaa12a473980f102ae03ba078c0590f7e005c3389255092e04ca077d4e100b20d843108403250e52cc44f81a701c740dc1d540bb941201943df933f0092538403980bb14120124a6094e11bba0ff418583aa8177104c02480050176080c0b380e3162612c438340bb8f7e4cfc02494e100e75b44202406d859e0b4458940058092001483094e11bee01b40028017070e3b02036c00520c201ca002c06d00b200143df80bb0ec201241b48df71bc2538404d8b490ce258bc07980ef00da01646fb86712c5e0124b9480bb008203c2077c1c5002e0ab46178aeb0d62131c64a8d66817701b402c80ba80db005c07780491bc2538404d834f00da058c942931f283a1d1c62f41638092538404d806d069e03bc1fd8249000a058a0abc98704060d4c9f640ef802e099c0388ec103d603bc94283fb1f623ebc1368eea81e31efc00b81570bae1b544fa86d1096a06bc16d406d8f7e01b43b080f1071d01b600b928501de5b44a0e806c82c7525462f40f386921cfc91e40f1a67e09240df400583aa00146e892a681c707540029268816f02d45ef816305c202dc1608a4d15223074303832f10b2038c1348c1e81c7058c1708c1d058202dc548860710b20cbc00b80e3181a03c460b8a4d1802454c8e740f18f7e386c2b8835513ea1a62071c7bf016e293460e816305822a441b883d90b6a176c6098c170dfe1cf41f6867101e6302205bc163180205f41708c1d058229340c6950910a623541b883d9031e02dc19886c5181a038c60b896f0222020c07889aa82fb012460f416382fa02e41b881b90e061f140b18a4c837306e41d58c1d03aa1f0c068872883731bd45268c1d02fa02e41b886f50f8a058e0c6950910b2300454887e7248903ce05c83710f8a06341bd87bf15f203cc5c6933f2c7606fca188a7081e7214495a885911024e7cb8783bb28622ec205cc1e7183a02e40e287af03ce08d41b8816d149a06341bd8855107603cc050816124a206e40d59475176103ce11a80b9038a1ebc0f3837102da06341bd88590fce016434d847f018102e60b181e7046a0dc40b680b9063208e442c87e7149a22645c640b9817208c4041850308fe079c11a837102da0dc41ec80f2817308d410d822320d6079c11a837102da08e442988210446085c04181e9132a55e411280b9013605440fb40b983ce08d41b8816d047221643f38083031a2e3405280b884730dd41b9818d149d088e10b808303ce08d45148b5516361ee40b1939484370dc4b70804914e5085e11a8371044615e4111811f046a09e410b8a29031a079c1b8816d16aa542442892b51636029402c81cf0d02432c10d85c51cfe499440487cd0c120bd42ee823884371a047d18ffd02ee396c10d8ff2844709e410b823506e229cc7d98059046a0dc453990cb039e1a042e28e7f24ca202486687cd249a088a13cc23506e201640e7868104f229cc8658fb30b8a39fc8668d730b2e088e340822282a348f40a8931884f3047c11a837100925b847d9823506e25b848e381cf1cfe43342a790c084e7175c36e4269822a300211ad39d17bd07de5248a290caa29420f8c0591411079e4ff8059292907369c0963683070b6480f965c825356f412741198d0a18342df88b281c3051406440ab8736432c02781df1e1e431c2ad84e912fa2194449895113ba262c95d8cf1218a42fc32b934300fb1c0c297407981f6269418387fe805b0164014802d04e611dc489402d802e0164a4a8503117a04a41b096d10052018402e939d00e216042be826902322d8c75e802d2cb21074aed825d127900a602c8fcd00e600a4070407380b237da014c36100521184281402980c201740388017005216042be811927521e649cc402986c20f5403982411f9a018410480791322491c2a183b3273a0164a4a96750052060cacd407986c20f54120806100ba4e7403880791536016403e80172da242d46b38a8c80fb016400b816d2da2359ca4790db221e0fdc88b407980e601647e6806100ba01c4764809b1bc207340f3407386c201647e6939d039e0824038801701d6) (ReplayFast.packedGroup 6 0x1b5461586f30de210b435489170d9a0124088805303423e245b54111802a2b6c032805d07c625143fc410f82161ef408686d51856245c0878bed05862ee2087c10b0f7a04343548773002651f2073c0e701ae0cb2086c6d50d9a1b4c0da80fe81af245c1f6831103f62b8a00bc1b501ae005a085c6d528ca03fa073c31b065e29fa06fc06301cd036633f8cfe8053019401440cf83120362059d4b32a2102c636982f2815b004c41e400982f60022049c1df07b901ee03d834480c32834522405589de0e8a028c20f0f11002602a8008808f3e942e040318062011c31080ca808f00c40238355296600ac065404786aa065401883550066538c15394d30b9a0bbc201840b1f4a0eac828937328a60e942f1804710be1f2c1e284590b81013611681b703f100ce1f280318b4a003e019800f027a269407c804d016a00c402c83550ac631dca59901f0d060d84059837705d60d840598059028a063c7d2805118324dfcadd94311bde471417d84691cee26d45af4051980a0d82018c051292a1a6c03081df05ba1a04077818f0066003c09e8481134a03e40268145023e0d84133825f049202b45498c8127fe550c58384f1018a0bd40fb84cb0b3e016c01880df03f2170c13f87eb1382054a028c18f0066003c09e84812d820134019800f027a1a6c133847f049d0136019800f028a04f40c782e9006a2694270893f0ad258fa007c04d012607549f58035022255a40c7946705c2003c3e1820d05d200cc229804900a202c435e8361089e1c5c21a84f70d524b8c23e92d929b102c65238e2080a33f347bf8050812700cc02687c305d2063c5508035046d014683c8314809b0134028836101f200f4549824480a3013401980b5031e4faca33933b2ad205cc088810d05da01445389163012602c494f8e208163063caab91c307c216a44a94093837654ec8e182be809b0d84338804d01264facab482a519c611ea049c04d006653444ee404d816a1a0402682eb00b203bc3fc816705123482026c3610ce200cc0c7804d27d6519cab4810d054a11f432181511aa2355ca18949a809b0b74019818f154100ce01993c5029e05641b0810b0ce20ab40d1810f00664f1467780cf02920b84058814f000a0564049836102162bdc0a58461244a167c2d78d57299201320a5c671021636d413a977f1dae3b9491241498066043c0c781490f8608341cc83551c41052653880cf852600ce08e80cf031e0abc08e81490296043c01987c3127e08b4b34869880670abc08e83530296043c05a82eb203e070c3c8869b045a11fc12781ed00660a9c5dd89fd22f642820f6c4950dbe07b42768c2f1b2a3b220f6d01f17760ec42d08fd0838702d4175810f02960abc99f95bb203e0d4c0c78721092a070c9838bbb00661e8415586f904e607b2019cc5f006654ec27f41c3816a0bac087814b055e4cfcadd8683203e0d4c36f81710386275a157c10f016a0ad20a5c059021e02d415a811d029600d4538414b831e052408684950e42012402c810f05c2158c63b874b2ca249441b0842b055e4dacbbf410f831e043c0a5811d0291097e03281df1a2504fe488813f0b090816615830e83fb07f4032820482df05bc78f423fa93a106a115c0031bed007e24b801e83a703ec022401d84be098400e8da6836f249411f866081a70474115407f8806591a00fc2b3036e074c34d867101a60f9400f806300fe52cc1aa802b065501fe33880f901f601fc062811f0d36444c78d94b306aa4b0486c8fa50d7d06de0db81d3932212e4a4641b783a6034c338897113a21a6c9ad83550056133a069c6712eda074c34d8403291a26441aa802b0ce2018c13a80d31bc21604151811389da30ba069c69b080652344c880630ce209d49c285d1022633fc069822c8227100ca4680ad0c36184c08e8cef19ba044c0db42e5841e0d4417280b5019628741638c2b00de0b649a1957a85cb083c1a1852b05764efc8008e76857701942d2416fa9e20eaa09fc18d142504e65f08b5e823b0aec0b7869b05ca125c21d8203009204e409f8319010602d402f803d134a03e403285e516ea0284175933f04521ebc95983c30dbe047452a937b17cd099e133869a85cb0aec0b7869b08fe10ec13482030272093c133c9a520f211a41b0424f8d0202dc0778a7082df169414682670406012413482bb05ca093c08e81450a0a13f418584010eee0c4c0e7806f2b6a249c657816f0b3a1142189c203009209a415d82e5049e051427e811d061611fc04184c306260d341ff43138582019450f8d0b15d10c2e22c907d05de09641f283ab081a0f2c4fc909721420f7c1d286851109093e10181450a0a13f409f824f062612241858904849f01dc2138d57236d04761018269028a13f409f824f023a0c4c185d1e90c961222172c20300920b940b786de85cb080c0a2826904b230bc127807702720b942a8830b0627099c111430b81aa0652172c2690406051408e824f027211944d242bb8196080c15d8059027204fc4aa42bb840609a40a2835509da00ac617840b023909a6a598203028a010419380490616099c20383fd07561a6c241826906260c7c15d83a905ca0d5c0ca42e585ca355c36e95d525490c7e7908fc507be0a3c0aa91208627080c09f830b080e1a6c022430b861601041018139027e138405c85a48617)))) (q (q (ReplayFast.packedGroup 6 0x4d6c2d98c19185d00a634a8693004200b4033804b134a001401a856329664cd43418361034614742a2931f005100b600280350ac652cc0108067203e02d4341933506c219c40d18275007605b40018029800a3f3c60c842917fd0016010803d000a1a0c04b8005001f003c0384005800a075402940058052102c309861b000a01c401e805f00b25b2c61a81bf06ee4a4401686a104aa0dbc28f402d8042007c00280710052102ca598403075602d40df837700590166002807101360014014840b296600840df8377016a0eac2018071003e08a4016d755206e0f9a014c00500e20f9401086810d36101cbaa81eb0136348c1078fb505de3f147dc8f9d08720daa002c01f007a0b044c38029023a4a1c9f681c500be037c0d8933f27620014037879f01a5001637b8005010600845808a2316122eac5779391162900a60108987000a102c0a080b500620be4a2282292d9622a45384021804200a4038402181920f94014802d004100a60328029004100b6016809a8053003c101402180ca008401481df041500a6014805901e500a628180290042101c02c8e0b277e00fc038802d061a0d7c140402980b2008470593bf0a06101c007942f005100cea81811b1b29008602e80210166019405c939d0066016400790791f9a37dc1af83330ab502ce02c802100ca03ca010c05d00b2525401480b3004100a6032939d001e07c42f6402180ca01749ce8059292a140c0148209020a150c5bd959b18924e5c2eb843f043a008202ec065005a040c03280b900ba03bc118822d00b2107c6fb8503001e03e407d895d04ba0d6c176830101ee2694a8995e508d24afa081c065017203bc116823100b2107c6fb8503005a003c07c80fb12ba0d641768301134a5794234907881df19c403283608163005c05840af80022a2a012c11f16422df40578333004903463548d5680670194081868101de034402c869b292a0d8445e8399045600ca069c0d327d900ce888812120f243742308f1f0c7a13a415e8c2f01f200cc16e90a123ae46e2081c05922390346032820901a201c404d8059067e3a3a068c0650059032603280b8807714ac01d406980d201c4340803d2df200ec085839b03d6026cbaa8fef1fca34cc10781ef073d01a6085839b007641f4250849d07ca116478681ef00720e9442f886b01924a1c0f597551a4601a47f78fe509563ea420b40c982160e6c01e849d094226440f7805f07ca00ec14b810700ea01dca28806f13c100ee205810b073600ec06480d1042a2db434086930d2a0d8422c8e7d22e642e43558c2f215a040c23085630ba6057c85941038216040c85d40c98196102c3418071250d00ee01d80c91f6100ee7d88215016a01c43408b6d0996042c1cd803b021a45cc85c85930e9a15fa086c40b01a231dc80f810d1e19043e1479120821b09dca1090928193032c03880c8821711dc854410389ce42ca073c54511a6148c0c240cd823a162a05eca7d066e123c5e040b180324a9c10d94388117022c0588049151502c604583cd009204fc00c8319002e02c4296873d254e155c5f68be701ba021c09a815d260502c604583cd009202c417482e10582005c5f98aef175202f42fc86012b1e37dc5fb40bd827e006418c80170f7a02f426c8b3f0aae02140d292ad1036077205ec31906922f24a198847109620643f381db259a06ac0d68beb28522e22045c08b07ca1692045c08b009204fc05882c105d2006418c837310b21f9c42a883b05c2005c0019269194629bc23f931f0aae02f417b92ad18662c045da80af2c6e0e5c1a4893f170902f602480170e9a553c5548a792c6e2a0405e84210b11022e024813f01620b0400c831906e621643f3885510760b8400b80cd000649a46518a6f08fe4c7c2ab80e702062aa453c963701162a042108a7482070dcc42c87e70ff611fc060815d25ad039e23f8aa505ee30ba066c0ff002e3e9400a892e8163005c1388726815f162482a408b817a022c19a40538c421a6a00cc01719ee1ce439d96cf0522086c2d24017802e014c36a94b104b1005e36686d3002e1dac024893d01620064057840b019902c6369875f0f7a0fb457186a9015e006436a8049080202c42bd89a3083a05ac7f8847c8163127400c40af80321d7c36987bd0936085c1f686a9132204ca00cc0e70f7a1d7c00c83cf002a02bc3b580530daa407c78780b1053e1fe468f8c1b13362c3a058c7bd0cd6561c8a780b08033039c06580af0ed63c3c3de80530756089c1f280150ebe1c0c3a6840d0cd62b7c00c863502164a3c08184e916a5040e86581032351042e8658f0f13360a84081d18b20be111408c40e780ca02bc3af876b0da61ef407383ed0d522b8c3798f0f132201740ab848702f1039e36686d303ce0d2a057c6cd0da602bc0da81e70519035e61f812509d23a2a057c76b0ebe1aa405787bd070502be369875f0f7a1dac02480af01ae0cb2057c75f00921ef4369876b015e035e06b92e4815f1b4c3af87bd07da2b8c37986a9122e1dac02986cd0daa0124191839103d2191c1008c71015e039c269930081cf098c04e9094815f29d458c9293144e27a45918b3b167a02940728103079205d444b83d280a71b4c36a80490f7a30ac085810d021e1dac02980e7150e2f1419c80d7015d014e087876b0da6042c3de810d07da) (q (ReplayFast.packedGroup 6 0xa600182ba8043000c146401f8b9249d4471400fa226000c0658f21003e437c2748021001e0f9488e8f3f1f8a0fbc141880305120f7c85c820f219a004c014910b0fa2047c123909506b900a606a929f05f2261c84a4021801e017c032801f1e42008407d800500de3f1486f8039222613a488e8bdb10ca224c1f2827721464aec1538cf121d6167401491212cba262c3d6910b1a1e14bc05687031c8500a601c84e917b6219444984308043000c014400f8006003c010802981962cb2010c003001e3c8406581cf203e3f14037804f04ee5704851400f9f8a007c86f8f21222613a414190b9000a44741fb828907be0fbc40190cd001e083c4a68183212a0ad200fcfc51e420fac0018fc503a6043c7e2827721460a240aa8176802352cc047400f9f8a3c8486f800f275e200c430828305120f7c10787cd217243340f281df0026447482789330e061b7c6ab80f90a8e0b748dc95c30b85003e79082ff21bd001606580038022000c00f800506aa52cc205802b008e0eaa002c69b0006101c00780050e8a000c00f8021040e017c014933f00e62c02014c0b517ce000c010801f0f8600a2017c03106bd0046008800f000a000c20387450042000c008840b292a5c0c05a801f08fe2f9c014cc2914aa30ec58080a705aa00ca008c0b50d36000c00f802900222f9c1d5862105361ee4038813f2a12215447085f90042086440c81dd00fe1b2c374853f0e1d0046001801f0756003c00280211d3a40dc8e08002801f003c008402580f62692008c0030cbe00141168035004a00bc2038011000a45cc5af402f8022008401780b5030100d634d801108160eac5b2802f8cbe00141164025816a0094018802500924adc32f8005045a004401096d127d60c3caa58a71054e0f1a012c0110cbe00141168a75004202d401794ff2d722c7c75a934b006a1a6c6fb806f08fe28d40128abc806b00141168021025a11ac1af82b513d629c43df8920805f02d432f8005045a00440178355025a0d7c3df8e1b16ca2dac1d594cb1f4900be05a80210cbe00141168011081e1a6c23f802f0f860e3434c922b00de288c56185f1157a0cb42b6402f8d3611fc05a80210cbe001411682c1002200bc33985df00de288c55b85f1157a2c4c05482ca805f5b440028df706be0f6c51a8e7f0b122d7a014c003000a0084205803501c5004600880051ced004632f800f803e000e002800f005200fc001801122e602d41208021005e2fe41698aee805f0904010806c802300441208021005e02d45f3402f857a30ec6008b0114aa108c61940118022000c1b08671048203b4017817f01fa11fc0c3819300a500be00882412862008402e401180060d84120800f005200fc010868313220044017804b2166016415e8c2f04f230642ec803b2efd012e1208021013100be0088021001e00a4001899109a60904104803f005e18d42d394d901da12f40c9804b15b21bfc0cb91d70a2a044a025c68102163c3402c93bd1fde0a3c8c140118006264426983610ce20904008869b08fe012c2d394d9097a061c0c980530042000c4c884d30096169ca6c84bd03260904582404b800609041b0867100220084025859d0bea452407482bd2166017605a8ad88097536412083610ce2004434d847f009501660f7810a80970084001899109a612f40c9818704822c1402940118bd2158c0404003801e00a401f80210d06407c05a83610ce2000c008804b00b24f54237805d134a019c1aa8ed11b6a3744068842b0a8a046c2a484fd017a0e046868c2e80cf3e94617949b0a2a140460c851308e50166010901f0d06003c014803f06c2000c008804b00b2158c1aa8c191f4a30ba02cc05908fe003c014803f0006483460040598042407c341800f005200fc1b080030022012c05a8058809703ec00287c30ad200d40d389a527aa118c14f86ef0e2e0edca4d8c2e8023000c1b08671004202d40078029007e004480f80050096019c3e18569006a0b840f1914f07da2694b2e801718020c1443b842480cf0d8402e847f043e19c4b3d84790042145c05a800317ce003c54d813f01f20b0461d8c011722180c3dc8a01035a2ed437f92612b76128c3958c3d23ae1fdc9ba8c3680bb02d4001800f00b304fc160805397ce0d840108c3b18022c0452a80330c061ee405284111401012e05a800317ce0d8433882c10b6611f40508569006730ec3ae8a548007003c014803f000a1d141b080f901f6003c014803f000a000c01a8563180d000e0018361004203e407d800f005200fc00880050d3611fc23280b715f20cec09d400386c2003c014803f000a012c00180530042003c014803f06c2012c0018d950c8e03e407d800508ca039c4d28edf006615241cc92510a3613f40b84003800a0d540018fcf054611944d280950065012e010800f005200fc3418005009600d42b18355000630647e780891dbe084c22d404b800a08b40254053888e0eaa025c00f005200fc01082990d0604e41d593d520f100b605180c080530084033804f266a00a434d806f005a0d8445e839903462c4c57c907902463122016c0290042019c0279335061a01bc010907915f100a60108067016a4cd43418005006a52cc014854d06aa19bc1b081a302fe00ec0c88b0519ba036a014c005006a158ca598021266a1a0c7d280290756) (ReplayFast.packedGroup 6 0x4eac03a81e1072a09b40178287082a004c059402f841e0034007803d037a006c01b8023275601d480985c905de00bc4c481e109d20e9c43087cd10be21ac1ca822313220104028805700ca0a0c0398f9d1f720fdc1f483f323a25a3460883ab08b24a5a02bc20f003600f44a6819f07ca207c141950d1f86227c7f1830680a313241af4041801a00f410781bd003600dc01193ab00ea264400781070066001409d8065011d008e011824b013900de006811d037900be10795930251003610788fb006e081401b800f00a200bc020800d18f251b4007870928e20b8c16c80710b8602d413d878c805f01040068c79001e39dc01b88fb041e00bc5b6826f2a6a02d2017c03711f6083c0174041801a31e4a36800f006e51cc3828050806f0034107800f27f20084051400d91f651b410780b906aa0034102946d041e02e41aa800d0f1a003ca398e770dbe355c2658eb30082088401b80fb01f22694037823b04fd010673b820f1aae3acc36f93430f1a003c72b804100ae484464084f7016e45d202bc355041e0d7c171819305b2015c0378a6d013101069a18355041e047c042835f05c6064c16c805714c601bc3288098801b1e3400780490ed6004c006819d016a1394063804122ea058c13b8f408083049c02040b9a8da2db43c68005017a25b405c40bd801e083c15a909504da02d205ccc2b001e2db4a39870b00a102dea9c8fbc816b3ebc1108e7a81675ab47d740a3835e028a006c00d01b502b60fe80ad00f6026409f8a2315de299c58a80b10032155c18c937110b2473c58040ad96020264327800e8007000c0e9404580060112054c0030315028e0018c548137000c07f409980062c4204bc00316f10256001852080a3000c028408f80062872044c00314a5020e00185588103000c9a2407f80062ad203ec00325fd01ee0018fde80f3000c72a4073800625aa038c0030ea9016e001960080b3000ca2e405380065132021c00317ed00960018b96802f4d6c3a280db002e077c02780fb01f2249c073863f0c86141c068401780061d14007835500de010c012822d16f2005c0298a7500924b0a00bc003001e1d140218025045a2de4327835500de4d6c0b2940f20f20164121805b0092005c53a919700ca2b142f880d71c95016e0018a1d00ca2d5a02cc003001e2de432780db0ed62df2029c003001e2de4327874526b6036c0b28355099641e4184956d024a021c2ea876b147100969ad874501b63f6c32381990a8a0092021c20f1fb639da01bc00f1d16395c01b82771cf601047408bdb10d2203c2d8820f11f6425400982b505ca0d72020c58f00060034a5984071d1e0eac02c8c38801b003c0018041000a010c029807100e601e4749805b07563a140dc83f90f52306c744800d07fa3a0a02dc0710082001402180791cae010c749828f00b6550a03cc003089a17841d5407380e252240208073089a11041d590f10006101caa1849b0b3e11942a289a480e701047458043a9a2010a029c05300e34f3c0204053800a5042020c0530082010c1868071075611242198f1d21e653047e08283019a42d2038c05300860104203830c80a7014c746844909e20eaa029c44d08aa0eac7e0931500a60a3c78e404380865222033c28f0011017612d8e4a80b31a1400740539d26115488d404b80062d02023c003004251bc0074043823a2772010c0030092026c0238195291200843b4876300860eac8fd8483212a39dca1296291291008600780490136008427f404380061694203804b0a01008600185a50086012401083292c46115419a85608043547c69383cb0041012e00185a500860654a8f928f1a4e0f2c21784c4808f1dd4acb8049008e23ec19f40479d2639fc1458e56808715c4021819513ba51ac11f4043808e010c9b94047800615c40ca89dd29124ee411f82a72322386c73b80210f820ad42d291fb02360ea41d581372996066c2fb40438ae20e6c282403987ca0d8c00181952912079480f815a801300248708005291203c40078fc713ba00e403780468073522402580fb1e4600248708039000a447c7d2911517b6219444980f1032a262c95d80430075012ea448fc713ba001488f800921c25c640e7800f008f0bc408e8e92808743b403e910c801352cc88f819513ba52247e3800f222a09a463c8e9300860eac203800880870fe40234009a912003c4ee911f222a09a474980431f8e173c0ca80111ae620243e6860b28a64cf416e80fb01f24a3cb1e80090309010e0018c49223e44540ca89dd04d231e402185fd07f20fc45bc83ab28a608b4aa1927f08d2168403c404380063a4c63c8f231f8e00dc0ca911f001e171c02383ab080e306c24d85ff08b206a440387cb10d6335c87c819b21da22c4aa8804320a2077c6ee404780061a1412d8b79039e01bc00ed339003900ee1e1819513ba0bac1bf8526803f0bbc84b801f0c763e74784827720cd007e12c801e806b00ac08e8034803b0a9c00e4035a91200ac114803b006a0d3c265820f0db21b443b587670ec2004c023804b1c0a4e0c98482d113224922025c00300de0adc5888ad71b3201a41d540478b4e1eac11a806f15ae42d47d8800f15fa042a01dc003006a00ec3b387610952409a01dc253296616e201ac017291100ce00185a4805700f401540318cae08e2015c0491849))) (q (ReplayFast.packedGroup 6 0x4dcc7d283a4803f042c1418f10803709f416f4013a1a206cc82240119e3613742d5940f0c56006c88340078022073c00380010026005616780228027073c0098011000e000480f82cf1e1a0a2485394891a6e51f2009c077009e00440e7800700020034016822d000a004c1c681c88027005416790b6802301dc01680130022001c07d80f90462073cb2d804f124e00740ca801f05b600bc06c8032805f343c6d9932d26864e0a00fc231032a0e0416d8c230606042435493428027013c0e78011053a001c6cf80190476269468e80f50255004616081cf000e00040068011005a08b404b800f00320cb4a938855103201dc0d581db0bf200bc00b803106be1d343b58013003d00c600790bd1cfe02ac061402f809e249c07d801913ba00ec651835e800f06940c981cf185600c40eb806b009e00bc01182d9124e00eca56957b029a4d0c00392d0805f00bc0444031800a30ac0d2802d039e01bc017803505b20064a08957b14ea05342d3934300624da201ac1cf058d00be01a82c6802b073c0eb8023011100460088193008a073ca598a4b009e37741d5801505b20aa410340158736073c0278ddd0756042c1698052802300440e78001005e52cc00a806f0be64e0cb5981cf296601bc167802301f6000c29e803a802b52cc037802d007e00bc20383ab039e4cf4a2b804100be08b40fa823d047607cc0e281b1002a010c01180fb124e0e0401d401587360eaca59802d00060054085807d03ae4da2021c1cf059e0002020c00d16c900be01f81cf005a05dc525804f1bba18dc1d5802f039e0004118832c805f013c6ee933d005e14dca56402f801a08c4017403581f630ac16c96d32af64d0c01d402d839e00b401a802300be001403781eb007b03e44c3803d03620474069823b012604aa01bc3732a4e02a201ac1cf1d7e01da016c1cf000a04c40e7805f000a075c0e8904d058200f401694ad039619eca8c824b03d500b607581cf05821fbc0f54025804a020c0074025805a009401a847f1446029402480010132299c5808553065e000201ac07b075500b60168065001a2b1a016c0652da600945118099162a05a4533863316010096012802915a900960128b99039e00da012c025039e17fc016800d164100b63db8b91006a05a451d8a77092200b49228b9b0fc61f7c3f389a711c2210c46682c105b21a3c1c28b830f0e0c943878147170900de6158035804a003c01a864f172100d65cd8b91009229dc0008a3b031a1eec56a82cf06f621643f38491248900bea2b8b64804f01e404a8bf88033003c00680492586025a000c00115de291402180af00322f7c300808b005e2fea00cc0af001a2cfc5228001006a2b9c5f580a7004e2fec00c80b106320d242ab8bc9020202749c34027806a02bc0068b3f15de010401b8ba9058a009a01bc037015e0cf401a8beb15ce24440068b3f008629140008aef0dea008c9cb929101d609340d5804b0bf2075c39392cd0d821f8c3ef8835256a210c43f829526a24f8c9b280dd17122f24207809b038207cc03a404b8086199c4888a452462015c4664041815e00d45f58ae71222010c522804128620eec4f74041806e2bbc5d482c5004500de021803517d62b9c057800d167e29140008aef05820b84013829f07762b7c0358084804f2ea41b28a4500861ecc5f580a70cce24445f882c901ca071c5e480e506ca29145f580a70086199c57392cd11ce1f8c3ef8b8910760db418e81f3004e509a01ac0af001a2cfc0008aef07122fc401a8bfb0032089c058834917522f2416281cd00c100d60008037015e010c5228be70f661244327856b00e500be5f3802d8922023a000ca45000206240574001815e2fe402d804315de17fc0008bed148a02440169327005e2fac9ac88c7119a2384440845f077650c49ef92010dce00d2017c00117da2fe4016932700b6010c57785ff148a024401994150796290c5f386e7175248044128b890eee103c01788e5006b1b1c387402f810e159c3fd87e710fa02fc22b815d09d204ba016c04315de2fe40008bed135a2914048803307ca01045f886e90096116402882d72aaa198c332803511ca22343f3802d17ce1934043849f017e129c0b0802e806b2bbc0218bf900022fb40208bf100b617fc01a405180b617fc46388e10069012e5228beb00e22f9a020cbf9148a010c0198aef0096231c46688e1110201045d48a4328623ffc5f5404b80662fe4577804301224d645f58a4324020bac859403585a63572000cbf900860244577800d0bfe00045f38a45167e02bc01a8087075601647474001809600040028be700862bbc2ff8a890afa2fec32792068097010c57785ff01222f9c0258051151629140478bfa813b021c5f34091808629142488be6811f193c2c340858cce117c8f3923080ef0014037404b801a012c007407592320892039c115119a23dc9b74071819e1fa49ac406980ca026202bc7e7057101464b789690122047412b40418dd60b342ff8712806f0c6400c81ff264900be68b850e80473c347d8828f00123ec41f2800502160034135806f1e1a0a24853800f039e0b1c13b9093216e23ac01180130fde0bec12e906900d218ec05d83aa8047004ca6282b10fde13241ac401b80ee536cbaa864704a24fb2006c03708ee083c006800f007a06f400d80370046) (q (ReplayFast.packedGroup 5 0x4ecc003831900821b04363801f000500263a686c50012020401f4013801a00040148c2b0026006a00ac00d0039004e00282d3001d0006014800d0026006c0008203002a005a000c0010031007e0008020803b000404b401580020cfa009c001030100460008b7c801f0004563400b80022ca2003c001166100160008b7a80072dac000c033000a000c0008065058d000e001800102d2080a001c00104620dfc1be8341280a0b6417182e700be01340ca934303960842000c00700ca000400180150159000e00383e5001e1c0c01f802d006a16fc00182ef007213a41d28865112614c2003c00700ca0042003c0650046001c005805f00c603e40d88049031e003c01f83ab0d0a0264037803d124e08b400e802f0075002e23f80010046001c024802700be101c03180f920fa06c4050811f07ca083c0078035007200b4b8084e90d7e002c06283bd055a005a003c065000e0004009811d001e00fc00f83ab0d0a00ac03f4013800e00041188319001e00fc01b83ab0d0a215404c881900de06ac0184007840608c418c822d027e0bac075800107ca083c20380fb20fa3d9c23f800f002e00dc01a8039005a25f442c84e900aa21a43f380250fba0a140098007259a0232003c007022d01060038832807f001c7e14039800e3ed201ac0071f7d00c600381d8805b001c7754025800e3f0200fc0071f65006e0038fb0802f001c72b4013800e3ee2008c06d0001001e00380130255001e0088013002e52cc0bb8289080e05bc0038068802f00442c7801e8023007c01980170026006c01183e5001a001c007802d2b9a200c0be84cb0022012436f822f1cc5005e009801b00460d5483e800d000e3d9c0d4880d10ce0d540098017005a554c190802505123c7a016c0131e220a2485e402580260c841448f1107ee3c6a00fc9dd0027007c08e8013003e0094016803107ca101ca598007001e42841d5825b062e392a018c0130b1e0092016c00302a900960ca801f0026009408e840707ca52cc003800f2822019c02e83aa804b007c08e801f002600fc1d994c9008e167c2d09339045a0994130901f013e0aac80e401f80260e6c08582fd050652cc003858f080e05bc0344013803e0b04009803307ca00340038195212e200cae6825901c2005a009c033001e0f940068007003e0b04009880305e25734008825909d203847254013803e0474019800f0b96003400382ef03522034433802d003e0d5486e90d910121f34403881107ca3a0412d83ab080243443058703043a01940128bd70466004a00fc033001e0f9400680070046007c141880305e2573412c8e4b1a72050a016c2ef0072) (ReplayFast.packedGroup 1 0x400a800d005230ac00780050bfe000c004801080070054000800d0052003c61580050bfe004c16c800b0dca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36379 : (runProg 6 (evenMask 217) (s36379,get4 s36379 0) p36379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h68 h72 h74 h76 h82 h88 h90 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R Z7248 u82 82),(R u1 Z3 1)⟩,⟨Z1064,(R (R Z4718 u48 48) u112 112),Z7839,Z1064⟩,⟨(R u68 Z1851 68),(R (R (R Z5757 u48 48) u102 102) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6608,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z7424,(R u65 Z239 65)⟩,⟨(R u26 Z1301 26),(R (R Z5134 u48 48) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2031,(R Z6031 u74 74),Z2031,Z2031⟩,⟨Z2859,(R (R Z6949 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z621 15),Z3883,(R (R Z7549 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1481,(R (R (R Z5281 u48 48) u102 102) u112 112),Z1481,Z1481⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6192 u82 82),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3068,(R (R (R Z7054 u24 24) u74 74) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z754 79),Z4458,Z7686,(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z5417,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z6394 u24 24) u88 88) u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7161 u74 74) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,(R (R Z7273 u82 82) u108 108),(R u65 Z27 65)⟩,⟨Z1095,(R Z4777 u72 72),Z1095,Z1095⟩,⟨Z1913,Z5786,Z1913,Z1913⟩,⟨Z2690,(R Z6647 u118 118),Z2690,Z2690⟩⟩,⟨⟨Z300,Z3763,(R (R Z7498 u24 24) u88 88),Z300⟩,⟨Z1363,(R Z5164 u102 102),Z1363,Z1363⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z6083 u108 108),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6978,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z676,Z4122,(R (R (R Z7566 u24 24) u88 88) u118 118),Z676⟩,⟨Z1504,(R (R Z5323 u48 48) u112 112),Z1504,Z1504⟩,⟨(R Z2240 u108 108),(R (R Z6240 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,(R (R (R (R Z7093 u24 24) u74 74) u88 88) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4512,Z7719,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1734,(R Z5599 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2527 113),Z6435,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z7190 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R (R Z7308 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1174,(R (R Z4850 u72 72) u102 102),Z1174,Z1174⟩,⟨Z1934,(R Z5816 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2739 113),(R Z6695 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z3823,(R (R Z7514 u24 24) u88 88),(R (R Z378 u4 4) u24 24)⟩,⟨Z1394,(R Z5199 u102 102),Z1394,Z1394⟩,⟨Z2128,(R Z6126 u74 74),Z2128,Z2128⟩,⟨Z2965,(R Z7007 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z712,Z4190,Z7608,Z712⟩,⟨Z1528,Z5370,Z1528,Z1528⟩,⟨Z2328,(R Z6332 u108 108),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z7112 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z961,(R (R Z4576 u48 48) u112 112),(R Z7749 u108 108),Z961⟩,⟨Z1786,Z5653,Z1786,Z1786⟩,⟨(R u49 Z2543 49),(R Z6515 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3633,Z7350,(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1283 u90 90),(R (R (R Z4899 u48 48) u72 72) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2004,(R (R Z5859 u48 48) u112 112),Z2004,Z2004⟩,⟨Z2806,(R Z6909 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z512,Z3860,(R (R Z7530 u24 24) u88 88),Z512⟩,⟨(R u76 Z1430 76),Z5247,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2147,(R (R Z6152 u74 74) u108 108),Z2147,Z2147⟩,⟨(R Z3015 u90 90),Z7031,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4280 u102 102),Z7645,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5387 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2357,(R (R Z6372 u24 24) u88 88),Z2357,Z2357⟩,⟨Z3210,(R Z7133 u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1005,Z4644,(R Z7774 u118 118),Z1005⟩,⟨Z1815,Z5715,Z1815,Z1815⟩,⟨(R u49 Z2598 49),Z6558,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R Z7228 u82 82),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R Z7252 u82 82) u108 108),(R u1 Z9 1)⟩,⟨Z1072,(R Z4751 u72 72),Z7850,Z1072⟩,⟨(R u68 Z1860 68),(R (R Z5764 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6616,Z2670,Z2670⟩⟩,⟨⟨Z263,Z3699,(R Z7451 u118 118),Z263⟩,⟨(R u26 Z1305 26),Z5143,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2037,Z6044,Z2037,Z2037⟩,⟨(R Z2881 u24 24),(R (R Z6953 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3978 u72 72),(R (R Z7553 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5288 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2191,(R Z6200 u82 82),Z2191,Z2191⟩,⟨Z3087,(R (R (R Z7068 u24 24) u74 74) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z760 15),Z4468,Z7691,(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R (R Z5460 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6402,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z7166 u74 74) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R (R Z7278 u82 82) u108 108),(R u65 Z31 65)⟩,⟨Z1110,(R Z4789 u72 72),Z1110,Z1110⟩,⟨(R Z1920 u102 102),(R (R (R Z5792 u48 48) u102 102) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2694,(R Z6656 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R (R Z7502 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1370,(R (R Z5179 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2096,(R Z6095 u118 118),Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z6987 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z690,Z4138,(R Z7573 u108 108),Z690⟩,⟨Z1509,(R (R Z5348 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2250,Z6255,Z2250,Z2250⟩,⟨(R Z3122 u108 108),(R Z7098 u74 74),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z887,Z4522,(R (R Z7725 u108 108) u118 118),Z887⟩,⟨Z1752,(R (R Z5604 u48 48) u112 112),Z1752,Z1752⟩,⟨(R u113 Z2531 113),(R Z6443 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R Z7195 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3594,(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z113 u4 4)⟩,⟨(R Z1180 u88 88),(R (R Z4859 u72 72) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z1938,(R (R Z5832 u48 48) u112 112),Z1938,Z1938⟩,⟨(R Z2750 u118 118),(R Z6712 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,(R (R Z7518 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1399,Z5205,Z1399,Z1399⟩,⟨Z2135,(R Z6132 u74 74),Z2135,Z2135⟩,⟨(R u26 Z2984 26),Z7012,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z719 u74 74),Z4210,Z7614,(R Z719 u74 74)⟩,⟨Z1535,Z5374,Z1535,Z1535⟩,⟨Z2339,(R (R Z6350 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7118 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z966,(R Z4604 u102 102),Z7753,Z966⟩,⟨Z1791,(R (R Z5659 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u49 Z2547 49),Z6532,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z7215 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z194,Z3641,(R (R Z7399 u24 24) u88 88),Z194⟩,⟨(R u26 Z1289 26),Z5070,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2010,(R (R Z5869 u48 48) u112 112),Z2010,Z2010⟩,⟨(R u63 Z2815 63),(R (R Z6915 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3866,(R (R Z7536 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5259 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2151,(R Z6159 u74 74),Z2151,Z2151⟩,⟨(R u63 Z3024 63),(R Z7036 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4306,(R Z7650 u118 118),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5398,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2367,(R (R Z6378 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3219,(R (R Z7140 u74 74) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z1023,(R (R Z4660 u48 48) u112 112),(R Z7806 u118 118),Z1023⟩,⟨Z1820,(R Z5723 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2623 113),Z6568,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R (R Z7233 u82 82) u108 108),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7256 u82 82),(R u65 Z19 65)⟩,⟨Z1081,(R Z4761 u72 72),Z1081,Z1081⟩,⟨Z1873,Z5773,Z1873,Z1873⟩,⟨Z2678,Z6628,Z2678,Z2678⟩⟩,⟨⟨Z281,Z3726,(R Z7484 u118 118),Z281⟩,⟨(R u26 Z1310 26),(R (R Z5153 u48 48) u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨(R Z2885 u24 24),(R (R (R Z6957 u24 24) u88 88) u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4006 u72 72),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u79 Z648 79)⟩,⟨Z1495,(R (R Z5307 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2215,(R Z6212 u82 82),Z2215,Z2215⟩,⟨Z3094,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z787 79),Z4488,(R Z7700 u108 108),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z6412,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z7171 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R (R Z7284 u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4793 u72 72),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z1926,(R Z5799 u102 102),Z1926,Z1926⟩,⟨Z2698,(R Z6668 u118 118),Z2698,Z2698⟩⟩,⟨⟨(R u79 Z344 79),Z3794,(R (R Z7506 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1381,(R (R Z5189 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2108,(R Z6108 u74 74),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z6994,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z694,Z4166,(R Z7583 u108 108),Z694⟩,⟨(R u26 Z1513 26),(R (R Z5359 u48 48) u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6287 u118 118),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u63 Z3126 63),(R (R Z7102 u74 74) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z925,(R (R Z4539 u48 48) u112 112),Z7733,Z925⟩,⟨(R Z1759 u102 102),(R (R Z5613 u48 48) u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2535 113),Z6460,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3614,(R (R Z7319 u24 24) u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u26 Z1239 26),(R Z4867 u72 72),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z1942,Z5840,Z1942,Z1942⟩,⟨Z2768,(R (R Z6896 u74 74) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z449 65),Z3835,(R (R Z7522 u24 24) u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1407 26),Z5215,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2139,(R Z6139 u74 74),Z2139,Z2139⟩,⟨Z2997,(R Z7017 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4240 u48 48) u112 112),(R Z7626 u108 108),(R Z723 u74 74)⟩,⟨Z1542,(R (R Z5378 u48 48) u112 112),Z1542,Z1542⟩,⟨Z2344,(R (R Z6362 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3197,(R (R Z7123 u74 74) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z972,(R (R (R Z4608 u48 48) u102 102) u112 112),Z7758,Z972⟩,⟨Z1799,(R (R Z5689 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2551 49),Z6540,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,(R Z7219 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3647,(R (R Z7404 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R u26 Z1293 26),Z5077,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2019,(R Z5883 u74 74),Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z6936,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3875,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1464,Z5265,Z1464,Z1464⟩,⟨Z2155,(R Z6166 u74 74),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R (R Z7043 u74 74) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4356 u48 48) u112 112),(R Z7665 u118 118),(R u79 Z746 79)⟩,⟨Z1606,Z5405,Z1606,Z1606⟩,⟨Z2380,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2380,Z2380⟩,⟨Z3226,(R (R Z7147 u74 74) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z1048,(R (R Z4680 u48 48) u112 112),(R (R Z7825 u108 108) u118 118),Z1048⟩,⟨Z1826,(R (R Z5739 u48 48) u112 112),Z1826,Z1826⟩,⟨(R u113 Z2634 113),(R Z6584 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,(R Z7237 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z7264 u82 82),(R u65 Z23 65)⟩,⟨Z1085,(R Z4768 u72 72),Z1085,Z1085⟩,⟨Z1896,Z5780,Z1896,Z1896⟩,⟨Z2684,(R Z6636 u108 108),Z2684,Z2684⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3739,(R (R Z7492 u24 24) u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1341,(R Z5160 u102 102),Z1341,Z1341⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z6068,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6971,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4036 u48 48) u72 72) u112 112),(R (R (R Z7562 u24 24) u88 88) u118 118),(R u79 Z659 79)⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,⟨Z2235,(R Z6223 u82 82),Z2235,Z2235⟩,⟨Z3106,(R (R (R Z7089 u24 24) u74 74) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4500 u48 48) u112 112),Z7711,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5504 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z6428,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z7181 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R (R Z7290 u82 82) u118 118),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z4798 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1930,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1930,Z1930⟩,⟨(R u49 Z2706 49),(R Z6679 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3811,(R (R (R Z7510 u24 24) u88 88) u118 118),(R (R Z374 u4 4) u24 24)⟩,⟨Z1389,Z5195,Z1389,Z1389⟩,⟨Z2115,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2955 113),Z6998,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z705,(R (R Z4176 u48 48) u112 112),Z7596,Z705⟩,⟨(R u26 Z1517 26),Z5366,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2318,Z6302,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7107 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z948,Z4550,Z7742,Z948⟩,⟨(R Z1763 u102 102),(R (R Z5634 u48 48) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2539 113),Z6496,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7336,(R u65 Z129 65)⟩,⟨Z1273,(R (R (R Z4885 u48 48) u72 72) u112 112),Z1273,Z1273⟩,⟨Z1977,(R (R Z5849 u48 48) u112 112),Z1977,Z1977⟩,⟨Z2776,(R Z6905 u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u26 Z469 26),Z3847,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u26 Z469 26)⟩,⟨(R u76 Z1426 76),(R Z5238 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2143,(R Z6147 u74 74),Z2143,Z2143⟩,⟨Z3008,Z7021,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z730 15),Z4262,Z7640,(R u15 Z730 15)⟩,⟨(R Z1549 u90 90),(R Z5382 u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2353,(R (R Z6367 u24 24) u88 88),Z2353,Z2353⟩,⟨Z3201,(R Z7129 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R (R Z991 u4 4) u24 24),(R Z4620 u102 102),Z7763,(R (R Z991 u4 4) u24 24)⟩,⟨Z1810,(R Z5708 u102 102),Z1810,Z1810⟩,⟨(R (R Z2593 u82 82) u118 118),Z6548,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3372,(R Z7223 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3665,(R (R (R Z7409 u24 24) u88 88) u118 118),(R u65 Z232 65)⟩,⟨(R u26 Z1297 26),(R (R Z5123 u48 48) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2027,Z5922,Z2027,Z2027⟩,⟨(R u127 Z2849 127),Z6942,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3879,(R (R Z7545 u24 24) u88 88),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1471,(R (R Z5273 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2170,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2170,Z2170⟩,⟨(R u127 Z3057 127),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4434 u102 102),Z7677,(R u79 Z750 79)⟩,⟨(R Z1630 u24 24),(R (R Z5412 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6389 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),(R Z7155 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z1057,(R (R Z4710 u48 48) u112 112),(R Z7832 u118 118),Z1057⟩,⟨Z1835,(R (R Z5748 u48 48) u112 112),Z1835,Z1835⟩,⟨Z2647,Z6600,Z2647,Z2647⟩,⟨Z3455,(R (R Z7243 u82 82) u108 108),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R Z7249 u82 82),(R u1 Z4 1)⟩,⟨Z1069,(R (R Z4720 u48 48) u112 112),(R (R Z7844 u108 108) u118 118),Z1069⟩,⟨(R u68 Z1854 68),(R Z5758 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,(R Z6611 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z247,Z3690,Z7426,Z247⟩,⟨(R u26 Z1302 26),Z5138,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2033,(R Z6032 u74 74),Z2033,Z2033⟩,⟨Z2860,(R (R Z6950 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z622 15),Z3885,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u15 Z622 15)⟩,⟨Z1482,(R Z5282 u102 102),Z1482,Z1482⟩,⟨(R Z2187 u74 74),(R Z6194 u82 82),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3071,(R Z7058 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z755 79),Z4462,(R Z7687 u118 118),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),(R (R Z5439 u48 48) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2401,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R (R Z7163 u74 74) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R Z7275 u82 82),(R u65 Z28 65)⟩,⟨Z1096,(R (R (R Z4780 u48 48) u72 72) u112 112),Z1096,Z1096⟩,⟨Z1917,Z5787,Z1917,Z1917⟩,⟨Z2691,(R Z6648 u118 118),Z2691,Z2691⟩⟩,⟨⟨(R u15 Z305 15),Z3765,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u15 Z305 15)⟩,⟨Z1364,(R (R Z5168 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2083,(R Z6084 u108 108),Z2083,Z2083⟩,⟨Z2912,Z6979,Z2912,Z2912⟩⟩,⟨⟨Z682,Z4124,Z7567,Z682⟩,⟨(R u26 Z1505 26),Z5341,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R Z3118 u108 108),(R (R (R Z7094 u24 24) u74 74) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4514,Z7722,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1735,Z5600,Z1735,Z1735⟩,⟨(R u113 Z2528 113),Z6438,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z7191 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7309 u24 24) u88 88),Z88⟩,⟨(R Z1176 u88 88),(R Z4851 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z1935,(R (R Z5819 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u113 Z2743 113),Z6700,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z3826,(R (R Z7515 u24 24) u88 88),(R (R Z379 u4 4) u24 24)⟩,⟨(R u26 Z1395 26),Z5200,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2130,(R Z6127 u74 74),Z2130,Z2130⟩,⟨Z2977,Z7009,Z2977,Z2977⟩⟩,⟨⟨Z713,Z4202,Z7611,Z713⟩,⟨Z1529,Z5371,Z1529,Z1529⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z7115 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z962,(R Z4592 u102 102),Z7750,Z962⟩,⟨Z1787,(R Z5654 u102 102),Z1787,Z1787⟩,⟨(R u49 Z2544 49),(R Z6516 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3635,Z7352,(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1285 u90 90),(R (R (R Z4900 u48 48) u72 72) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2006,(R (R Z5863 u48 48) u112 112),Z2006,Z2006⟩,⟨(R u63 Z2808 63),(R Z6910 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3861,(R (R Z7532 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u76 Z1437 76),Z5251,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2148,(R Z6154 u74 74),Z2148,Z2148⟩,⟨(R Z3016 u90 90),(R Z7032 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4298 u48 48) u112 112),Z7646,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5389 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,(R (R Z6374 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3213,(R Z7134 u74 74),Z3213,Z3213⟩⟩,⟨⟨(R u68 Z1006 68),Z4648,Z7799,(R u68 Z1006 68)⟩,⟨Z1817,Z5716,Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z7229 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7253 u82 82),(R u1 Z12 1)⟩,⟨Z1074,(R Z4756 u72 72),Z1074,Z1074⟩,⟨(R u68 Z1863 68),Z5768,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2671,Z6619,Z2671,Z2671⟩⟩,⟨⟨Z267,Z3703,(R Z7459 u118 118),Z267⟩,⟨(R u26 Z1306 26),(R (R Z5144 u48 48) u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2040,(R (R Z6046 u24 24) u88 88),Z2040,Z2040⟩,⟨(R Z2882 u24 24),(R (R (R Z6954 u24 24) u88 88) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z645 79),(R Z3982 u72 72),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5294 u48 48) u112 112),Z1492,Z1492⟩,⟨Z2197,(R Z6203 u82 82),Z2197,Z2197⟩,⟨Z3091,(R (R (R Z7082 u24 24) u74 74) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z761 15),Z4470,(R Z7692 u108 108),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5461,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6406,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7167 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7281 u82 82) u118 118),(R u65 Z32 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z4790 u72 72) u102 102),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z1922 u102 102),(R Z5793 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2695,Z6659,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R (R Z7503 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1371,(R (R Z5183 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2104,(R Z6096 u118 118),Z2104,Z2104⟩,⟨Z2935,Z6991,Z2935,Z2935⟩⟩,⟨⟨Z691,Z4140,(R Z7576 u118 118),Z691⟩,⟨Z1510,Z5350,Z1510,Z1510⟩,⟨Z2256,Z6260,Z2256,Z2256⟩,⟨(R Z3123 u108 108),(R Z7099 u74 74),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z917,Z4534,(R Z7726 u108 108),Z917⟩,⟨Z1753,Z5605,Z1753,Z1753⟩,⟨(R u113 Z2532 113),(R Z6444 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3262 127),(R (R Z7197 u82 82) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R (R Z7316 u24 24) u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1181,(R Z4861 u72 72),Z1181,Z1181⟩,⟨Z1939,(R (R Z5833 u48 48) u112 112),Z1939,Z1939⟩,⟨Z2755,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R (R Z7519 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1401,Z5206,Z1401,Z1401⟩,⟨Z2136,(R Z6135 u74 74),Z2136,Z2136⟩,⟨Z2986,Z7013,Z2986,Z2986⟩⟩,⟨⟨(R Z720 u74 74),Z4214,Z7615,(R Z720 u74 74)⟩,⟨Z1536,Z5375,Z1536,Z1536⟩,⟨Z2341,(R (R Z6352 u24 24) u88 88),Z2341,Z2341⟩,⟨Z3175,(R Z7119 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z967,(R (R (R Z4605 u48 48) u102 102) u112 112),(R Z7754 u108 108),Z967⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R u49 Z2548 49),Z6535,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z7216 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3642,(R (R Z7400 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R u26 Z1290 26),Z5071,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2013,(R (R Z5870 u48 48) u112 112),Z2013,Z2013⟩,⟨(R u63 Z2826 63),(R (R Z6918 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3868,(R (R (R Z7537 u24 24) u88 88) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1442 u90 90),Z5261,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2152,(R (R Z6162 u74 74) u118 118),Z2152,Z2152⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4310,Z7651,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5399 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2368,(R (R Z6380 u24 24) u88 88),Z2368,Z2368⟩,⟨Z3222,(R Z7142 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z1025,Z4668,(R Z7808 u108 108),Z1025⟩,⟨Z1821,(R (R Z5728 u48 48) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2624 113),Z6571,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R Z7234 u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7260 u82 82) u108 108),(R u65 Z20 65)⟩,⟨Z1082,(R (R (R Z4764 u48 48) u72 72) u112 112),Z1082,Z1082⟩,⟨Z1892,(R (R Z5775 u48 48) u112 112),Z1892,Z1892⟩,⟨Z2679,Z6631,Z2679,Z2679⟩⟩,⟨⟨Z290,Z3729,(R (R Z7489 u24 24) u88 88),Z290⟩,⟨(R u26 Z1311 26),Z5156,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2049,Z6052,Z2049,Z2049⟩,⟨Z2891,(R (R Z6958 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z656 79),(R Z4010 u72 72),(R (R (R (R Z7559 u24 24) u88 88) u108 108) u118 118),(R u79 Z656 79)⟩,⟨Z1496,(R (R Z5308 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2229,(R (R Z6216 u82 82) u108 108),Z2229,Z2229⟩,⟨Z3096,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4492,Z7702,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5484 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z6416,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u1 Z41 1)⟩,⟨Z1129,(R Z4794 u72 72),Z1129,Z1129⟩,⟨Z1927,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1927,Z1927⟩,⟨Z2699,Z6672,Z2699,Z2699⟩⟩,⟨⟨(R u79 Z346 79),Z3795,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u79 Z346 79)⟩,⟨Z1382,Z5190,Z1382,Z1382⟩,⟨Z2110,(R Z6110 u74 74),Z2110,Z2110⟩,⟨(R u113 Z2947 113),Z6995,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z695,Z4168,Z7585,Z695⟩,⟨Z1514,Z5362,Z1514,Z1514⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z7103 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z940,(R (R Z4540 u48 48) u112 112),Z7737,Z940⟩,⟨(R Z1760 u102 102),Z5615,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2536 113),(R Z6476 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7331,(R u65 Z126 65)⟩,⟨(R u26 Z1241 26),(R (R Z4869 u72 72) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z1943,(R (R Z5843 u48 48) u112 112),Z1943,Z1943⟩,⟨Z2769,(R Z6898 u74 74),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z450 65),Z3837,(R (R Z7523 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1409 26),Z5217,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2140,(R Z6140 u74 74),Z2140,Z2140⟩,⟨Z3002,Z7018,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z726 15),Z4242,Z7629,(R u15 Z726 15)⟩,⟨Z1546,Z5379,Z1546,Z1546⟩,⟨Z2345,(R (R Z6363 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3198,(R Z7125 u74 74),Z3198,Z3198⟩⟩,⟨⟨Z974,(R Z4612 u102 102),(R Z7759 u108 108),Z974⟩,⟨Z1800,(R (R Z5694 u48 48) u112 112),Z1800,Z1800⟩,⟨(R u113 Z2569 113),Z6543,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z7220 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3649,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u65 Z225 65)⟩,⟨(R u26 Z1294 26),Z5078,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2022,Z5903,Z2022,Z2022⟩,⟨(R u127 Z2841 127),Z6937,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3876,(R (R Z7542 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1465,Z5266,Z1465,Z1465⟩,⟨Z2156,(R Z6168 u74 74),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R (R Z7044 u74 74) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4424,Z7670,(R u79 Z747 79)⟩,⟨(R Z1627 u24 24),Z5406,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2381,(R (R Z6386 u24 24) u88 88),Z2381,Z2381⟩,⟨(R Z3227 u118 118),(R Z7148 u74 74),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z1051,Z4692,Z7827,Z1051⟩,⟨Z1829,(R (R Z5743 u48 48) u112 112),Z1829,Z1829⟩,⟨(R u113 Z2635 113),Z6591,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,(R Z7238 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3514,(R Z7265 u82 82),(R u65 Z24 65)⟩,⟨Z1086,(R Z4773 u72 72),Z1086,Z1086⟩,⟨Z1897,(R (R Z5783 u48 48) u112 112),Z1897,Z1897⟩,⟨Z2685,Z6639,Z2685,Z2685⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3741,(R (R Z7494 u24 24) u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1343,(R (R (R Z5161 u48 48) u102 102) u112 112),Z1343,Z1343⟩,⟨(R (R Z2079 u72 72) u102 102),Z6072,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6972,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4038 u72 72),(R (R Z7563 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u26 Z1501 26),Z5317,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2236 u108 108),(R (R Z6228 u82 82) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4504,(R Z7713 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R (R Z5505 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6431 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7187 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7291 u82 82),(R u1 Z45 1)⟩,⟨Z1167,(R (R (R Z4809 u48 48) u72 72) u112 112),Z1167,Z1167⟩,⟨Z1931,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1931,Z1931⟩,⟨(R u49 Z2707 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3813,(R (R Z7511 u24 24) u88 88),(R Z375 u4 4)⟩,⟨Z1390,Z5196,Z1390,Z1390⟩,⟨Z2116,(R Z6118 u74 74),Z2116,Z2116⟩,⟨(R u113 Z2956 113),(R Z6999 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z706,Z4180,Z7598,Z706⟩,⟨(R u26 Z1518 26),Z5367,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2319,Z6311,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z7108 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z949,(R (R Z4573 u48 48) u112 112),(R Z7743 u108 108),Z949⟩,⟨Z1765,(R (R Z5639 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2540 113),Z6500,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7341 u118 118),(R u65 Z130 65)⟩,⟨Z1277,(R (R (R Z4890 u48 48) u72 72) u112 112),Z1277,Z1277⟩,⟨Z1978,(R (R Z5853 u48 48) u112 112),Z1978,Z1978⟩,⟨Z2777,(R Z6906 u82 82),Z2777,Z2777⟩⟩,⟨⟨(R u26 Z476 26),Z3854,(R (R Z7527 u24 24) u88 88),(R u26 Z476 26)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨Z2144,(R Z6148 u74 74),Z2144,Z2144⟩,⟨Z3012,(R Z7025 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z731 15),Z4264,(R Z7641 u118 118),(R u15 Z731 15)⟩,⟨Z1550,(R Z5383 u102 102),Z1550,Z1550⟩,⟨Z2354,(R (R Z6368 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3202,(R Z7130 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z4628,(R Z7764 u118 118),(R (R Z995 u4 4) u24 24)⟩,⟨Z1812,Z5709,Z1812,Z1812⟩,⟨Z2594,(R Z6551 u108 108),Z2594,Z2594⟩,⟨Z3378,(R Z7224 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3668,(R (R Z7410 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R u26 Z1298 26),Z5127,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2028,Z5943,Z2028,Z2028⟩,⟨(R u127 Z2850 127),(R (R Z6946 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z3880,(R (R Z7546 u24 24) u88 88),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1478,Z5274,Z1478,Z1478⟩,⟨Z2179,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2179,Z2179⟩,⟨(R u127 Z3061 127),(R (R Z7050 u74 74) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4436 u102 102),(R Z7683 u118 118),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),(R (R Z5413 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6390 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3233 63),(R Z7157 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z1058,(R (R Z4712 u48 48) u112 112),(R Z7833 u108 108),Z1058⟩,⟨Z1845,(R (R Z5749 u48 48) u112 112),Z1845,Z1845⟩,⟨Z2656,Z6603,Z2656,Z2656⟩,⟨Z3456,(R Z7245 u82 82),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7250 u82 82),(R u1 Z5 1)⟩,⟨Z1070,Z4728,(R Z7845 u108 108),Z1070⟩,⟨Z1856,(R Z5759 u102 102),Z1856,Z1856⟩,⟨Z2668,(R Z6612 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z261,Z3691,Z7430,Z261⟩,⟨(R u26 Z1303 26),(R Z5139 u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2034,(R Z6035 u82 82),Z2034,Z2034⟩,⟨Z2871,(R (R Z6951 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z630 15),Z3886,(R (R Z7551 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1483,(R Z5283 u102 102),Z1483,Z1483⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6195 u82 82),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3085,(R Z7061 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z757 79),Z4464,Z7688,(R u79 Z757 79)⟩,⟨Z1655,(R (R Z5450 u48 48) u112 112),Z1655,Z1655⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6398 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7164 u74 74) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R (R Z7276 u82 82) u118 118),(R u65 Z29 65)⟩,⟨(R Z1100 u24 24),(R Z4787 u72 72),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z1918 u102 102),Z5788,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2692,Z6652,Z2692,Z2692⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R (R Z7500 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1366,(R (R Z5174 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2084,Z6087,Z2084,Z2084⟩,⟨(R u49 Z2917 49),(R Z6980 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z688,Z4126,Z7570,Z688⟩,⟨(R u26 Z1506 26),(R Z5343 u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2244,Z6248,Z2244,Z2244⟩,⟨(R Z3120 u108 108),(R Z7096 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4518 u102 102),(R Z7723 u108 108),(R u26 Z875 26)⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u113 Z2529 113),Z6439,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R Z7192 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R (R Z7310 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z4855 u48 48) u72 72) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1936,(R (R Z5824 u48 48) u112 112),Z1936,Z1936⟩,⟨(R u113 Z2744 113),(R Z6703 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3827,(R (R Z7516 u24 24) u88 88),Z406⟩,⟨(R u26 Z1396 26),Z5201,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2133,(R Z6128 u74 74),Z2133,Z2133⟩,⟨(R u26 Z2978 26),Z7010,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z717,Z4206,Z7612,Z717⟩,⟨Z1530,Z5372,Z1530,Z1530⟩,⟨Z2330,(R Z6343 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z7116 u74 74) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z964,(R Z4598 u102 102),Z7751,Z964⟩,⟨Z1788,Z5656,Z1788,Z1788⟩,⟨(R u49 Z2545 49),Z6519,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3637,Z7380,(R u76 (R u68 Z187 68) 76)⟩,⟨(R Z1286 u90 90),(R Z5064 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2007,(R (R Z5864 u48 48) u112 112),Z2007,Z2007⟩,⟨(R u63 Z2811 63),(R (R Z6912 u82 82) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3863,(R (R Z7533 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1438,(R (R Z5254 u48 48) u112 112),Z1438,Z1438⟩,⟨Z2149,(R Z6155 u74 74),Z2149,Z2149⟩,⟨(R Z3017 u90 90),(R Z7034 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4299 u48 48) u112 112),Z7648,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5393 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2365,(R (R Z6375 u24 24) u88 88),Z2365,Z2365⟩,⟨Z3215,(R (R Z7135 u74 74) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u68 Z1016 68),Z4656,Z7800,(R u68 Z1016 68)⟩,⟨Z1818,(R Z5717 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2621 113),(R Z6563 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7230 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7254 u82 82),(R u1 Z15 1)⟩,⟨Z1075,(R Z4757 u72 72),Z1075,Z1075⟩,⟨(R Z1865 u108 108),(R (R Z5770 u48 48) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2672,(R Z6623 u118 118),Z2672,Z2672⟩⟩,⟨⟨Z270,Z3722,(R Z7472 u118 118),Z270⟩,⟨(R u26 Z1307 26),Z5147,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2042,(R (R Z6047 u24 24) u88 88),Z2042,Z2042⟩,⟨(R Z2883 u24 24),(R (R Z6955 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3998 u72 72),(R (R Z7556 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1493,Z5295,Z1493,Z1493⟩,⟨Z2212,(R Z6204 u82 82),Z2212,Z2212⟩,⟨Z3092,(R (R (R Z7083 u24 24) u74 74) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z766 15),(R Z4478 u102 102),Z7694,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5469 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6408,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7168 u74 74) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R Z7282 u82 82),(R u65 Z34 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z4791 u72 72),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z1923,(R Z5797 u102 102),Z1923,Z1923⟩,⟨Z2696,Z6660,Z2696,Z2696⟩⟩,⟨⟨(R u79 Z341 79),Z3774,(R (R Z7504 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5187 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2105,Z6100,Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z6992,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z692,Z4142,Z7578,Z692⟩,⟨(R u26 Z1511 26),Z5352,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6275 u108 108),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3124,(R Z7100 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z922,(R (R Z4537 u48 48) u112 112),Z7731,Z922⟩,⟨Z1754,Z5606,Z1754,Z1754⟩,⟨(R u113 Z2533 113),Z6446,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),(R Z7198 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R (R Z7317 u24 24) u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1235,(R (R (R Z4864 u48 48) u72 72) u112 112),Z1235,Z1235⟩,⟨Z1940,(R (R Z5834 u48 48) u112 112),Z1940,Z1940⟩,⟨Z2765,(R Z6891 u74 74),Z2765,Z2765⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u65 Z446 65)⟩,⟨Z1403,Z5207,Z1403,Z1403⟩,⟨Z2137,(R Z6136 u74 74),Z2137,Z2137⟩,⟨Z2992,(R Z7014 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z721,(R Z4218 u102 102),Z7617,Z721⟩,⟨Z1540,Z5376,Z1540,Z1540⟩,⟨Z2342,(R (R Z6358 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3177,(R Z7121 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z969,(R (R (R Z4606 u48 48) u102 102) u112 112),Z7755,Z969⟩,⟨Z1797,(R (R Z5668 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u49 Z2549 49),Z6536,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z7217 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3644,(R (R Z7401 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R u26 Z1291 26),Z5072,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2015,(R (R Z5871 u48 48) u112 112),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6920,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3873,(R (R Z7538 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,Z5263,Z1447,Z1447⟩,⟨Z2153,(R (R Z6163 u74 74) u118 118),Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R Z7040 u74 74) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4312,Z7660,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5401,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2370 u48 48),(R (R (R Z6382 u24 24) u88 88) u108 108),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R Z3224 u118 118),(R Z7144 u74 74),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z1037,Z4672,(R (R Z7810 u108 108) u118 118),Z1037⟩,⟨Z1823,(R (R Z5734 u48 48) u112 112),Z1823,Z1823⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R Z7235 u82 82),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R Z7262 u82 82),(R u65 Z21 65)⟩,⟨Z1083,(R Z4765 u72 72),Z1083,Z1083⟩,⟨Z1893,Z5777,Z1893,Z1893⟩,⟨Z2680,Z6632,Z2680,Z2680⟩⟩,⟨⟨(R Z294 u72 72),Z3733,(R (R Z7490 u24 24) u88 88),(R Z294 u72 72)⟩,⟨(R u26 Z1313 26),(R Z5157 u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2051 u48 48),Z6063,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2902,Z6959,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z657 79),(R Z4026 u72 72),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u79 Z657 79)⟩,⟨Z1497,(R (R Z5309 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2230,(R Z6220 u82 82),Z2230,Z2230⟩,⟨Z3099,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z811,Z4496,Z7704,Z811⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5490 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z6418,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R Z7175 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R (R Z7286 u82 82) u108 108),(R u1 Z42 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z4795 u48 48) u72 72) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1928,(R Z5805 u102 102),Z1928,Z1928⟩,⟨Z2700,(R Z6675 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R Z349 u72 72),Z3797,(R (R Z7508 u24 24) u88 88),(R Z349 u72 72)⟩,⟨Z1383,Z5191,Z1383,Z1383⟩,⟨Z2112,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R Z6996 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z696,(R (R Z4174 u48 48) u112 112),Z7587,Z696⟩,⟨Z1515,Z5363,Z1515,Z1515⟩,⟨Z2300,(R (R Z6294 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7104 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z941,Z4542,(R Z7739 u118 118),Z941⟩,⟨(R Z1761 u102 102),(R (R (R Z5621 u48 48) u102 102) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2537 113),(R Z6486 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7332,(R u65 Z127 65)⟩,⟨(R u26 Z1242 26),(R (R (R (R Z4872 u48 48) u72 72) u102 102) u112 112),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z1944,(R (R Z5847 u48 48) u112 112),Z1944,Z1944⟩,⟨Z2773,(R (R Z6899 u74 74) u118 118),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),Z3841,(R (R Z7524 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1412,(R (R Z5218 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2141,(R Z6143 u74 74),Z2141,Z2141⟩,⟨Z3003,Z7019,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z727 15),Z4250,Z7631,(R u15 Z727 15)⟩,⟨(R Z1547 u90 90),Z5380,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2347,(R (R Z6364 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3199,(R Z7127 u74 74),Z3199,Z3199⟩⟩,⟨⟨Z979,(R Z4616 u102 102),(R (R Z7761 u108 108) u118 118),Z979⟩,⟨Z1808,(R (R Z5698 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2570 113),Z6544,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R Z7221 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3661,(R (R Z7407 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R u26 Z1295 26),(R (R Z5084 u48 48) u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2024,Z5911,Z2024,Z2024⟩,⟨(R u127 Z2846 127),Z6939,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3877,(R (R Z7543 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1469,(R Z5268 u102 102),Z1469,Z1469⟩,⟨Z2167,(R Z6172 u82 82),Z2167,Z2167⟩,⟨(R u127 Z3051 127),(R (R Z7046 u74 74) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4426,(R Z7671 u118 118),(R u79 Z748 79)⟩,⟨(R Z1628 u24 24),Z5407,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2384,(R (R Z6387 u24 24) u88 88),Z2384,Z2384⟩,⟨(R Z3228 u118 118),(R (R Z7150 u74 74) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z1052,(R (R Z4694 u48 48) u112 112),(R Z7828 u118 118),Z1052⟩,⟨Z1830,Z5746,Z1830,Z1830⟩,⟨(R u113 Z2636 113),(R Z6595 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z7239 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7268 u82 82),(R u65 Z25 65)⟩,⟨Z1093,(R Z4774 u72 72),Z1093,Z1093⟩,⟨Z1911,(R (R Z5784 u48 48) u112 112),Z1911,Z1911⟩,⟨Z2686,Z6640,Z2686,Z2686⟩⟩,⟨⟨(R Z298 u102 102),Z3746,(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z298 u102 102)⟩,⟨Z1355,(R Z5162 u102 102),Z1355,Z1355⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6076,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6974,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z669,(R Z4042 u72 72),(R (R (R Z7564 u24 24) u88 88) u118 118),Z669⟩,⟨Z1502,(R Z5318 u102 102),Z1502,Z1502⟩,⟨(R Z2237 u108 108),(R Z6232 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4508,Z7717,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1723,(R Z5589 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2525 113),(R Z6432 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3577,(R (R Z7293 u24 24) u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1168,(R Z4838 u72 72),Z1168,Z1168⟩,⟨Z1932,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1932,Z1932⟩,⟨(R u49 Z2719 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z3814,(R (R Z7512 u24 24) u88 88),(R (R Z376 u4 4) u24 24)⟩,⟨Z1392,Z5197,Z1392,Z1392⟩,⟨Z2119,(R Z6120 u74 74),Z2119,Z2119⟩,⟨(R u113 Z2958 113),Z7000,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z707,Z4186,Z7604,Z707⟩,⟨(R u26 Z1519 26),Z5368,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z7110 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z950,(R (R Z4574 u48 48) u112 112),(R Z7746 u118 118),Z950⟩,⟨Z1770,(R (R Z5643 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2541,Z6504,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3620,Z7343,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1280,(R (R (R Z4894 u48 48) u72 72) u112 112),Z1280,Z1280⟩,⟨Z2001,(R (R Z5857 u48 48) u112 112),Z2001,Z2001⟩,⟨Z2778,(R Z6907 u82 82),Z2778,Z2778⟩⟩,⟨⟨(R u26 Z478 26),Z3858,(R (R Z7528 u24 24) u88 88),(R u26 Z478 26)⟩,⟨(R u76 Z1428 76),(R (R Z5243 u48 48) u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2145,(R (R Z6150 u74 74) u108 108),Z2145,Z2145⟩,⟨(R Z3013 u90 90),(R Z7027 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z732 15),Z4266,Z7642,(R u15 Z732 15)⟩,⟨(R Z1551 u90 90),(R Z5385 u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2355,(R (R Z6370 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3203,(R Z7131 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R (R Z4634 u48 48) u112 112),(R Z7766 u118 118),(R (R Z996 u4 4) u24 24)⟩,⟨Z1813,Z5710,Z1813,Z1813⟩,⟨(R u49 Z2595 49),(R Z6552 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z7226 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3677,Z7416,(R u65 Z237 65)⟩,⟨(R u26 Z1299 26),(R Z5129 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2029,(R Z5947 u118 118),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R (R Z6947 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3881,(R (R (R Z7547 u24 24) u88 88) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1479,Z5275,Z1479,Z1479⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4454 u48 48) u112 112),Z7684,(R u79 Z752 79)⟩,⟨Z1644,(R (R Z5414 u48 48) u112 112),Z1644,Z1644⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6391 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3234 63),(R (R Z7158 u74 74) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z1059,(R (R Z4714 u48 48) u112 112),(R (R Z7835 u108 108) u118 118),Z1059⟩,⟨(R u68 Z1848 68),(R Z5754 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2664,Z6604,Z2664,Z2664⟩,⟨Z3458,(R (R Z7246 u82 82) u118 118),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7251 u82 82),(R u1 Z8 1)⟩,⟨Z1071,Z4732,(R Z7849 u118 118),Z1071⟩,⟨(R u68 Z1857 68),(R Z5760 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,Z6615,Z2669,Z2669⟩⟩,⟨⟨Z262,Z3697,(R Z7432 u118 118),Z262⟩,⟨(R u26 Z1304 26),Z5141,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2036,(R Z6036 u82 82),Z2036,Z2036⟩,⟨Z2880,(R (R Z6952 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z3959 u48 48) u112 112),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u15 Z632 15)⟩,⟨Z1490,(R Z5284 u102 102),Z1490,Z1490⟩,⟨Z2189,(R Z6196 u82 82),Z2189,Z2189⟩,⟨Z3086,(R (R Z7066 u74 74) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z758,Z4466,Z7690,Z758⟩,⟨(R Z1656 u88 88),Z5454,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6399 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7277 u82 82),(R u65 Z30 65)⟩,⟨(R Z1102 u24 24),(R Z4788 u72 72),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z1919 u102 102),(R Z5791 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2693,(R Z6655 u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R (R Z7501 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨Z2086,Z6091,Z2086,Z2086⟩,⟨(R u49 Z2920 49),Z6981,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z689,Z4128,Z7571,Z689⟩,⟨(R u26 Z1507 26),Z5345,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2245,Z6252,Z2245,Z2245⟩,⟨(R Z3121 u108 108),(R Z7097 u74 74),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u26 Z879 26),(R Z4520 u102 102),(R Z7724 u108 108),(R u26 Z879 26)⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,⟨(R u113 Z2530 113),(R Z6442 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z7193 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R (R Z7313 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),(R Z4858 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z1937,(R (R Z5828 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u113 Z2745 113),Z6706,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3828,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u1 Z414 1)⟩,⟨(R u26 Z1398 26),(R (R Z5204 u48 48) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2134,(R Z6131 u74 74),Z2134,Z2134⟩,⟨(R u26 Z2981 26),(R Z7011 u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z718 u74 74),Z4208,(R Z7613 u108 108),(R Z718 u74 74)⟩,⟨Z1534,(R Z5373 u102 102),Z1534,Z1534⟩,⟨Z2338,(R Z6344 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R Z7117 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z965,(R Z4602 u102 102),(R Z7752 u118 118),Z965⟩,⟨Z1789,Z5658,Z1789,Z1789⟩,⟨(R u49 Z2546 49),(R Z6527 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3639,(R (R Z7398 u24 24) u88 88),(R (R u68 Z190 68) u72 72)⟩,⟨Z1287,(R (R Z5069 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2009,(R (R Z5865 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u63 Z2814 63),(R Z6913 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3864,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5258,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2150,(R Z6158 u74 74),Z2150,Z2150⟩,⟨Z3018,Z7035,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4300 u48 48) u112 112),Z7649,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5397,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2366,(R (R Z6376 u24 24) u88 88),Z2366,Z2366⟩,⟨Z3216,(R Z7136 u74 74),Z3216,Z3216⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z4658 u48 48) u112 112),(R Z7801 u118 118),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1819,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1819,Z1819⟩,⟨(R u113 Z2622 113),(R Z6564 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z7231 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R (R Z7255 u82 82) u118 118),(R u1 Z18 1)⟩,⟨Z1076,(R Z4758 u72 72),Z1076,Z1076⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨Z2673,(R Z6624 u118 118),Z2673,Z2673⟩⟩,⟨⟨Z272,Z3725,(R (R Z7481 u108 108) u118 118),Z272⟩,⟨(R u26 Z1308 26),(R Z5148 u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2043,(R (R Z6048 u24 24) u88 88),Z2043,Z2043⟩,⟨(R Z2884 u24 24),(R (R Z6956 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4002 u72 72),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u79 Z647 79)⟩,⟨Z1494,(R (R Z5299 u48 48) u112 112),Z1494,Z1494⟩,⟨Z2214,(R Z6208 u82 82),Z2214,Z2214⟩,⟨Z3093,(R (R (R Z7084 u24 24) u74 74) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4484,Z7696,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6411,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7170 u74 74) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R (R Z7283 u82 82) u108 108),Z35⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z4792 u72 72),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z1925,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1925,Z1925⟩,⟨Z2697,(R Z6667 u118 118),Z2697,Z2697⟩⟩,⟨⟨(R u79 Z343 79),Z3793,(R (R Z7505 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1376,(R (R Z5188 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2107,(R (R Z6104 u74 74) u82 82),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6993,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z693,Z4146,Z7581,Z693⟩,⟨(R u26 Z1512 26),Z5356,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2266 u12 12),Z6279,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3125 63),(R Z7101 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z924,(R (R Z4538 u48 48) u112 112),(R Z7732 u118 118),Z924⟩,⟨Z1758,Z5610,Z1758,Z1758⟩,⟨(R u113 Z2534 113),Z6448,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R (R (R Z7318 u24 24) u88 88) u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u26 Z1236 26),(R Z4866 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z1941,(R (R Z5839 u48 48) u112 112),Z1941,Z1941⟩,⟨Z2767,(R Z6893 u74 74),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R (R Z7521 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1405 26),Z5211,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2138,(R Z6138 u74 74),Z2138,Z2138⟩,⟨Z2994,Z7015,Z2994,Z2994⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4238 u48 48) u112 112),Z7622,(R Z722 u74 74)⟩,⟨Z1541,Z5377,Z1541,Z1541⟩,⟨Z2343,(R (R Z6360 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3194,(R Z7122 u74 74),Z3194,Z3194⟩⟩,⟨⟨Z970,(R (R (R Z4607 u48 48) u102 102) u112 112),(R Z7757 u118 118),Z970⟩,⟨Z1798,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1798,Z1798⟩,⟨(R u49 Z2550 49),Z6539,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,(R Z7218 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3645,(R (R Z7402 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R u26 Z1292 26),Z5076,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2016,Z5872,Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z6932 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3874,(R (R Z7539 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1452,(R (R Z5264 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2154,(R (R Z6164 u74 74) u118 118),Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R (R Z7041 u74 74) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4354 u48 48) u112 112),Z7663,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5404 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2371 u48 48),(R (R (R Z6383 u24 24) u88 88) u108 108),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R Z3225 u118 118),(R Z7146 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z1046,(R (R Z4678 u48 48) u112 112),(R Z7817 u118 118),Z1046⟩,⟨Z1824,Z5737,Z1824,Z1824⟩,⟨(R u113 Z2633 113),(R Z6583 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R (R Z7236 u82 82) u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R (R Z7263 u82 82) u118 118),(R u65 Z22 65)⟩,⟨Z1084,(R Z4767 u72 72),Z1084,Z1084⟩,⟨Z1894,(R (R Z5779 u48 48) u112 112),Z1894,Z1894⟩,⟨Z2681,(R Z6635 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3735,(R (R Z7491 u24 24) u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1314 26),(R Z5158 u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2062,Z6064,Z2062,Z2062⟩,⟨(R Z2906 u118 118),Z6961,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4034 u48 48) u72 72) u112 112),(R (R Z7561 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1499,Z5311,Z1499,Z1499⟩,⟨Z2231,(R Z6222 u82 82),Z2231,Z2231⟩,⟨Z3101,(R (R (R Z7088 u24 24) u74 74) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4498 u48 48) u112 112),(R Z7707 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5503 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6420,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z7177 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7288 u82 82) u118 118),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R Z4797 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1929,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1929,Z1929⟩,⟨(R u49 Z2701 49),(R Z6676 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z357,Z3810,(R (R Z7509 u24 24) u88 88),Z357⟩,⟨Z1388,Z5193,Z1388,Z1388⟩,⟨Z2113,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2113,Z2113⟩,⟨(R u113 Z2953 113),Z6997,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z697,(R (R Z4175 u48 48) u112 112),(R Z7595 u118 118),Z697⟩,⟨Z1516,(R Z5364 u102 102),Z1516,Z1516⟩,⟨Z2301,Z6298,Z2301,Z2301⟩,⟨(R u63 Z3140 63),(R Z7106 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z943,Z4546,Z7741,Z943⟩,⟨Z1762,(R Z5623 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2538 113),Z6495,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7333,(R u65 Z128 65)⟩,⟨Z1261,(R (R (R Z4879 u48 48) u72 72) u112 112),Z1261,Z1261⟩,⟨Z1946,(R (R Z5848 u48 48) u112 112),Z1946,Z1946⟩,⟨Z2774,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z455 u74 74),Z3842,(R (R Z7525 u24 24) u88 88),(R Z455 u74 74)⟩,⟨Z1425,Z5236,Z1425,Z1425⟩,⟨Z2142,(R Z6146 u74 74),Z2142,Z2142⟩,⟨Z3005,(R Z7020 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z728 15),Z4252,Z7636,(R u15 Z728 15)⟩,⟨(R Z1548 u90 90),Z5381,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2348,(R (R Z6366 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3200,(R Z7128 u74 74),Z3200,Z3200⟩⟩,⟨⟨Z985,(R Z4618 u102 102),(R Z7762 u108 108),Z985⟩,⟨Z1809,(R (R Z5704 u48 48) u112 112),Z1809,Z1809⟩,⟨(R u113 Z2575 113),Z6547,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3345,(R (R Z7222 u82 82) u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3663,(R (R Z7408 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R u26 Z1296 26),(R (R Z5098 u48 48) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2025,Z5915,Z2025,Z2025⟩,⟨(R u127 Z2847 127),(R Z6941 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3878,(R (R (R Z7544 u24 24) u88 88) u118 118),(R u79 Z557 79)⟩,⟨Z1470,Z5269,Z1470,Z1470⟩,⟨Z2168,(R Z6176 u82 82),Z2168,Z2168⟩,⟨(R u127 Z3056 127),(R (R Z7047 u74 74) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4430,Z7672,(R u79 Z749 79)⟩,⟨Z1629,(R (R Z5408 u48 48) u112 112),Z1629,Z1629⟩,⟨Z2393,(R (R Z6388 u24 24) u88 88),Z2393,Z2393⟩,⟨(R Z3229 u118 118),(R (R Z7153 u74 74) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z1053,(R (R Z4696 u48 48) u112 112),(R Z7830 u118 118),Z1053⟩,⟨Z1832,(R (R Z5747 u48 48) u112 112),Z1832,Z1832⟩,⟨Z2645,(R Z6596 u118 118),Z2645,Z2645⟩,⟨Z3452,(R Z7241 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R (R Z7270 u82 82) u118 118),(R u65 Z26 65)⟩,⟨Z1094,(R (R Z4775 u72 72) u102 102),Z1094,Z1094⟩,⟨Z1912,(R (R Z5785 u48 48) u112 112),Z1912,Z1912⟩,⟨Z2687,Z6643,Z2687,Z2687⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3756,(R (R Z7497 u24 24) u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨Z1356,(R Z5163 u102 102),Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u112 112),Z6080,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R Z2910 u88 88),Z6975,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z671,(R Z4046 u72 72),(R (R Z7565 u24 24) u88 88),Z671⟩,⟨Z1503,Z5320,Z1503,Z1503⟩,⟨(R Z2238 u108 108),(R (R Z6238 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4510,(R Z7718 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1733,Z5598,Z1733,Z1733⟩,⟨(R u113 Z2526 113),Z6434,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7189 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3578,(R (R Z7307 u24 24) u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1171,(R Z4849 u72 72),Z1171,Z1171⟩,⟨Z1933,(R Z5814 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R Z6688 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3817,(R (R Z7513 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1393,Z5198,Z1393,Z1393⟩,⟨Z2122,(R Z6122 u74 74),Z2122,Z2122⟩,⟨Z2961,Z7001,Z2961,Z2961⟩⟩,⟨⟨Z711,Z4188,Z7605,Z711⟩,⟨Z1520,(R (R Z5369 u48 48) u112 112),Z1520,Z1520⟩,⟨Z2327,Z6328,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z7111 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z960,(R (R Z4575 u48 48) u112 112),Z7747,Z960⟩,⟨Z1783,(R (R Z5648 u48 48) u112 112),Z1783,Z1783⟩,⟨(R u49 Z2542 49),Z6512,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3632,(R Z7348 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1282 u90 90),(R (R (R Z4898 u48 48) u72 72) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2002,(R (R Z5858 u48 48) u112 112),Z2002,Z2002⟩,⟨Z2779,(R Z6908 u82 82),Z2779,Z2779⟩⟩,⟨⟨(R Z481 u12 12),Z3859,(R (R (R Z7529 u24 24) u88 88) u118 118),(R Z481 u12 12)⟩,⟨Z1429,Z5245,Z1429,Z1429⟩,⟨Z2146,(R (R Z6151 u74 74) u108 108),Z2146,Z2146⟩,⟨(R Z3014 u90 90),(R (R Z7029 u108 108) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z734 15),Z4270,Z7644,(R u15 Z734 15)⟩,⟨(R Z1552 u90 90),(R (R (R Z5386 u48 48) u102 102) u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2356,(R (R Z6371 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3209,(R (R Z7132 u74 74) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4636 u48 48) u112 112),(R Z7768 u118 118),(R u68 Z1004 68)⟩,⟨Z1814,(R (R Z5713 u48 48) u112 112),Z1814,Z1814⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R Z7227 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3680,Z7423,(R u65 Z238 65)⟩,⟨(R u26 Z1300 26),Z5131,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2030,(R Z6030 u74 74),Z2030,Z2030⟩,⟨Z2855,(R (R Z6948 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z618,Z3882,(R (R Z7548 u24 24) u88 88),Z618⟩,⟨Z1480,(R Z5278 u102 102),Z1480,Z1480⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6184 u82 82),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7052 u74 74) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4456 u48 48) u112 112),(R Z7685 u118 118),(R u79 Z753 79)⟩,⟨Z1645,Z5415,Z1645,Z1645⟩,⟨(R Z2399 u102 102),(R (R Z6392 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7159 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z1063,(R (R Z4716 u48 48) u112 112),(R Z7836 u108 108),Z1063⟩,⟨Z1850,(R Z5755 u102 102),Z1850,Z1850⟩,⟨Z2665,Z6607,Z2665,Z2665⟩,⟨Z3460,(R Z7247 u82 82),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36379 ok36379)
