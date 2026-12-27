import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s34783 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 114358605185036) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1135009371618508858) (lf 8117396152626348228658) (lf 88859811120682653817520134)) (node (lf 12101532535098593296452) (lf 9298167911833444024360) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15638257833) (lf 1004403881905946644) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3408215) (lf 9002947938064399990804) (lf 11476787339)) (node (lf 11611226252) (lf 927833887449874448) (lf 1062957271447437380) (lf 11611226252)) (node (lf 1712209) (lf 864786791604420654) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 13154902084) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 100066497314832) (lf 1098992666072973348) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 7895963154052764991516) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 981884780365381686) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 1044942872669577284) (lf 17248886969) (lf 17248886969))) (node (node (lf 121506840682645) (lf 94568939421740) (lf 11946098738) (lf 121506840682645)) (node (lf 68723570745373) (lf 8265123215508996046876) (lf 68723570745373) (lf 68723570745373)) (node (lf 106389051217826615441096736) (lf 9298167937122211463254) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056439) (lf 8117197971152999383048) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3424565) (lf 8707908114877520871436) (lf 1335443)) (node (lf 31338833174537) (lf 1080971125838446656) (lf 9003056040948131495986) (lf 31338833174537)) (node (lf 14698504331) (lf 7084369473998944649260) (lf 14698504331) (lf 14698504331)) (node (lf 16040943787) (lf 1098983322371915796) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3440993) (lf 1044926379994693668) (lf 11610988683)) (node (lf 1071961176664260774) (lf 1008901980485435408) (lf 1098993765584666706) (lf 1071961176664260774)) (node (lf 1728595) (lf 8855401021365870575662) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 14764728412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159251) (lf 131954482479120) (lf 107763280150566) (lf 12282159251)) (node (lf 35737953558569) (lf 783712100559470620) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 1135009369000935482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 1062958370959122502) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 864786796906020910) (lf 13959299132) (lf 86441664369572614215221262)) (node (lf 140750441922744) (lf 8855211866882985787432) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 74773166522376) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 8560036922513145774088) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 9932603412) (lf 10000375941)) (node (lf 1044936279962468488) (lf 123158389325908) (lf 936856480001851452) (lf 1044936279962468488)) (node (lf 15906611409) (lf 8265069181109560524844) (lf 15906611409) (lf 15906611409)) (node (lf 132507057873069) (lf 114355585286180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892968591) (lf 3408241) (lf 16375513124) (lf 13892968591)) (node (lf 1089973376620322978) (lf 864793387331960848) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1089988771729391762) (lf 1008908577555300404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 105015306551346) (lf 16309182643) (lf 16309182643))) (node (node (lf 101165808402568) (lf 85767544659996) (lf 909818389160493094) (lf 101165808402568)) (node (lf 32439015923739) (lf 1080949679992504348) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 8855419045659984740416) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 945870277333106768) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830097) (lf 105564055535668) (lf 115462009143366) (lf 2214830097)) (node (lf 125357547602052) (lf 1134999473396023336) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 990866691188293640) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 882780298319200264) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3260747) (lf 8560090972305744085012) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 134148203937852) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 864786790262145070) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 882798991828877354) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403094675) (lf 3506557) (lf 1098979471933243428) (lf 10403094675)) (node (lf 64325524332597) (lf 119852807913488) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972254741) (lf 119852807913524) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 120952655151164) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 963877533915988008) (lf 107763548586026) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 8265006121918684200988) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304989) (lf 8855446074954330406990) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703836) (lf 120952655151192) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 927841589735833654) (lf 127557442535506) (lf 1368227)) (node (lf 5973352519) (lf 9298023796645367906344) (lf 5973352519) (lf 5973352519)) (node (lf 16040927463) (lf 936825694683004940) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 8560280116893024223240) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3506473) (lf 129751768203276) (lf 1106053)) (node (lf 100616656707719) (lf 105558753960000) (lf 97862440943666) (lf 100616656707719)) (node (lf 12101532535098593280008) (lf 783720898799976492) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1080992019110461608) (lf 1004410478975811604) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624500363) (lf 3391835) (lf 990873288056700948) (lf 13624500363)) (node (lf 129753983303820) (lf 94561490010128) (lf 7748542346939895201862) (lf 129753983303820)) (node (lf 62128917192783) (lf 9298023799943902789678) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242088) (lf 13288333382) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981059645553156100) (lf 105557411520528) (lf 127550328864804) (lf 10182981059645553156100)) (node (lf 93696104730989123407757334) (lf 6420241642551826022428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 8265123229802647207990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135256306679992) (lf 909835989198389318) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990879889489084564) (lf 981879287706239020) (lf 134152364916786) (lf 990879889489084564)) (node (lf 516143) (lf 9298167905236374257692) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 9298240000213807661152) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023663) (lf 8117233999950018412552) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3211577) (lf 81367887282196) (lf 872488965)) (node (lf 57728185999397) (lf 963883583041880142) (lf 1098979471933276216) (lf 57728185999397)) (node (lf 14832771275) (lf 837764094328520748) (lf 14832771275) (lf 14832771275)) (node (lf 9224444023324234301610) (lf 1564708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611119757) (lf 3539297) (lf 936842186350477348) (lf 11611119757)) (node (lf 1466419) (lf 102258474123280) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 9298239972726016966702) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011597586640) (lf 15571083368) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14429905047) (lf 878296495806578716) (lf 11140792358) (lf 14429905047)) (node (lf 12953526455) (lf 783712102706954268) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 8043708263219759530048) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 936859779543466058) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 95663149309998) (lf 15570108476) (lf 1564833)) (node (lf 565315) (lf 7600842277067709333544) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1004410478170505224) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 107761266884616) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 114359142055956) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 1080981569252753494) (lf 1044942872669356092) (lf 90068884478223274941366282)) (node (lf 14832672909) (lf 1080958476085788716) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091621) (lf 120952655151140) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 891810587452260388) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 105558753935376) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610195) (lf 105558753935412) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329169461) (lf 101161445818424) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 1062940778772791334) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 819740899725983772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 9298239982621621616704) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 990906280049344592) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509830161) (lf 13086916660) (lf 129755660517446) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 8264961092519480180776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 76972189581324) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 7305793433487435923464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061023700435124228) (lf 3440975) (lf 7748461254658811691028) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 837755296490422288) (lf 7674737355146901635140) (lf 33538124898341)) (node (lf 131405666967751) (lf 1080959575597154350) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 945860936517435434) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 3408255) (lf 127550328635428) (lf 14161207443)) (node (lf 33538661720085) (lf 1008923970718318608) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045589) (lf 1008923970718318644) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023607) (lf 134155384815676) (lf 2023607) (lf 2023607))) (node (node (lf 51131384569877) (lf 1134999476013858856) (lf 127554758180906) (lf 51131384569877)) (node (lf 33539064438813) (lf 7896134290838605381660) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 1008923970718318676) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 129749620613208) (lf 1056879) (lf 1056879))) (node (node (lf 29139809902597) (lf 1080963977066709046) (lf 15570108504) (lf 29139809902597)) (node (lf 5973270537) (lf 8855364989270316662824) (lf 5973270537) (lf 5973270537)) (node (lf 16040911047) (lf 990868890211549196) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 9395535884) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 882782498684698636) (lf 1597573)) (node (lf 8486322024707362447522) (lf 981890277923356707) (lf 7748515314347014651954) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 864785690750517292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 936830092729516052) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 3178845) (lf 9003056024455457079316) (lf 15944059559941)) (node (lf 61026049810471) (lf 1008900880973791248) (lf 945864779305205830) (lf 61026049810471)) (node (lf 6510223377) (lf 8855364992568851546158) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132188991568) (lf 13960208464) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1237015) (lf 113260637044752) (lf 1062977062656868388) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7084324429206577840156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 8265006138411358617658) (lf 6510288983) (lf 6510288983)) (node (lf 8389615731) (lf 1004417079401119814) (lf 8389615731) (lf 8389615731))) (node (node (lf 270363) (lf 1080958479508570156) (lf 114361557975096) (lf 270363)) (node (lf 1564847) (lf 6715389554328785485864) (lf 1564847) (lf 1564847)) (node (lf 1153045214564843680) (lf 630578720997998600) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1958079) (lf 74770817515528) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 945837291111481364) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 1080977171206242382) (lf 8560172056890246201400) (lf 10920940896786378424328)) (node (lf 15906463941) (lf 9297996777246626889772) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930605) (lf 105015708942372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973575) (lf 3342691) (lf 13153894436) (lf 1140973575)) (node (lf 63225878470707) (lf 117653515960336) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 100061195714612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 16375513183) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805747849) (lf 819744752848519196) (lf 134151559610406) (lf 10805747849)) (node (lf 12953526441) (lf 819740897712701468) (lf 12953526441) (lf 12953526441)) (node (lf 8191345281055680184474) (lf 963875879145603136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 111063492919370) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 1008901980485435427) (lf 114362363281476) (lf 1564827)) (node (lf 1614019) (lf 819747494782468136) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 909801897895477256) (lf 1925283) (lf 1925283)) (node (lf 2105537) (lf 9127526408) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 127553281785876) (lf 11208302727)) (node (lf 129204361732267) (lf 1008926176385433690) (lf 990900775847247932) (lf 129204361732267)) (node (lf 990906280788394124) (lf 9298122878036193493036) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104396091565) (lf 134155384815652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389081661512728584) (lf 3252619) (lf 1044932977064558628) (lf 10035389081661512728584)) (node (lf 33538661834789) (lf 1080969471201902608) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995624981) (lf 1080969471201902644) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 122608700391484) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537361547) (lf 774711505823563816) (lf 8707773021182350671910) (lf 10537361547)) (node (lf 855786745484361882) (lf 7896044218846057807900) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12839366271999406669852) (lf 1080977167783460942) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719085) (lf 1099000918584492112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100813469) (lf 131954482479156) (lf 115462680232016) (lf 15100813469)) (node (lf 963883583311200390) (lf 8264979106917989695528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 12818939916) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 7674737322161552801800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3162451) (lf 945837291111677972) (lf 1138699)) (node (lf 59927477723179) (lf 981870486713761808) (lf 8560226106682844512324) (lf 59927477723179)) (node (lf 113813078204559) (lf 8855256906177794457646) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 1098983323848310826) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 89620666875920) (lf 107758045659172) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 1135030259721961488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1135026961187029044) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 909834883244310596) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 107213926858796) (lf 936842186350624810) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 9298086840443081441308) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 1080983764853276756) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1099000919389798492) (lf 974959) (lf 974959))) (node (node (lf 88255274414891845003001860) (lf 927843788759089210) (lf 129757136912476) (lf 88255274414891845003001860)) (node (lf 5436383241) (lf 1080956277062533160) (lf 5436383241) (lf 5436383241)) (node (lf 15503777959) (lf 1099000914021089292) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 1062926485121433612) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 8560181039900245147660) (lf 1597575)) (node (lf 1384489) (lf 1008911880586788928) (lf 9002902918560800620594) (lf 1384489)) (node (lf 14698537163) (lf 1008900880973856812) (lf 14698537163) (lf 14698537163)) (node (lf 16846266603) (lf 990873288258060308) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 3342685) (lf 882796790993436708) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 864786790262095888) (lf 990906273405534288) (lf 131403384971431)) (node (lf 16174948559) (lf 1008901980485746734) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347177) (lf 1564760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237139) (lf 119859854393360) (lf 8707628905994274553894) (lf 1237139)) (node (lf 9076653868811560468630) (lf 8043555121041219354652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 8265069188806141919290) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 122608834773062) (lf 8255332443) (lf 8255332443))) (node (node (lf 221199) (lf 95668450787374) (lf 129754720993336) (lf 221199)) (node (lf 96718788228421268288241696) (lf 774711500521963560) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 122604673597448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 91268592222216) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 747678906030800916) (lf 4630814725)) (node (lf 101166412513416) (lf 119859854393428) (lf 1044936275599753272) (lf 101166412513416)) (node (lf 15906463885) (lf 8265006130714777223212) (lf 15906463885) (lf 15906463885)) (node (lf 13429788191944845590572) (lf 107758515421220) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222795) (lf 3309933) (lf 720932) (lf 11745222795)) (node (lf 133603213631667) (lf 138546787024912) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092909203) (lf 864793387331960884) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 122607492366386) (lf 16577880275) (lf 16577880275))) (node (node (lf 828750302433935496) (lf 927831143905607708) (lf 828753596807315494) (lf 828750302433935496)) (node (lf 1531963) (lf 85767544537116) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1135012667535818816) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1044946171204460618) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 1080959579020197934) (lf 127556503011396) (lf 1826967)) (node (lf 1613893) (lf 92364614303784) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 945830694914506760) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 134149546344456) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 7231925398996240449556) (lf 11208417415)) (node (lf 129205167055019) (lf 1080987066810892384) (lf 990907372917112892) (lf 129205167055019)) (node (lf 1062970472298741900) (lf 8855446056262632734764) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906676909) (lf 91265841168422) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 3375485) (lf 936849882931986468) (lf 3422724115)) (node (lf 64324987412517) (lf 1008919572671741968) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076869) (lf 1008919572671742004) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554908754148) (lf 122609505796156) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14698111123) (lf 864783498371137576) (lf 8707854085975643488294) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 7600923335263932383260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 9298122896727891165262) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 1004423677276291154) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 138551552344116) (lf 129756331606096) (lf 303139)) (node (lf 5436399685) (lf 7896071247040891846696) (lf 5436399685) (lf 5436399685)) (node (lf 16443547845) (lf 882810539720867852) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 8560226073697495678984) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3375445) (lf 882786896731209748) (lf 9597722763)) (node (lf 59926403915789) (lf 774711497837576208) (lf 8707809066472044118084) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 8264979110216524578862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 14966784056) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465157) (lf 107213926793232) (lf 108857557303332) (lf 29139004465157)) (node (lf 31339772796967) (lf 756690502795198492) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 7600923349557583544374) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577798329) (lf 1004418178778546244) (lf 16577798329) (lf 16577798329))) (node (node (lf 86322065875085) (lf 864785697394393132) (lf 11945869362) (lf 86322065875085)) (node (lf 68723839311901) (lf 1080949679992766492) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1135039055815114836) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 76974940848136) (lf 2105591) (lf 2105591))) (node (node (lf 30239321546759) (lf 981891933633462330) (lf 134156257230956) (lf 30239321546759)) (node (lf 7047159889) (lf 8855401018067335692328) (lf 7047159889) (lf 7047159889)) (node (lf 62129454227497) (lf 12819005460) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 93467883945996) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 9395961868) (lf 155653)) (node (lf 100617059377319) (lf 927847087293972544) (lf 9002839868166017318962) (lf 100617059377319)) (node (lf 12101460473105837752328) (lf 9298239969427482083368) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16175145189) (lf 81370236289044) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624270987) (lf 3424599) (lf 945837291514511380) (lf 13624270987)) (node (lf 15839109290) (lf 92364614205456) (lf 1098986069003272260) (lf 15839109290)) (node (lf 6510223439) (lf 7896071250339426730030) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946257) (lf 13154115652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645553156114) (lf 107214597963792) (lf 115454627168292) (lf 10182981059645553156114)) (node (lf 65424633258023) (lf 8264898035527627112476) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 1008906378532257846) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 1062957271447494724) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 121506572181645) (lf 107213927120940) (lf 120958225186866) (lf 121506572181645)) (node (lf 532543) (lf 8855419025868775440412) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 8855446081551400173658) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 8559919828922833928200) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3359031) (lf 747678904554389524) (lf 1597587)) (node (lf 57728185999399) (lf 1135012670153392192) (lf 882806686598266936) (lf 57728185999399)) (node (lf 129207314800843) (lf 819749695819005996) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 1099000914557960212) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049477) (lf 3473761) (lf 1062940778772611108) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 1080959575597105168) (lf 9003002015344788996178) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 8265123225404600696878) (lf 50033618231379) (lf 50033618231379)) (node (lf 1085498367919587536) (lf 14967079004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 138551552344080) (lf 108862791794726) (lf 14429642899)) (node (lf 35737953542185) (lf 6862972507520915324956) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 8265105217603160948794) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 1062972120894373958) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 878307492130979886) (lf 14093533244) (lf 1319067)) (node (lf 140750441922720) (lf 9297933724652820332584) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876131) (lf 122604673794056) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 93467615510536) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 107762072190996) (lf 13221601413)) (node (lf 127555698237576) (lf 131954482479188) (lf 945863679390810172) (lf 127555698237576)) (node (lf 14832771213) (lf 8855364991469339918380) (lf 14832771213) (lf 14832771213)) (node (lf 16980484331) (lf 122609640030244) (lf 16980484331) (lf 16980484331))) (node (node (lf 927837190347636870) (lf 3457393) (lf 828760191729549348) (lf 927837190347636870)) (node (lf 1089971177395601554) (lf 1008908577555300368) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1089990970752647314) (lf 1080966172666970164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 97862910935090) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165808386184) (lf 107212853379100) (lf 936839987327369254) (lf 101165808386184)) (node (lf 67623924949035) (lf 1134992876326256668) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 9298140903429819285568) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 1004418179583852624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346525) (lf 107215269134388) (lf 13288276038) (lf 4362346525)) (node (lf 1630279) (lf 7084369471799921393704) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1044909887320743944) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 74772696760328) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541129293831) (lf 3293515) (lf 9002812830075578630164) (lf 22541129293831)) (node (lf 8633913990596238000266) (lf 774704900767711248) (lf 1044956066809086012) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 927837185984856110) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 891817740988891178) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 3539325) (lf 107756703416356) (lf 12013707411)) (node (lf 31339638464533) (lf 123151745450000) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 123151745450036) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023667) (lf 127550328922172) (lf 2023667) (lf 2023667))) (node (node (lf 1286173) (lf 981877088682983464) (lf 114360618450986) (lf 1286173)) (node (lf 33539064504365) (lf 8855301932278463594524) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218653) (lf 9298167932724164952142) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609204256988) (lf 122610311200856) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1400995) (lf 107214598209590) (lf 129756465823826) (lf 1400995)) (node (lf 7047094343) (lf 927833887852838952) (lf 7047094343) (lf 7047094343)) (node (lf 16577798375) (lf 1004418175020449804) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 81373255860236) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8560117989505461846028) (lf 1138821)) (node (lf 100617059360903) (lf 107215269298240) (lf 990889780730888242) (lf 100617059360903)) (node (lf 1663051) (lf 8264925065921484406828) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 891794096455729172) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 1062930883168370708) (lf 7453250302387237781643)) (node (lf 15839109260) (lf 864785690750451728) (lf 936857580050448454) (lf 15839109260)) (node (lf 53331750412305) (lf 927837186387722286) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 14966898758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537312403) (lf 105564055535632) (lf 134148203937828) (lf 10537312403)) (node (lf 101717107957927) (lf 774704901304713244) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 864793388674187322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036600) (lf 909835982755938374) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 990879889489084556) (lf 981891932693938220) (lf 12348522552) (lf 990879889489084556)) (node (lf 1581247) (lf 9298239962830412316700) (lf 1581247) (lf 1581247)) (node (lf 1013431976714698912) (lf 12818571324) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023647) (lf 747672307484622856) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 882786895388770324) (lf 2483101701)) (node (lf 57727112224777) (lf 981897979403911246) (lf 7674728341350577111096) (lf 57727112224777)) (node (lf 15906513099) (lf 8043618180232095678508) (lf 15906513099) (lf 15906513099)) (node (lf 1941613) (lf 778276) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 3162467) (lf 11945787428) (lf 774704907278172292)) (node (lf 32439284441139) (lf 105557411659792) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 837769590141796404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 15839256684) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659209) (lf 783715955829489692) (lf 120957419880486) (lf 10134659209)) (node (lf 12416639145) (lf 8264925057125391384604) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 8265069192104676802624) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1004417079669555274) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826977) (lf 107214061338670) (lf 15838576700) (lf 1826977)) (node (lf 581699) (lf 783718699776720936) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 891817738707189768) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 108860778528776) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 115458653700116) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 1080981571400237142) (lf 1098986069003108412) (lf 90068884532266470469812234)) (node (lf 15906414733) (lf 1135001672419541036) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 127550328922148) (lf 16175177957) (lf 16175177957))) (node (node (lf 82209907356971112272592904) (lf 3277173) (lf 945853783786012708) (lf 82209907356971112272592904)) (node (lf 31339638579237) (lf 963875879145439248) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 963875879145439284) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724936101522781798484) (lf 1044936275599810616) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107144219) (lf 1008913529384468508) (lf 1098969576328626214) (lf 6107144219)) (node (lf 102816351084699) (lf 9297978754052024352796) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 963883575726997582) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 990906273606893648) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6510092321) (lf 123156241842228) (lf 114362765934666) (lf 6510092321)) (node (lf 127008023109831) (lf 8855256902879259574312) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 122604942032908) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 7674728314962298044424) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11342520455) (lf 3457359) (lf 828743701202665492) (lf 11342520455)) (node (lf 24741897609229) (lf 864776894657298448) (lf 891820484265033796) (lf 24741897609229)) (node (lf 114912858267791) (lf 1135002771930906670) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 105014769680426) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 3506559) (lf 134148203708452) (lf 12013756563)) (node (lf 64325524299813) (lf 1008926169741606928) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 1080981565829988404) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 891820491177246788) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 783720904101576748) (lf 129753781469226) (lf 51131384569869)) (node (lf 68723570860077) (lf 8043708243428550230044) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 1080981565829988436) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 129757338239064) (lf 1056863) (lf 1056863))) (node (node (lf 88253503491431971867082756) (lf 1135007172595253302) (lf 15838576728) (lf 88253503491431971867082756)) (node (lf 7047012361) (lf 963862685006069800) (lf 7047012361) (lf 7047012361)) (node (lf 16040911015) (lf 1044912086343999500) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 828739301008506892) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 8560172032700990390284) (lf 1138823)) (node (lf 8486285992611741450374) (lf 981890282822516800) (lf 882803389405626418) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 94563637559340) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266859) (lf 945837291984273428) (lf 8255266859) (lf 8255266859))) (node (node (lf 24740957921293) (lf 3244381) (lf 11140382756) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 1080958476085461008) (lf 990900775847395398) (lf 11142328850567594852366)) (node (lf 7583965201) (lf 9298086850338686091310) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 13959422032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691175955) (lf 113262784528400) (lf 1099005860212703268) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 7600833263271384809500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 8855301948771138011194) (lf 6510288981) (lf 6510288981)) (node (lf 8389615723) (lf 945864779774967878) (lf 8389615723) (lf 8389615723))) (node (node (lf 270351) (lf 1080971124496269356) (lf 12348751928) (lf 270351)) (node (lf 1581121) (lf 6862963506918730334248) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 666607518017028104) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 74772696563720) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 81369766330388) (lf 4630618117)) (node (lf 128105521160359) (lf 1135020366734786638) (lf 8560226100085774745656) (lf 128105521160359)) (node (lf 13624713357) (lf 864785692092792876) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 122607894986788) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154255887) (lf 3178861) (lf 13288128548) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 119852807651344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222074355730) (lf 1008906378532012084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 16376389748) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416458901) (lf 837759151358033948) (lf 801731997163995174) (lf 12416458901)) (node (lf 12953526441) (lf 837755296490618908) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 981890277923520576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 111057050468426) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826971) (lf 1008901984982138926) (lf 115461874925636) (lf 1826971)) (node (lf 1630403) (lf 837761893560385576) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 936853734980976648) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 120955406614536) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 129752305074196) (lf 13355786375)) (node (lf 102815948431499) (lf 1080983768276009050) (lf 1044943972181000252) (lf 102815948431499)) (node (lf 1062963874826322060) (lf 8265123224305089069100) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177901) (lf 12819152934) (lf 16175177901) (lf 16175177901))) (node (node (lf 10035389081661512712200) (lf 3449251) (lf 1098976173398310948) (lf 10035389081661512712200)) (node (lf 33538661834773) (lf 1135012667535654928) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 1135012667535654964) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101521842143284) (lf 122608834625596) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12550643867) (lf 92369915904040) (lf 8560235097389424853030) (lf 12550643867)) (node (lf 1126004372998078634) (lf 8264979100320919928860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305051) (lf 1135020364117213262) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 115455096979538) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1581217) (lf 138546787024931) (lf 13959364688) (lf 1581217)) (node (lf 1035941177349128326) (lf 8855274917277769089064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 9396019212) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 891787498916200456) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885787659) (lf 3227987) (lf 81369766526996) (lf 2885787659)) (node (lf 59926403964941) (lf 1008892084880637968) (lf 8707800059272789360708) (lf 59926403964941)) (node (lf 131405532717199) (lf 7084387489496965791790) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194287) (lf 12819251250) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 107212852920336) (lf 1044942872669356068) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 1135039055815114768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 1080987063388209204) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 936856481008582724) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 819749701120606252) (lf 990885382684377130) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 963856087936303132) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 1135026961187029076) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 1062977062656868447) (lf 909407) (lf 909407))) (node (node (lf 88255274414894044026257412) (lf 102265520816186) (lf 134155183489116) (lf 88255274414894044026257412)) (node (lf 7047159877) (lf 1134999473396285480) (lf 7047159877) (lf 7047159877)) (node (lf 9076870068535266164902) (lf 81370236092436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 91268860657676) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 8707754992490189996044) (lf 1204363)) (node (lf 31338833174565) (lf 1008913531800387648) (lf 936846584934170674) (lf 31338833174565)) (node (lf 15772278987) (lf 1080958476085526572) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 1044916484390510612) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652997286160605188) (lf 3318163) (lf 891803990382395428) (lf 9887652997286160605188)) (node (lf 131403384971407) (lf 927837185984806928) (lf 1098992666073038928) (lf 131403384971407)) (node (lf 132506252353743) (lf 1080959575597416494) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 778328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237127) (lf 123156241842192) (lf 97867675353126) (lf 1237127)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 981886979388637242) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332411) (lf 990900776048754758) (lf 8255332411) (lf 8255332411))) (node (node (lf 778267) (lf 819750800632234030) (lf 134152767569976) (lf 778267)) (node (lf 11806492703664705601568) (lf 7895981175048344272936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 860280996443275272) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 6789149491433807593480) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 8560036929110215540756) (lf 9463472261)) (node (lf 127555698237606) (lf 123151745450019) (lf 8560280143281303289912) (lf 127555698237606)) (node (lf 14832771269) (lf 8855301941074556616748) (lf 14832771269) (lf 14832771269)) (node (lf 13429788193594314358828) (lf 108858027065380) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706443) (lf 3342701) (lf 14764703780) (lf 13892706443)) (node (lf 133602945163411) (lf 864791188308672528) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361344659) (lf 102260219002932) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 882810542271004722) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970997764232) (lf 927848736091652124) (lf 8117396146029278461990) (lf 87970997764232)) (node (lf 33539064487979) (lf 963856087936040988) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 8265105220901695832128) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 1062972121162809418) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 1135002774548742190) (lf 129755526299716) (lf 1564815)) (node (lf 6778691653) (lf 963862685005807656) (lf 6778691653) (lf 6778691653)) (node (lf 7315726437) (lf 1004418174752014344) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 828737102253850632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 7305712375291212873748) (lf 13355901063)) (node (lf 129205167022219) (lf 1080987068958376032) (lf 1098993765584617532) (lf 129205167022219)) (node (lf 1695823) (lf 9298167914032467279916) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1062940778773078054) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570207763) (lf 3391869) (lf 101160975794212) (lf 5570207763)) (node (lf 64324987412501) (lf 1080977167783411728) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 1080977167783411764) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023543) (lf 122609640030268) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 878307491728326696) (lf 8707908129171172032550) (lf 12550627467)) (node (lf 35738222026805) (lf 864776895999770652) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853149) (lf 8265123242996786741326) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975724) (lf 1044950569250971730) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 319523) (lf 837769597188259894) (lf 134154378182736) (lf 319523)) (node (lf 5973270597) (lf 8043645199630836695080) (lf 5973270597) (lf 5973270597)) (node (lf 7047274567) (lf 882782499154460684) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 8707800026287440527368) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10403029131) (lf 3391829) (lf 8707745989688981749780) (lf 10403029131)) (node (lf 59927477723149) (lf 783718697226534928) (lf 9002956971651933814852) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 8855274920576303972398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 1564732) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509573) (lf 95668450738192) (lf 1044943972181000228) (lf 46731190509573)) (node (lf 31339772698647) (lf 6862945485923151052828) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 864791189650931766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985321) (lf 107758515585092) (lf 17248985321) (lf 17248985321))) (node (node (lf 121506572230805) (lf 878307491996762156) (lf 107764085456946) (lf 121506572230805)) (node (lf 33538661785629) (lf 1134992876326518812) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 630578718649188360) (lf 2105583) (lf 2105583))) (node (node (lf 56628540153895) (lf 1008908582051905594) (lf 828760191998033970) (lf 56628540153895)) (node (lf 5973352457) (lf 8265123222106065813544) (lf 5973352457) (lf 5973352457)) (node (lf 7047258153) (lf 9932890132) (lf 7047258153) (lf 7047258153)) (node (lf 3260709) (lf 765688906493804556) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155659) (lf 3424553) (lf 120955675049996) (lf 155659)) (node (lf 96218610196615) (lf 927848738507571264) (lf 882803388063383602) (lf 96218610196615)) (node (lf 12101532530699875680264) (lf 783720896652492844) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 15638241449) (lf 122605479100436) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476885643) (lf 3473751) (lf 8117513229723985657876) (lf 11476885643)) (node (lf 129753983303820) (lf 1008898681950502928) (lf 9003002007648207601732) (lf 129753983303820)) (node (lf 7583965263) (lf 8265006131814288850990) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 14966882372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645083369476) (lf 102265520603152) (lf 1044950569250865188) (lf 10182981059645083369476)) (node (lf 65424633258007) (lf 8855193845887406506012) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917328870719638) (lf 1080963973643927606) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153056760913526968) (lf 1098986074036666436) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 720662262378037388) (lf 963864889196724268) (lf 127555295051826) (lf 720662262378037388)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 9298167939321234718810) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 81372987424776) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9932406804) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1135014321366990912) (lf 101160975827000) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 8855256905078282829868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 122606686879780) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246853) (lf 3490145) (lf 11408850980) (lf 10537246853)) (node (lf 1071961176664227982) (lf 1135002771930857488) (lf 1044956066809086040) (lf 1071961176664227982)) (node (lf 47834460741651) (lf 8855446057362144362542) (lf 47834460741651) (lf 47834460741651)) (node (lf 1153054011731837136) (lf 15570821224) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282159239) (lf 756694358065217564) (lf 114360350015526) (lf 12282159239)) (node (lf 1405154423445291048) (lf 7084333436405832597532) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 138003542139091) (lf 9298167921729048674362) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 1099000917913403462) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 927848737299611694) (lf 720956) (lf 1319063)) (node (lf 1153027620231119008) (lf 6862972514117985091624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 882810539452432392) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 101164197019656) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 108861583835156) (lf 13221666949)) (node (lf 1400875) (lf 138551552344148) (lf 107758045659196) (lf 1400875)) (node (lf 15906513037) (lf 981879282807242796) (lf 15906513037) (lf 15906513037)) (node (lf 139104127639725) (lf 6376063012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 3482023) (lf 97860561813540) (lf 44531361898505)) (node (lf 1089973376418857106) (lf 1135009369000722448) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076883) (lf 1135009369000722484) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007157) (lf 122607895019576) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 963877533110681628) (lf 990883183661121574) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 6863008536317934354460) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605853) (lf 8855446067257749012544) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 114355585351760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830173) (lf 5637570595) (lf 120959567364166) (lf 6509830173)) (node (lf 5839118407) (lf 819747496795750440) (lf 5839118407) (lf 5839118407)) (node (lf 7315693637) (lf 1062924286098661384) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 990866690986704904) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1140924423) (lf 3342667) (lf 7231952420594004721684) (lf 1140924423)) (node (lf 8633913991695749628042) (lf 783712100156669968) (lf 1062970465587003452) (lf 8633913991695749628042)) (node (lf 131405666967755) (lf 95663149187118) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 909832139498405930) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 3359103) (lf 114354578489380) (lf 14161191059)) (node (lf 64325255864357) (lf 131948912214032) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 131948912214068) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 129749620613180) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 1008898686447255592) (lf 11409227818) (lf 33537050976269)) (node (lf 33539064504349) (lf 9298023790048298139676) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353181) (lf 9298239990318203011150) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 127550328922200) (lf 1056891) (lf 1056891))) (node (node (lf 1466531) (lf 981884785264377910) (lf 134154512400466) (lf 1466531)) (node (lf 5436399625) (lf 7896134297435675148328) (lf 5436399625) (lf 5436399625)) (node (lf 15638257863) (lf 76972190007308) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 8559955859918876213260) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 990868890009960460) (lf 1204357)) (node (lf 127005875364007) (lf 963875884313002048) (lf 1098976173398392882) (lf 127005875364007)) (node (lf 50033081278475) (lf 819749693805723692) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 909808494965243924) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3490139) (lf 1098959680724205588) (lf 1155085)) (node (lf 1433647) (lf 927836086473162768) (lf 8560226107782356140102) (lf 1433647)) (node (lf 62127843434513) (lf 8043708253324154880046) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 13557555274) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537312389) (lf 105557613084688) (lf 1044956066809085988) (lf 10537312389)) (node (lf 135802102669491) (lf 6715389547731715719196) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 7896071256936496496698) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753864818872) (lf 936857586962661446) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 990878240020267148) (lf 1008900885470511148) (lf 107764488110136) (lf 990878240020267148)) (node (lf 1564859) (lf 6420241649148895789096) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 12818571352) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 9127100424) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 891794094777729044) (lf 4630585349)) (node (lf 57728185999369) (lf 1008919577168183374) (lf 7748515317645549535288) (lf 57728185999369)) (node (lf 14027415693) (lf 8264979109117012951084) (lf 14027415693) (lf 14027415693)) (node (lf 68727060930667) (lf 1826852) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3228003) (lf 12348489764) (lf 1171471)) (node (lf 30240126951443) (lf 113254932578320) (lf 30240126951443) (lf 30240126951443)) (node (lf 102157552558725185994768402) (lf 864791188308672564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 15838576735) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416376981) (lf 878297595318222876) (lf 127554489745446) (lf 12416376981)) (node (lf 12416639145) (lf 8855220867485170778140) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855771) (lf 8855365002464456196160) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 945866978798223434) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 963865988708352046) (lf 16375513148) (lf 1269911)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 891787499385962504) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 114358336749576) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9932832788) (lf 9597689991)) (node (lf 102816082665643) (lf 1135024766928781398) (lf 936857579513495612) (lf 102816082665643)) (node (lf 15906611341) (lf 8265105209906579554348) (lf 15906611341) (lf 15906611341)) (node (lf 132507057823917) (lf 129749620613156) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389073414974177288) (lf 3309941) (lf 97862440861732) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 981890277923356688) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 981890277923356724) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781667380) (lf 1062950674377728056) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6107389979) (lf 1134996726765027356) (lf 8560172046994641551398) (lf 6107389979)) (node (lf 138001260109995) (lf 7084387479601361141788) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556701) (lf 981897974504915022) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 1044949469739343952) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319069) (lf 123158389325876) (lf 127556905664586) (lf 1319069)) (node (lf 118211393151111) (lf 7084387486198430908456) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 860280996711710732) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 882780299661443080) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520453) (lf 3490127) (lf 882786895388966932) (lf 11342520453)) (node (lf 59926403964965) (lf 927827290380009488) (lf 8560181070686570725444) (lf 59926403964965)) (node (lf 131405666967695) (lf 7084369475098456277038) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 990896932791222314) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 3539327) (lf 891820483057057828) (lf 14161240211)) (node (lf 64325524299797) (lf 1135026961187029008) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 1008926169741606964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 891820484734795844) (lf 16577880247) (lf 16577880247))) (node (node (lf 85835946946058649289785356) (lf 878297596391964716) (lf 801734196187250730) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 8265069172313467502620) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1135024762163740756) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 1044956066809110620) (lf 1007727) (lf 1007727))) (node (node (lf 88255274414894044227608610) (lf 864793393975787578) (lf 16375513176) (lf 88255274414894044227608610)) (node (lf 5973352517) (lf 981877083783987240) (lf 5973352517) (lf 5973352517)) (node (lf 16577781959) (lf 1062954524816015372) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 76969840771084) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 8707745985290935238668) (lf 1204359)) (node (lf 8486322021408760414342) (lf 981890277923381312) (lf 8560172053591711318066) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 963864884029063212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652990688889487364) (lf 3277149) (lf 828753594659684388) (lf 9887652990688889487364)) (node (lf 11142328850567594819598) (lf 95661001654288) (lf 1044943972181147718) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 963865983540953134) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107217) (lf 14966980688) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838659603) (lf 13086916624) (lf 93469628776486) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 774704903452196892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 9298023806540972556346) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1004418178912763974) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 1135001675037114412) (lf 120958627840056) (lf 778273)) (node (lf 11806208975238779568160) (lf 7084324435803647606824) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942181) (lf 105012487553032) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 990866690986508296) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 1044916484390027284) (lf 2483200005)) (node (lf 128104447402121) (lf 1135020368882270286) (lf 9002947957855609290808) (lf 128104447402121)) (node (lf 15906611403) (lf 7896071249239915102252) (lf 15906611403) (lf 15906611403)) (node (lf 13429734148749317144620) (lf 6375833636) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301739535) (lf 3244397) (lf 13959299108) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 123151745187856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361377491) (lf 1080963973643681844) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1004403883919212594) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416360585) (lf 864780749122306076) (lf 828753594928267302) (lf 12416360585)) (node (lf 1581241) (lf 864776894657495068) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029609626) (lf 1008911876090396736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 122609103208522) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 1008901980485607470) (lf 13154058308) (lf 1237135)) (node (lf 1663171) (lf 864783491727261736) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 936823495659749384) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 127552476479496) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 134150351650836) (lf 11208351879)) (node (lf 129205167038635) (lf 1135026963804553306) (lf 114355115524156) (lf 129205167038635)) (node (lf 1062970472298791052) (lf 8855419034664868462636) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484325) (lf 14966636582) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 3187075) (lf 101159096746020) (lf 1204243)) (node (lf 64325524299827) (lf 113255335444496) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 113255335444532) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549875) (lf 111057050353724) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698127515) (lf 819747502097350696) (lf 1044926379995103270) (lf 14698127515)) (node (lf 1126004372998078618) (lf 8855274910680699322396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218715) (lf 8043744299713359953998) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 122609640079442) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1843361) (lf 138549404860468) (lf 120960238452816) (lf 1843361)) (node (lf 1035945575395639430) (lf 7600923341861002149928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 860285394758287372) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 8560181037701221892104) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3277139) (lf 1098959680723976212) (lf 5033271307)) (node (lf 33538124849165) (lf 1080949679992307728) (lf 945863679793578052) (lf 33538124849165)) (node (lf 131405532684431) (lf 7600896323561772761134) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 12819300408) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465171) (lf 92369915805712) (lf 1062957271447273508) (lf 29139004465171)) (node (lf 93091568025198314593222676) (lf 6346436651858344083484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254355) (lf 1135030259721961524) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577896681) (lf 1004417079266902084) (lf 16577896681) (lf 16577896681))) (node (node (lf 85837127663780156267462668) (lf 837764099630121004) (lf 8707854088174666743850) (lf 85837127663780156267462668)) (node (lf 35738221912093) (lf 981870486714220572) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 1080987063388209236) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1099008066416705644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368103) (lf 107214866645050) (lf 129757942218856) (lf 1368103)) (node (lf 5973254153) (lf 8043744278822639026216) (lf 5973254153) (lf 5973254153)) (node (lf 1908841) (lf 122605478903828) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 6789149493632830849036) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 8560199054298754662412) (lf 1335435)) (node (lf 22542605918217) (lf 1080969471201902627) (lf 1098976173398622258) (lf 22542605918217)) (node (lf 13893197963) (lf 1135001672419278892) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1062954525352886292) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 3375457) (lf 91265370996772) (lf 95118293049483)) (node (lf 131403384938639) (lf 95663149137936) (lf 990907372917162066) (lf 131403384938639)) (node (lf 16175079633) (lf 1135002771931168814) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 1826904) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1499287) (lf 123158389325840) (lf 101166210285606) (lf 1499287)) (node (lf 35737953558581) (lf 8855211860285916020764) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961290) (lf 1008908577555513402) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255266875) (lf 1044943972181205062) (lf 8255266875) (lf 8255266875))) (node (node (lf 188431) (lf 837765199141748782) (lf 13153894460) (lf 188431)) (node (lf 11806492703664705568800) (lf 8043555127638289121320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 12818907144) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 747672308961034248) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 97866467393556) (lf 10000343173)) (node (lf 127554691580040) (lf 123156241842260) (lf 9003002001051137835064) (lf 127554691580040)) (node (lf 15906513093) (lf 9298023798844391161900) (lf 15906513093) (lf 15906513093)) (node (lf 139104396091627) (lf 122608834625572) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 3285391) (lf 15570108452) (lf 11745222791)) (node (lf 133603213598867) (lf 100061195714576) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970954113218) (lf 963872580610506804) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 882803389875388466) (lf 16846315731) (lf 16846315731))) (node (node (lf 101165808402580) (lf 85767544397852) (lf 8560118003799113007142) (lf 101165808402580)) (node (lf 33539064422427) (lf 981870486713958428) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057755) (lf 8855401031261475225664) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 1099000918181838922) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 134153572876356) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 1008898681950601256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 74773166751752) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8117396129536604045320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 7748434233061047418900) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 1135030264486920288) (lf 120952453791804) (lf 6862972516324592599178)) (node (lf 44535523139655) (lf 9298239971626505338924) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007368016167084) (lf 1099000915765919782) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5570453523) (lf 3416479) (lf 990893079265738788) (lf 5570453523)) (node (lf 33538930286629) (lf 1135020364117164048) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 1135020364117164084) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896951) (lf 6376063036) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698111115) (lf 927833893154439208) (lf 101166478721066) (lf 14698111115)) (node (lf 35738222026797) (lf 7896071240443822080028) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 8855419053356566134862) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 1062972121699680338) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 352291) (lf 864791194952532022) (lf 14093582418) (lf 352291)) (node (lf 7047012421) (lf 8265006128515753967656) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 1004411577950584844) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 990866690986934280) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11476770955) (lf 3424597) (lf 9002893894868871446548) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 92362466721808) (lf 990899676335767620) (lf 11068532865973856059404)) (node (lf 8781650092566125265038) (lf 9297996778346138517550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 778300) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801187861) (lf 107214061027344) (lf 1098987168514752548) (lf 46732801187861)) (node (lf 65424767508519) (lf 7084306414808068325404) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 7896071254737473241142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248985273) (lf 122608700555332) (lf 17248985273) (lf 17248985273))) (node (node (lf 121506572230797) (lf 927836092177694764) (lf 108863597101106) (lf 121506572230797)) (node (lf 68723570810925) (lf 8043744272225569259548) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800657) (lf 9298140915524447191126) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105567) (lf 7231754255613330292744) (lf 2105567) (lf 2105567))) (node (node (lf 30239724199943) (lf 1008913531397734458) (lf 7231952437086679138354) (lf 30239724199943)) (node (lf 7047094281) (lf 8855419032465845207080) (lf 7047094281) (lf 7047094281)) (node (lf 7584161833) (lf 14966489108) (lf 7584161833) (lf 7584161833)) (node (lf 3309861) (lf 9395732492) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 127552744914956) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 105558753935395) (lf 936846584397135922) (lf 127005338443943)) (node (lf 12101532535098593296392) (lf 7084333445201925619756) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16175145129) (lf 882786897200971796) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624369291) (lf 3359067) (lf 8707809040083765051412) (lf 13624369291)) (node (lf 129753983303820) (lf 1080956277062172688) (lf 8707908145663846449220) (lf 129753983303820)) (node (lf 5436465169) (lf 8855301942174068244526) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 13289119814) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83418980840616371454885892) (lf 107214866432016) (lf 120952453791780) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 9297915703657241051164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 8265105215404137693238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 1099000917779185732) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 8117288054694580748428) (lf 963877534184423468) (lf 129754318340146) (lf 8117288054694580748428)) (node (lf 516151) (lf 8855446047466539712540) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 9298239996915272777818) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 666607515668217864) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3178809) (lf 801722100888141844) (lf 1089541)) (node (lf 31338833158153) (lf 113262784577614) (lf 990893079265771576) (lf 31338833158153)) (node (lf 14027415749) (lf 7084387488397454164012) (lf 14027415749) (lf 14027415749)) (node (lf 15772246187) (lf 93464864047140) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988677) (lf 3514795) (lf 93462515236900) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 100059182432272) (lf 1098999263142838360) (lf 8781505959233624260750)) (node (lf 63228026200147) (lf 9298167915131978907694) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011731804368) (lf 15570108511) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429642887) (lf 774708756574732316) (lf 115459861659686) (lf 14429642887)) (node (lf 12953526455) (lf 7600842270470639566876) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439131) (lf 927847081992372288) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 936859785985917002) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 95668451049518) (lf 14764703804) (lf 1319055)) (node (lf 1597507) (lf 7084333443002902364200) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 882780300131205128) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 9127297032) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 882786900221427845) (lf 3178821) (lf 111060607123476) (lf 882786900221427845)) (node (lf 32438747504683) (lf 1008923977362178134) (lf 990899676335603772) (lf 32438747504683)) (node (lf 15906611397) (lf 1008900880974118956) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 14965997604) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 3506545) (lf 882803388063301668) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 927847081589604368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369477) (lf 927847081589604404) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329415253) (lf 936853738202202168) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946378259) (lf 981874339434151964) (lf 1044926379994873894) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 7084369465202851627036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 9298167925027583557696) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 122609505861712) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346513) (lf 5637693492) (lf 127556637229126) (lf 4362346513)) (node (lf 5302181895) (lf 7896026211044618059816) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 860268902083624972) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1044909887320457224) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751602697) (lf 3359055) (lf 7674674278363839266836) (lf 2751602697)) (node (lf 1417261) (lf 85765396856848) (lf 1098999263142838332) (lf 1417261)) (node (lf 114912858300559) (lf 1008901980485484590) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 909820589593149482) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 3383707) (lf 120952453562404) (lf 12013723795)) (node (lf 64325255864341) (lf 138546787287056) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 138546787287092) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 129757338239036) (lf 2023639) (lf 2023639))) (node (node (lf 51129237020685) (lf 1080956280485314600) (lf 120957688315946) (lf 51129237020685)) (node (lf 68723570860085) (lf 927827290783072284) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 981902372551442516) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 129755190755416) (lf 1056887) (lf 1056887))) (node (node (lf 29140078370853) (lf 1008906383028650038) (lf 14764703832) (lf 29140078370853)) (node (lf 7047159879) (lf 8265069178910537269288) (lf 7047159879) (lf 7047159879)) (node (lf 15638257831) (lf 122604942458892) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 747674506507878412) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 7305793435686459179020) (lf 1335429)) (node (lf 6715398561535624495238) (lf 963877535526600768) (lf 7305793456577180106802) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 837764092583641132) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 936853735786283028) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3539291) (lf 9003001981259928535060) (lf 15944059559947)) (node (lf 25841409253391) (lf 94563637493776) (lf 8707800060372300988486) (lf 25841409253391)) (node (lf 7584096337) (lf 8265069182209072152622) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323209296) (lf 13556768842) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 85771907383428) (lf 107215269134352) (lf 1098999263142838308) (lf 85771907383428)) (node (lf 101717107859607) (lf 6862963500321660567580) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 8043645209526441345082) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 936857580520210502) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489035404) (lf 1008913530458210348) (lf 108863999754296) (lf 990879889489035404)) (node (lf 1564855) (lf 774711498374479912) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005126304) (lf 860264503768612872) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 828737101985251336) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 936830091722522644) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 1008919579315667022) (lf 882806687940509752) (lf 10920940896786378440712)) (node (lf 14832722117) (lf 8855274919476792344620) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930661) (lf 122607492284452) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973579) (lf 3309923) (lf 491556) (lf 1140973579)) (node (lf 63225610018867) (lf 5637570576) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438002440724053245970) (lf 927841584031383604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 16376127604) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416376969) (lf 89620667072540) (lf 129753513033766) (lf 12416376969)) (node (lf 1515703) (lf 9297942725255005323292) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675210) (lf 9298086860234290741312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1004418179181199434) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 981880387217866798) (lf 108864805060676) (lf 1269903)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1004411577682149384) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 115457848393736) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 120956211920916) (lf 10134560903)) (node (lf 96218878664843) (lf 1008926174237950042) (lf 108857557303356) (lf 96218878664843)) (node (lf 1062970472298791108) (lf 8855401020266358947884) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980517101) (lf 129757338239012) (lf 16980517101) (lf 16980517101))) (node (node (lf 10035389081661512728588) (lf 3342709) (lf 990889780730806308) (lf 10035389081661512728588)) (node (lf 64325255864371) (lf 1008911876090232848) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 1008911876090232884) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724904574675183108148) (lf 107758515421244) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 8707745999584586399782) (lf 10537361555)) (node (lf 138001260044443) (lf 837755298235498524) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492374438441861204) (lf 1008919572671791182) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245789) (lf 1098992671106433104) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12953329821) (lf 131952334995508) (lf 129755928952906) (lf 12953329821)) (node (lf 1035945575865442498) (lf 7896044225443127574568) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 765688908842614796) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 8560172030501967134728) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92368171745412) (lf 3539279) (lf 936830091722719252) (lf 92368171745412)) (node (lf 33538124898317) (lf 85767544340496) (lf 936856480538820676) (lf 33538124898317)) (node (lf 131405532717255) (lf 819750795330633774) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 990885382885965866) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 107215269134371) (lf 945863679390810148) (lf 14161436819)) (node (lf 64324987297813) (lf 1080987063388209168) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 1080983764853276724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 1004411581708681284) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 94568939159596) (lf 828755793951522858) (lf 85837127537679366701088780)) (node (lf 35738221977645) (lf 8855364982673246896156) (lf 35738221977645) (lf 35738221977645)) (node (lf 778327) (lf 1008926169741606996) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1062970465587028060) (lf 1007711) (lf 1007711))) (node (node (lf 88255274378863047984037892) (lf 878307492936286266) (lf 127558113624156) (lf 88255274378863047984037892)) (node (lf 7047094341) (lf 1008898681950863400) (lf 7047094341) (lf 7047094341)) (node (lf 16577781927) (lf 1062926485121916940) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 1044912086343516172) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 891789697939456012) (lf 1335431)) (node (lf 8486322024707295297670) (lf 981891934036115520) (lf 9002893911361545863218) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 981879282806980652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 81370236518420) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997286160605194) (lf 3293533) (lf 91263491948580) (lf 9887652997286160605194)) (node (lf 96218744414351) (lf 837765192095219728) (lf 8560280153176907939914) (lf 96218744414351)) (node (lf 15101206735) (lf 981880382318870574) (lf 15101206735) (lf 15101206735)) (node (lf 132507192074449) (lf 14094426194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 117660831105040) (lf 765703200144965670) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7895981168451274506268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 7896134307331279798330) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 108858027212870) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 1135014320024813612) (lf 127555697705016) (lf 221207)) (node (lf 11806492703664705601592) (lf 7600833269868454576168) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942187) (lf 74773166325768) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 1044909887320260616) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 91269397528596) (lf 4630683653)) (node (lf 128105521160329) (lf 117660831105108) (lf 945857082723811384) (lf 128105521160329)) (node (lf 14832722061) (lf 8043645201829859950636) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314407980) (lf 14965768228) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301985295) (lf 3260781) (lf 14093533220) (lf 5301985295)) (node (lf 102816619585683) (lf 131948911951888) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 1135007169977434164) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 97862910705714) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416458889) (lf 878307490923020316) (lf 7231952430489609371686) (lf 12416458889)) (node (lf 1515689) (lf 927827290380206108) (lf 1515689) (lf 1515689)) (node (lf 9224371956382669815962) (lf 1080969471202066496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 990902975072010314) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564823) (lf 1008913530592428078) (lf 120959433146436) (lf 1564823)) (node (lf 1728707) (lf 927833887449972776) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1004417075240370184) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 129751499767816) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 801722101559345172) (lf 13355835527)) (node (lf 102816082649227) (lf 1135026965952036954) (lf 1098992666072973372) (lf 102816082649227)) (node (lf 1062970471896088716) (lf 9298140892434703007788) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104127590573) (lf 882796792805621798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 3219847) (lf 882806686598234148) (lf 1543675923)) (node (lf 29140480991253) (lf 981897974504865808) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 981897974504865844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 122609103093820) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 837761900606865448) (lf 8560280133385698639910) (lf 12550627475)) (node (lf 1126004372998013082) (lf 9297996768450533867548) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890977949) (lf 8265105228598277226574) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 990907373118521426) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075617) (lf 138546787147828) (lf 127557308317776) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 864783493069537320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 76972189777932) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 936823495189987336) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033517067) (lf 3293523) (lf 7748515297854340235284) (lf 5033517067)) (node (lf 59927477723173) (lf 1134992876326060048) (lf 8117513256112264724548) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 837765193840148526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 12348809272) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 94568939094032) (lf 1098986069003108388) (lf 46731190509587)) (node (lf 1499191) (lf 6420223628153316507676) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1135039055815114804) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 945863680263340100) (lf 16577896633) (lf 16577896633))) (node (node (lf 85837127663781805736230924) (lf 878304193461829676) (lf 101167015591986) (lf 85837127663781805736230924)) (node (lf 68723839311917) (lf 1008892084881096732) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 1135030259721961556) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 5460866824533992112136) (lf 2105595) (lf 2105595))) (node (node (lf 30239724216359) (lf 981886984287633466) (lf 134155988795496) (lf 30239724216359)) (node (lf 7046995977) (lf 8265105207707556298792) (lf 7046995977) (lf 7046995977)) (node (lf 7584161895) (lf 860280997248581652) (lf 7584161895) (lf 7584161895)) (node (lf 3195173) (lf 8560036924712169029644) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3227955) (lf 1044912086343942156) (lf 1597579)) (node (lf 57727112241189) (lf 1080969474624847936) (lf 9003001997752602951730) (lf 57727112241189)) (node (lf 15772377291) (lf 6863008545114027376684) (lf 15772377291) (lf 15772377291)) (node (lf 16040943819) (lf 1062930883168428052) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3408225) (lf 990883183660941348) (lf 10537246859)) (node (lf 855780147877691534) (lf 981880382318559248) (lf 1062964968028831826) (lf 855780147877691534)) (node (lf 131956429430990) (lf 8265105211006091182126) (lf 131956429430990) (lf 131956429430990)) (node (lf 9445818464107210014928) (lf 14765514844) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1761431) (lf 131952334995472) (lf 11140562982) (lf 1761431)) (node (lf 31339772813353) (lf 9297933718055750565916) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 1080966172667183162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1062958376529264710) (lf 8255135803) (lf 8255135803))) (node (node (lf 778255) (lf 878304193596047406) (lf 13288128572) (lf 778255)) (node (lf 106115624272032) (lf 8264916056523206393896) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990885) (lf 860288693024784392) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 747672310840082440) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 101165002326036) (lf 13221568645)) (node (lf 1044936279962468488) (lf 123151745450051) (lf 891820483057057852) (lf 1044936279962468488)) (node (lf 14027366541) (lf 927836086876094508) (lf 14027366541) (lf 14027366541)) (node (lf 16175177963) (lf 111057050353700) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706439) (lf 3375473) (lf 15838576676) (lf 13892706439)) (node (lf 837769598262853778) (lf 1008906378532012048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 981902380672499858) (lf 981886979388424244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 936853737799548978) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165137297544) (lf 89620667334684) (lf 882796790993616934) (lf 101165137297544)) (node (lf 67624059232299) (lf 1008892084880834588) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 9298122889031309770816) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 945870283775557712) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1318945) (lf 102265520603188) (lf 114362497499206) (lf 1318945)) (node (lf 15369543813) (lf 1080956277062271016) (lf 15369543813) (lf 15369543813)) (node (lf 7047258181) (lf 122604674023432) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 8560117987306438590472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 801722103438393364) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 1135039058432458864) (lf 127550328864828) (lf 8633913991695816810658)) (node (lf 100949364644900102929465358) (lf 837765192095268910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 12819185706) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3473789) (lf 1044936275599491108) (lf 10134659219)) (node (lf 33538930286613) (lf 117653516222480) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 117653516222516) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798647) (lf 14965997628) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 963862690173468712) (lf 11408998442) (lf 14698373275)) (node (lf 35738222026781) (lf 8043645193033766928412) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386013) (lf 9298140911126400680014) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606910172) (lf 1099000918718709842) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 417827) (lf 878307492667850806) (lf 120960372670546) (lf 417827)) (node (lf 4765294601) (lf 8855301938875533361192) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 909804096918732812) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 1044909887320686600) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624254603) (lf 3359063) (lf 9002902902068126203924) (lf 13624254603)) (node (lf 130303739125901) (lf 864783491727163408) (lf 1044942872669519940) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 7600923345159537033262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1826876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836931262867980292) (lf 10939170832) (lf 114355115524132) (lf 10182836931262867980292)) (node (lf 65424767508503) (lf 756690504942682140) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 9298023804341949300790) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580601) (lf 990899676537126980) (lf 16443580601) (lf 16443580601))) (node (node (lf 88521223348365) (lf 927848737165393964) (lf 114361155321906) (lf 88521223348365)) (node (lf 68723570810909) (lf 8265105201110486532124) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471084095537232) (lf 8855446079352376918102) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105535) (lf 630578720528236552) (lf 2105535) (lf 2105535))) (node (node (lf 56628540203047) (lf 1080966176089964602) (lf 828760193877082162) (lf 56628540203047)) (node (lf 7047159817) (lf 8855446054063609479208) (lf 7047159817) (lf 7047159817)) (node (lf 16175145191) (lf 860285395295158292) (lf 16175145191) (lf 16175145191)) (node (lf 3326245) (lf 107761535320076) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p34783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a9edc6730d414f660a98184a7af213446653d5839e0e8a9e9c1d307454f4696888cca79f01549e48212a79b18f432485b6853b1e5414e81bca79701742f883d6a79302f405c8024a78f0e3c374811d06294f162b587a30b05401682791a702ca401283bd3c50992138c26f9076a7870d7c9e153c5a78a135c2699078a78b420c275927489830edc26053c38a924eca9e0c1c306be4efe0a48170a77b07149ddc8a902e21fa642287e8a767072c9d94fc5829a1c7c251851e9f131c9c1a945878ad6161a1e0c03f07813e1e337866d0b6d3e061c7811d06213dee69b8d3d094635027bbcf7b1f0205a40b58f769f033e240b28f809ef73e1c7bd81671f894ee63bc87810eb1130636084c0a76f054404e8184a76b1e9c328875aa3cb46f482a84d523c9130607784c0a76715ac3d1858326864b2a9d8c3b50c4e16da1aac38d06a94ebe0d181ad02714eb69cf93ab839a06b40c453a981ca130a9d3c5ef274b014410a53a38aea15dc25e45ef8bde17ac3ca53a1849a0d4a159c1df05654e7e0e68138a73b09ec7f4539b876e039426053998e4e0d5299bc7a7266d4e5e1db84c0a72b047418b5393876617941e952e783c2179c1084813a5ce204a9c8c0b305290d5e1c68356a71f0e343938356a71b054c0c5538b8c4e022413142a587220a929c4cff91ffa09c4804538785424e1633d86770b6d4a560ee8073049549fe94a927f07d649aa94ac3f707be4a52232c42508ca11629c1c7810eee1c2a9c0c7990e894dfe08f8506a5db0eb430a92ed26f14df60199376a6f7068c0d6813aa6f3077403b824aa6ef17141de484d913621329bac1a3035a05029b9d30702094b4644d87de915b16942d38732901b17c4968480381fa05c23eac7ab0ebd1b7624a81c90f3e15ac333838901660ce444e88a311ce23143f5881311ca1f54461936f052a033c068868d0d1e09142ee804900e600a430885bb0496203c406889b11a21f0c4568803000e166410081130dba06843ba81450e1e0d5a9b8c7b703ae0e8a9b7c667071202cc149536d91b62374460536b8f560e8a1cdc79b0706072c1bb839aa6d31e741cc53678ad61e7c24a8584a5e7170c979536590161fd23edc1430fb54d8e9a887a50f29207637c87010f29050e46a881c827f04fc0d28142860f0e1c183533f87064cfa9b0c3b300ae03041eb42bb804a4b6415d8314a6bf239c409535d8ad616140b7935b913e4d6646e87e2a6af074c9aac11f02814d4e3cf856b0cca118434792e710cd4d4639187210b6d4d3e85a9125043a3eb2109c1e104254b460f092d0874b0e2c1d2534d8332033a9a5c7250aba1d7a9a4c14b0a414d1e333868e88f715e4060847aa68b15ac0e5933f0b0a4d0e42088a5914e22929a0c38706424cfe0e5839ca67b010406f8024a6771c7c0a68346a6730e3439793378cda1e5299ac575071a1cc43ca418f8d8203bc161418d831a068c0c753298b324ca431c53338b8207c23e4c7f711ae1f22998c6730d494cbe175827703e51c3639387948e131c343bc8708a65b22d43fc532b8e7218e2994c8b311aa22aa993c73909d21b42992c1d9006209e40f9532384f24c86342931f8c1e18d298ec61104e618d23eec1d302791f060e6813c8203212c3e087dd02014c6e055817902fe06f245ac8d111694c663e088cb0da14c5e379812906294c4603d9310a62b0fbc91c485b90b62354423531390b623543fa41ef8066077413585cd03dd4c4603c930f826204ac0de530d8b9200dc27583bc820f135c06d8106a617172c17781f2a6131bcc0948506a60f1fec982c8bd0fb94c0e42d88d50f954c0637a86fb0f294bfe24c92fd8ce21a9297dc67305494be639285328c7701f405545918ae6164231bc5e704660c3c02c82148b2718ec2c986368d5304cc09681bc8d471a8c3bd86a8a5ef183c31c40df81c2037c0de447b8cfa11ea151c39105451d8e2bc867d08fd1d863b087770ec54b0e0f292c2a5eb15e423d52ef8eea1a3c47292e791ce22fa428c8d510b51eee3dd8850818b4bbc97a80c500564b9a405c8d510154bd6014802b1fd14bce39d863890eb047c0de48538f8221d23dec7bd10a54bc642f88d110e54bbe016802b21614bb620987c5101d4bae31c92e990b6235445948638f321a3a14fc391053d1f163e28862a5cf10fc85a480191aa2002413c80111aa209a972c3b10781207e40f88d110194b8e072810ea5c3034c96fc8a325bb23143ea52db8246049c01252d9824a048401252d78236046401243a387160e8a96ac72502aa14ca969c0b301a14b4602e8214a59f15d424c841908f54b3641688e711b14b2e1c1839aa593038c16152c79ff209e48b54d0f9fd242fc616c273214930ae687836f06b630ac616853b1851343e9638d0f06c630dc29d8c389a1f344429d8d0ea58f30cc962c3631a154b0e07186b705854b060e6811d02814afe0f080190b52085a95ec1a7035e062a95dc3dd07ee0fcc7e950e183b207ba869d0d324064aec87582cb2419434e87082e105920b7486952b9a5720b8416e90c0a5770b3c17290c4a56f42bc16c9178a4074adc870d0e105aa0bac86150e1a1c20b4490152b9a15a0bac8cd52b7a1aa47ec16c9228a56b46ac34291a8a5671dfc3be92b180aa01640de52af8082043a956c27b04e23fe2955c27104ee4292954c1cb0731) (ReplayFast.packedGroup 6 0x50f60e9943c828f051c0b85413838a125404993672826228c0cc92dd019d4c9e32685b68dbf14441e286698dc2045c27e42b38e2e05241c2854b0f3607142b5889d113e20b49ac88cb06920d1c0b881730e8e1d1499380730c221ab406c86351166202c0a1859904920acc36f86691155514624a940ea89f047418a544d816a11841f5868ea8971edc0eb943ca89302cca23d2cb282e033aa22c72b02ae0af41ac5443849a0a8aa20d41b280a1a32a1fc15f0a6950f619883a491c71fa4471543b829a1c7c1a45439834e06d409d543780a2084a9f0d3e108254d369a68172a86b179c1095433a82e4b2a2b1c1d10ac6163a9cec1d1273950c60aa8534a85f019c068542d82961514a15c7150a4150a620c8534a84f171c13c9325284b4cb431c5413838a504aa11c41d0115508620c847aa83f10640af87310a691a463c485088d171a443b4868aa83b0714209541b838650663d092caa82f1f5c42054158f464b2aa09d36726b605caa08c64f25fd503e3d192cb281b4d0c209540b816a4e9aa04c8c30d1d501e33283c508c1501642188c8a8074fe42c35401809e01ba9ffc14b0e2a4ff6251851ea7f7104c9fcc8a5118d4fde43387d2a7eb19cc15153f38cfa0a8a9f8c66b0529479683b91e4a7df3ec47d484df1f714fb606893eba6d21a3a9f4c85310954f9e38a851ea7cb4db43a353e3836a05029f0c74727bf232c44f53cfa6ce4e9e96f80d0a743089485e539d8ac2163a9cac7c71139013e026804f03794e463e187f0a5c312549709366a70f06844575377819e1a349b4c7d911914d76338847ca6a719c434f5349816a03429a2d0b10b9243029a0c79b0a96160a99bc673054120d641a88a8a66703bc36082c4a657002400a810ea64f1d142e187468dbb0e3436e429d87220a7298dc041263511961da846485770e3c15d530b871e4e52976c391270d4b4e0f093a6a55307149ae4fc583c24f3a476c5c3264d23ae2e1932a91d30e0c9a248e789124d4a472c56d1f892376391933691b701dc97648d784ee4e7246ac3892721234e1c893a091a30e0c9b448c587524dda453c56d2691226e01a930a911b076499948458f464d021cec03b00dd07ae0ec81ea85270e0c1ce424b87120a4a0eec1dd049509260ee8248882f0eb420b4585838e4b4a209c56b0b090c261c383088403076c100429587120a5215ac3ad082507c60ec81f083db07640f641f383b207ca0efc1df056912be1c192a887330e0c1cc439787060e5a1cac38307290ef61d483bc87930ebc25743ab87560f22255c3af095512ce1d784b2895b0ebc25645218ada148222fc57108bd14762b6851c908721144214835908a20d240dc84510351f6642287d88343229c0d047e7914e1f9a436c8a710d920de453888c8faf229c3eb4007906e001a3ffc8370ffd1f4641b87d08f87226c3e148979136225a3e7c89b0f9d21de44d887691872314461486b918a21aa42cc8c510b1205e4628816900f2314403487d91a621f2410c8d31041220e469888290af234c42b48cb91ba236a444c8dd111121ee46e887a905f2374417481191ba2042455c8e711551f1e47387c6910f239c443487f91ce21fa433c8e710cd20b6473882c9047239c41148bd917a232a44ac8bd112920ae45e882a91272344449485f91a2217a3e6c8d10f9920a646b88288b3323542cc47b991aa1ee2438c8d510e11dd64768774916323a43ba48af91d61dd2455c8e50ee9166645585988fe722c42cc47f1915e16620d0c7f303411fbe3f881a08fd71fbc0d047c78fd60682003c7c7000d1f0e3e180068f7f1efc00347b98f72001a3f1c1c50ad6161444f88dd0fc605240b888db0e2e1d1444e88e7105a0b6c1a3532f83b2170c9974345870a0d121a3c385068d0d261c283488a3f15b428f44f98ade13e227dc56f09f513f62b784fc88c315c42304411875a104220ac3ad0829103e1d6840e89630ebc25845838ad6160a2bfc56b0afd16062b58580a78b072c9e24f89871a3e221e0c3b107814be62ba92f8a74b07849d2537f8aee4dfa9d8c1e327614e661c69398a7530edc9d4536783924d9a99fc7a3267d4de630a9378a61b0ea498653258b8e4c9299dc38526754bee1c892faa7bb174c97252d58aba4b52150c39105410a9e1c882a688ff15e423f425d83c60972130c1e304c1097e0f1825e8a5f15d42974425876a1092964c1e5259111e62bc847888ef15e423b447d8af211f2189c38f06250c5e1c7831686330e3c18c44bd876e12f21acc38d06b10d4e1c6835286a30e341a8421583c20852108c1e10421085e0f0821684c7078c13142bf83ca0afa161c1e5058512fe1db84be841f078410743d587660f52285c5770a1514262bb85088a0f15dc2834311871e0c4218ac38f06290b1e0f282c68583079416042c583ca0b12132c1e304c90f5e1d983d687a70ecc1e943cf87660f3a1e8c3b307a1130e1db84c28a0715dc28145058aee14121d0c38b07410e7e1c5839e8b1b15cc2c652cf8ce24b3a29bc5750a6d14ce2ba85328a6315d429845358aea14d22c5c5730b1516262b985888b1f15cc2c753cb87664f2a9e3c32f278d4e8e1db93a2a717078c9c5536b839e4daa984c5772611063e0f2818ea62f0e3c98b463783c218da3f6c7ed03411f7e44d87df020920164698804904b234c41253d7a7ae)) (q (ReplayFast.packedGroup 6 0x22f436755db8d6a4e6a782c015042d3aee1c6838f1e0a56b475d55d980fa0992aebc073012957563c3838d0f220e3c1c882672baa1694314821700260972aeac38d0722099c136825f1cbd574e2d28216aba30e341c895cf8c4e02241324f3f88ba3d2428b8f3e9c1f3d240b38e0eab9b031c74855bb8b7a0b6c35695baab970e3c1c895c98be2017410b55c78b4a004c10b55c58b8e07cc99692f6aa7301d4a9c8098ab8701d4adc55c180a60f52adfc075013156f642683bcab77138c36755b98ffa1f3c04c55b7871a0e3cadac0ef0d820b1a40fc04527b90776000800303ba207c0ef55b38d4e111435055b1871a0e44acd55af871a0e44a3c53d1820a4f44367545b836e06a4a2d55ad8d6e0b02ad5c35f198956a60398098ab4f1cd436c55a58f9a1fe2ad1c04528ed56860c192aeab3f1ad43ab86d8ab3b2cd459983611685566e03e825ca6e700d49b955998bca0f521e4c6af01ba0f229b9d37303e1565e0f995958d9e564e45e87faab230114972558f8bb20f02ac6c6ad0d9d562e5dc8321199156262e983c0ab0f1ad49d455858a262ee2ac1d2df2aa556061c783912aff0144107557d8cce1a32ab7c49b2add55ee1b988d0aaf30e1438b88aaaaef0d8408b86e105560c7418388d11047208c41c55758f42511e0e39446a947078c0f082a0a46b1eb430386a0a1b31afca5147478e2e1d1a833d067246a0bbc86c54e7804a4f24a73557385460a9412882070b6d55c633384930d1d55be3d98590aadb069c97a556b835a14daab4c11f027554463bc87890d4122160e480b52a22161a43fc0b5110a21fc435889d08c21da4aa9556783a60e7a3e4c7c903e155960af87310a65558e3d78706aaaf1ebcaab5561a82e0a4aaafc1492abb1c5c1a3555b8abe556aa7bc1d729ed556e3d4865b0ebd55663cd853d0825555e0e8858caaab1e8caa952b38ef64acc15254c58392122ca625553839212442c343098dc2045c184555186660e7aa3ec381048e51f2aa7d1c707be46e2aa6c54b17e5552e11390bcaa9342fc11491f4aa8f3e948cb822b21591f9646187e4a67b01f40f1933caa8b15142a18d76aa87401c13c90bcaa83550462b853f163d550629e854b163154fe85c91eb04f2400a0a7c71527c103b60a7818481d303b407481bcaa7b17f4203553b83164e340a88262aa73151420a5537871a054c0de553582a60d5a20fc155083e14d2a99c67d018211f2a98c26b1c51508e0a880bb284554be8578ffd04d6457aa7dc11729f550ee1ae8247287554b6a8390d2aa570d24a9592caa82b091c1ae871f029a50541a4952b905e20eaa94c07d2a4f1874130552583965052a91c1532731200e0a58543100550fe210815f287e0d5a9a6c1c10fae1f9c9a65521816a0704245951fa90e547696f80cea6ef1e7c0e49376a96b52d4067551b807602aaa89d51302b20afaa8cc049040153f633e94fcaa2f0a7c0da8318aa27063ca8982c0aa2b1c543a355138d7e14caa88c45f2a1f21ac451550d81524e32a85c2ab267554261558346aa0f038c15f5505823e14229efd3df0e894f863cd93e0aa074f241525501876e0ed429854ff855645e2a7ec0c1054953b6123936f29da0d22a7dc6e1060d53e6167933a884310840ae8534a97319943e987d710ce231ca5c54f5883253d2847c6c901fa423a27ec4fd10d153de3db858ea7ef4fdc06854f58eee1deca79c53529e306bc97a54ef91c605caa76c82f102953ae020863aa9d3010405547e38a961f8aa73c24f0545539641b88328f8b052c28f45db88c2117c2ed87c50829538e10182a5036a0c5aa70c5f100ba0f52a6fc24d27e703049f954dd8fa2213a3e1c7c3101d051e07a8146a9b701840fa85f5048152961c694a4a9b300f40278024a9af498483984eb248953569ef8582a9a71c94a1454d1823a04f2a07c1cb281d50fe130825d0c4e50faa67c883114153360e6818aa997222444f54c9a59605cca63c7e71081531605a80cea6ef199405a9376a987476413b90b4a983468480082752169158e3d48562a97f1e9c3289330a97b1e0ca21547b829251eaa5dc14f02a20092a3dc36d28f552e623083e70d1d52de0aa818aa96b4b743f754b38bfa019c9f654b182a64e3aa4cc66701662274451935f25ba230c9b79499019d52be3bc87810ebd52b63e888baa9571c9c3af54a9848e457aa53c6eb0f295296395835529471aec3ca549f839e527aa50d2e508ad527e3da83a2a93b19ac125549b839a4e32a4bc0a9292d5266139868ca92f196c14547f1908222942c347c58f8a1fc2a4ac0330131524e3128264a9231cbc1ab548f8166199c9bb548d86f21e7496542b386da0acaa45c0b3019d522633e9442a90f152ca42c79b0825520e3d593d2a903228c46192dd113a4d7c0598667268e235411280d0a8af0de4a2b547f8f060d5aa3ec14928f71c5c1a454798c3a097aa3bc5d925c921d62bb8874a73b1ecc9ce54758f3a51ce965874728e3232c41d485990b2228aa37c10d02160092a08c7a7282113f644184fca8db0554a145403a8061a32a35c40b08bd51063d094408cef0a7c152867704c551a63ff884ea8cf4b7c2c35465a6be1f4aa31c1b5027151860ea858ca8bf12742c4545da5b20c5aa2dc31b0271516605b8460a827152ca0954578386152ca2854558f6a50f2a29c7310a6d) (q (ReplayFast.packedGroup 6 0x2e2ab0ec26f02d60262b0dc5452c33152c6b756178036043ab0ac4a31a9d584e1ee8e849b0f361c29f8d88a9bb0ef4a6e8098a64310ec7884e5d8b763d4472e932108ba584645988510569583e0b187350acd583630e82629c4b38949e58e3cac171adc0ff53c583961e8c1499343278957be2bb85752bdd57f600692e4a8cf122c05a81c928ce0342792d5fd0efa1e2c381451b9ece3be228cc51b0a324e1a72ec5770af239749e58f24ac130114b03c5d725c957f67548dfd2b4657f2b02c4cd1d09580e30e865cac031adcaffc0e3058957f674283f31d3937362e68dccabf709ccad494dd11892df628b8b6b078a2df23dfc7bf10be0ad2afcc85b118957de307887310a6217c425841500022312afac60f0a2e103aaf7c4bf274600342cf92e4a6334c6442555e1837215dc3c5857927960f3c18b85a7058536961398da4abab15cc2ba8b7b1ae614fc6bb55cd8112189c21243af8d6e0b12080c02f01b60ebc26a810126f9572e00980aaab7b196c3ac4f0d80723c32a4ec0b72939569e0e2959fa73a104aa9ccd31281e35a2a8cc64f0d4135f62bb85750a7a151c6b34d6d8aee15d46b6853b1af953263d08665038e1234a39d2eb052550263cf849526ce4e769fc868e8f9b1f343df52eba81220fa95fd4710e893d9e2bb85751ecd4a5635a93a29ecf039425f4f4f85de07c27a4c05307a13cc63cd874a9d832dec738c53d16e939b63ce871528e539ae24e939c9cd3078411d47db8f5a1c2a386c7a70e190cae195831683bf036435682db020a1f6c0ef4e2184f2226a70ec86510a21ffc45990e10c6a086434086089c1f0bac13a81f29bff1c94297409580ea025215ac0750c1e0ad26f6c61104e64a526ecc5dd2a31375618582c29b9b00e40f94dc780ea183c97582b48287037416881df028607ca655c7fd109a317e01c85cd077907ee09d8237027907e63d184128287050c3fa41db83b607e40fd93908f73070ca6442b181ba1abc25840ff81fe39ea0ffc75703fb175436c40ff9c523aec0d481b1195637646ea8dc7030a00e42e682d11bda07cc3fa87fd0ffe4b4406c83a91e1237fc07f81fd067607fc6e641fd8752363c0ed838d0722317c0fe87b900e2579a0ffcd8f03b60e341c8838b05620d7c63081ff03fa1fcc3dc860b00e2099207fc0d901fd37fe1c6838b181e30441af8b0a9bdb099c13482771b9a56bc6f64cab9c523aec6558e809bef0be41924db39c1e07ca655c38d195636cc6ff82d119760cec6fb4db3871a0e2c1748cbb19920d741af8c1301522ce2655ccab1bfe138476046398c2218e2655c2d1195637dc26a84eb09ce13846d985cd007238847b3827703e61fe445a8e1c9ccb0d846084db39b6639c47348e6d1cc71754acf4e1d8c1e3872710ce212ba23cc2710ce6d086e399270ece6b0c721cd4731859d0b5a1b647574df78b9a00e46fb95b11b66398c1338e1d0c1616742d681f30ff222d497986392b4e3882655c2d106760e341c78cab1b1e0be473a838d071e32ac6c7839118be07dc19b8bb29e7f0de46184f278c560a0a78fc0e5255d3c261c6838f071632ac656835f16613aee71482a91e1217342e58eba9e133a047758df92b6e3c2427582ef261a212c45e86cf0d563a5a784cf091d5d3c3670790e09e130e341c795ac9dd70e341c795069cc70e341c895d89ca7363c0fa82389c1f56f43fe4db3871a0e4430e95d89b5709e48704da58c2223aa0f6c1ed1b374cb431a4d8f9c5236cc2e08d8f2bea36946cd8043087e10cc2248dab1c1e43843fc88b51ca60f8c7938f4925ee1ce4a3b8f4e9ca757d47758d9a9b5757d46cd8433087e112c6d28d8f1c5236cc2e08e532b963c7c7868f090d0a183c31a88bb0ffe438410c822b2b0236aa6cdce532b96383c6cd8e869c1f36cc7148e53043208acafb4d9b9b6636946c78e290b8243843fa87fd0ff221443e788b507c6366c6d295f51b1e38a46d985c11ba23a44213843b1d1a3a7c97b860f2a71366e7558dd1037657d421e8431088e36946c78e291b66170472995cb071e0e4495f81e10362366cac08051007e086410b90e10b4a1fd43fe88510f9e398c04580251cbe01ccad495cd1e1a3c9c707861501ca105479f82b4ab9b01cc72995cb1d0e57bc7464e63abea111c6d28d8f071a0e44132807101323a7c0b58e7a9b3757d421e8da51b1e38a46d985c1071a0e446ce822b2b9a43843fe87cf2bae02546cd80712bc1366e6d98e532b96398c1f58d9a9b4b57d41dc8e291ca657e46d295d4abf3394c13395c71c5209ac72f55f7ab023672aface811b66394cae583dd1d0d57be30a845d0569575672982672b8e38a46e6826d2bdd369622584332baa57ba6c7ce531c5200e4013838f0722363c02882170b364b947404d8f9c5200ac01880391b66394cae58d8f1b4a36aaaefc0750569077619d81dc9b67577c7524da59ca6572c6d283eb07c610fc6d955f39d023bae2258eaa9b4b36941f58eeaabe3203c3e795a8abdf394c13395c71d023aac72f844b04d63742af5c6b5272d577e1c78e5307224b9c11a8d9d2bd6394cae595df1d0157b611a8140abd7394c1c783910bce085c00493dcabd306dc0d48140ab8b1cfcae255e7871a0e44af155e58b5a0992af1c28b0502578630e8264abbf0f7c74355c7871a0e3c1c8825f2b8e0972aeec84b0d5a) (ReplayFast.packedGroup 6 0x1c0c35a8506ad370b6c86656998e3e053428f5697890e5a5605a84fcad274b6c2845691ac820f3c1e99569002a3f640bd810ead1f0cdc3ed568d82aa061ab45c0c303795a260e28a6aad0f156429a56858d9203f42764a8d89062a329ddc4830a2607142a493baace71424b398502ad07020413056818a6e06b4285567f816e13f608b84fcacfb1c540a588e38e8a238c0b844fd878a1b8427e54318aba50c23e6c7cd01314eee9dd8580acf7006c00a80c2a9ab04a418c53bd86fe4d6a798d4d51e61444e08b84faa1a34ef42095061892a1224546505ba0c2416c8689112acf3014c23c50d185b60bbc86856778f36151c2c156758aa6162227ec4fd08c159ce09184c2ace306b418c566f80120f4ab36c36f065550363d1940d095d49fe3cf8586a0b7418481a502da0b640b27e6c37106551f2693f8fcc80d31f24034527380720ef27edd2731fb559ae2ef83aaacd3057c0ab84c2accf04a418b5665891e2a4280dc03903e14056810901507ba406a947cab7090e336a939d27307be4a3ab31d2df019559860e1837911a15696444883aa9df00c4aeb95a521c14c4e0a594ef2a2905de989841482eb05d40c88176acbf00d4870565d85de59729adc54b290e4d6c0bb565d89d636ca3f1c79b0fc5596e1e980bd053d58feb29805d2c7d596655b848b19e5595e5438a8121fb122454250c980b208525e5cbcb063a2efa816d0fd205a0b6c864565588861632b29c05d042559463bd943c9f9b3f7c95d8fccab970024ae5564f825e1422195c1cb06555936234805d07a5592eb258b9690b321642c3564b878a2e6a195c7a30fe212ba04dc01b0155025e101832a8003026c0008096ac93014c9c956478916310ab22c373183530c6b22837306b630c2b22cc2706ce30f2b21c0e70585590602983d2ac7f19f483f563d88d241fab0ec01304c15136249944c83db171c0f641438d5e050aa73d4a329cd55ce9c29572a9731214a5c44658c3e119215dc5b3057536ee29d8dbaa647171c991554380e658720a7c53d029d21fe243887e910b122c4425449aa8647d29bbc48d26ed50fe398943ea5a7071ca24508f8a9a423a3f1c3670fc54866ac092d29ed7178490c4e2183923daa6d9c5cd1b6536ae0188daa8e1b0e3438641d983b238826bec033077935b66be8d6caa8b14fcaa252b3817a4acaa45c1c72915504e1c09412a80f1214a035451839251429ffc54327fd58ce1399632ac771ed41d24209824a0822b1cc375283537661128dd886570474195555f86da557aaadc7272ab5107e2ad841ea91b070ca465487838a521aa69c55929a558de0ea9354a8db156ca36537d87524df244dc1d9113512be3d184ae9eeb125c7ba552984fe54a296ac57525a958d6b1a963714020d7c4a6563786c20de4499563593da288c1b68934ac6701cc30882488cef19dc12e563181be043aaa5c41d017611e2946c5e10bc61e526fbc21b059637da938c4132a1e1182935c1550a652b5e56b8491090e356a56bcaeb09062b5a7e9cfd307e20f949354fd39fa60f647e6526d835a06940c3526995b649a424384931ac149a656d8ad9090a2bba910c61f0849486630b85cf0b6d2b6e248848f09062b6a848c55b098541fe2f483d29fb31e443c48577024e14247eac0570379082610483169fa308b4aa54fcf890e34aa7e5d1d31f62031c8014fc99f923f2c7ec83eb1fa93f2e7e48fd11f960f8c7e74fc99f923f6483f8fd49f933f447e4507f9fb20ff49344fd59faa49c27ecc3f11fb1416e82d82d905ae41fa82dd05b05de4862830d09124420bbc830509185b20b5c8484fd987ee0f7c9464fd587fa0f949364fd19faa3f641ee8fd09fab0fbc1ec8fd4ab0b56145de562f9b1e08746ce561fa1b20b12439c89310e558461ad835f167d57f61ad835f1675562e15582f2a89b199405a8841107e1f5c43688c3289a03429d1c6750b6d3dd62a9841929ea163c0d181a70a6a3dc63c192f49ed702cc24a951d26cd23a63d188e89ec718c43cc868c9ebb02d4246866508c13d660eb87b70b1936ce01c8db29e8f01f41314f3d8ef61e0c3ac4f358f4a1c0a797c7b127a539560e783a49bcf1994a044de38996138c2708f07252a3be26ddc50d11ca532c2c04b7d9152210c99f445d9caa06ac0d985f51bc64a547978f3d1bce3d5479280f31b7611740c385f51e4a3d8c0b385770aea15e47a3842716fa3cd27a3c3e31e8d11763c7877d0af217d4217844708763cd47b5869f1e8e11743428d509e7b0f9c72a4f2f9caa0f9c6f18e55078610fcb0f43c989e60f226fed5911bf93b067608b769cbb35446ba848b15c937c6ac58cb09b7736ec6f1ce8507ba39526ddcdbb0b3e17649d18de31ca2135c7214de39caa36ec2cf93a30bb23d642eb8449085e10ec6f184d71be136ee1e08dba9be33cf46f88f7504f239726f1c5c11bc63cbc7a18f5d08ba58449914dbb9caa15dc2ba95fd07d636ec2658dbe9eb358bc7b884d71eb158be27484d11ebd57f6afe84be9d1713742688f549c4b15dc2bc8e249cab15dc2bc8e8b27963952b16c0e3021d58ae00492e4ac53036c2658104ab27564c0f85627826a37f2b12c0350209588e079813cac4301f4130561f9e8e0f8c78c4eb59d6a0b2c16e8eb89d6b3b141688eb49abf35342a38d5ea5c307249704f3b9e76145c7ae4d879b0e)))) (q (q (ReplayFast.packedGroup 6 0x72ca0a56678b9a5d82a2cc66b28b136ae2e38daaa8631c94a1856538de6599ab1fc5f12ca5107e396841e9c3b171c70e45198ada14623efc0db0fbd52ce24994b2a31f465c8c683dd231d4bae975927ea47344b410d90bca27317acb1f50dba472436c10f91388bc31a4c2f05773843e4472963d2c70452088c84e52c7a212086c8aa513b8bd216da84fc2230452427a850d13b2476087c86e4d0f9a1e4284963826b20115dc610f912ea55b4e8426f84e120a93fee117880510793fb69568c2d1fda09b47fd4c2d84f230b2bb7c05320fd5db609781bcaed742e48f4821f22515da669a8b5b0a7e34cabb3d38b08a15d96028975e9127153c424c89310913fce803821f1fe55d8e93791a8a80b501482a84e52085501627484e723794fee85a91d7043e4492937d0af043e447a89ec8bb0b25437e2f582109fbf1e7c9fd868c9f3f3de41fa8ffe9f273f7c7cf821f1f254286687826d258d3f067e0926ea12b5064a02972ca10b132c26e92a29f7f138c26d84c921093e865aa8c3a9f37078c1414f99844e3e627cbc4490eb13e3e2e591f89f1742547cd8f971f16088c7c74f9b9f3608a410d8fa09f373e6c7df5095a12a08b411082272141425689e9095044a437a89ec22b043a44f2bb0c5c50b7e4442943c5c10b8e1734943575f8bd6084abaec57d0a9d3e6e10f8f9aa68b4d142e585cd23795d6e35686d0aeb347b4275904ca74346f48da84e32085451e9d08fb5228e3e329d0d7592742424abacc22b043a44b2babcfb504523e328a3c22b043e3e62874c8bd1f3b1aac3684f91a1d23f1c7c8821f1f3943a68a390e9044a425a8a3c21d0456451a7e9d7511fa55d567d89129043a42e2ba9d1c3236a0f7c7d85751ae9e0fec1f68fa8ae9f3eb41fa91b0ae835d048e9574da3b209b48b1574b8bfa4592ba4d1c31f620fac8f445e18bc25d1e2e78608ae8b45a48d4826921795d0eba18fad23ae0fdc8d85743ae860fbc1fe8fa8ae873ed41f891b8aa9f553c1f583f7235d30be1af8c2eab3f1e7cacf57419f620fc48da573fa5ae0502b9ec27928495bde36096f6ae77171c0f85739a31a463c1ef8fa4ae6f42d413c9000ae635cc4b9b91c707b646e2b9bc3e707e646bab98d1c3236a0f748f4516ba2d65cc295dc7c925765cd67da83f523715caeb9590bca5770ffc95d8fa8ae5745a413691f4a5574aacb9591b907b2471a955d1b1237e0f748eb516ba55645ac13490beae6709bc956916aae63457c8d5826d215d4bae3cf939ca2cb1e84975941a985f05243dc4b55985e2c741ae8b54a007400c8f490b922ca1704a77572f8f420a4ab96c7a10d195cae1f183ef235d4fe69fc868a8fe31fc499f54038f3e500ab94c1cb2e4f1e8c2c393432a495c963d086892e475014a0c4c2f86ea0d7c61754ef84d653bab59cf892d664e623a3c5390e8d5c861269534ae3f1c540a585450a3d20d6a43883528f511a60ea877b0f1211a2b8ec06d0485562e410958aaddb5c2c569408b835a06d404592d68f1f1e443c7862104ca5bb404081bc832f065c1a3571b89062ab2b8cc50b141d5c5e0f18280ae2b2b4c1bf8aaaae27012c10056ff86e65bfab85d70b14d60db456052cda59a51eab88c36506ce2d92534c37106b629a2b87c0b50166323ab86c37f1a495c2e1b0837914d15c261749080ae0f14f45af5705991231841b38c72ae07072c2c3570186ae57fab7fc3671a255bf632b85b6adf7232c3a056f9848608ec03582168fab196c3ea5663acc6104ab7bc0ef09855bd62aa8758acd7012cb3556f3ade60dcc1bc8a66ade729dc1b88ab8ade307542c84469aa0a11a42c856ef89062b727e7cfcf159d5a063c187892d015bb60428fd690b3216420356eb8d6e0b0ab74d6d919a2344c1b28b62adcf0cec46d528b8f060d547eb4fdda4fa3f741ef92929f834a2c1f983ff1f814a2e92483f51f8d49be92f924507ee3f0a7ebc62104c93f4e7e98fd724de0f7c94556e58bd20f3ab71cb650a7e350ab49d6a52d255b861ad837106e62d5ab5ac1e305094d6e0e2935aa98f070c1b896b5298e05b2b6fc37106b62d12b6ecb2106f231aa847cd351a8e333c8478b60adb70dc41ad8b22adb35b5c5a0835f19855b5e1b8835b16a95b561b88373165d5b1e3c887830f1e1decb6356d380f601e40de56d1808602aa540ca8509062a02b67c05707a55b363108260ad970aaca7d4533897614cab27d6412c9d5b2604281bcacdf1dec3c495050b1a17a4b3756c78bde085a9dec1c527795b162418a049eff0fdc7bf56c3835e0d62966d2cd0e8d5b060888318ad7f1e0c3bd875b089a1d72a8bc1e303c20794a8b480386e2200ab5ec1f7061159362f4964cad73120c1e296b90b0d5aee2f08608ad73543ca2c56b789222a3227ec0b7090613f2b48c0e32b4159beb379690ad6b070c1b883988cff169c2d6867e9e7b15943278f3c86270c4c585835f181d24a61b8892886270dc41ad8b0e824b0c54189812504255ace0ad826091c7153447156b18c2e1972b57c1e103ca0c4ab56c6212c4122c62b793ff0e2a222445853a38cf24e8ab55c55318a95aa624384fca10f157c3ae507ba10e131c83d56a786fe2c427e6c31d1f99049e2838503024e0f4ab52c3b70766140ab51c1e5076e1b042db56a18a2213f24c7c98d131e16dab4fc86d280d5a763bd8789023e) (ReplayFast.packedGroup 6 0x1eb435c58118ad615b452783b7004a03949568d6e9edb4b942b6856b0ade35ec022803f2ad134262b8856d0ad6356c240932325ea15bc6bd983709fe0f2c52783b70c2a0efc7588569083616dc35e8d6f1eda60443d686070f2a60145fd83911b1e34240fb8ca29edb3db47b2842f09be3c02991c56d0ad615c49918d5ab06f15ac2b685711ab615bc6bd83b7090260dc23e87892a0960de2b5856d149e15c46ad856f1af60efc24081b52ff214243c486eb08ee60d620d85b6b06711dc23c8789036a142aa78c48129e215bc2b585591b0160c623b867115d2124c6bf54f18a5e14c43c194f0a8a7057ca29582f8ab214bac16c56d0ad635bac15cd7509262b8ab40d68108ed609657084931ae1608e394872d0b6d608633892f4b02f1204bc14f6d9eda13942748f012b22386ac08c56d0ad63d4a991c6711ea7360c2498aea9e3b178c37585b69dc70f641f88f212c923712761c3c11b5923b62728f608c2b0fe474d441780864b9203bc5710ada01dc30a841690e715bc2b58d23189a0dac6c044ab851a57221dfceb110e6608c2e9859b0ada15ac24083bf1c963d941fd83e11b863c74b2084ab085e10647b6873909b635cc6b787a90b1112ae79c860f3036214445998211dc50efe1fc83bf0d0a16e47228f33303612ac428873911663d8499184491bc912ae307981b25d218ca1f1d81b302236321dfc3f907fa0f8c21984ab0b3639142cf85b9077e10bc78b8dc1083223b43568f532dee3b0a6e0d6411b7923b66de80531ec237947a9827900624ea4c0b8e17117a0bbc47644ab88660ff41f185a30b4216e42cd856d0ade1aac1df84ab085e37a47248dc11e3609e401880532c82605c20e8853304a0092c14c5710ade15ac6ab86710f5a1a7ac13c7ad0dce1c0ac12c0d50965608e2eb8eacb04309dc979581f9b8e1b24992487390e63ac2c0cc5710ada6062986cea11b1b15b42b5982290e7363443983ef07da3d92439cd8d1e020fe477d44ab8ada15bc35584cf261a21cc255530d8ada15ac39c84cf0a9d363674185a30b42167c2dc856907e20fb41ec98211b7a3c5c6c68e452c92014c01c981f1ea660941de930d09ca385c9d48f61007a0394293802501764c3ac12c84f0ffe4cbc76e581f8ada15bc26986ab303e2312c11c7390a9d60862e78f68b03f4fa4255581d80f201fc97a581b8ae215b4307840eb03301d420858178ff6438410c806eb02b059c2a85813882260464288890b01f0394012580d8dce4dfabc6c5652f190e863d583a0b01713346d958098f3e104aa06c1cb2819601e36a86d7274560161c786e90f294c9e0fa82a48c83190499358038f425f12bfec05d2ff960060ea858aafff180c2ff85b6a5634ac410b57f7afee0bbc16c9058a02f404480b83dd203d5ff62f883d2aff74d940f957f98dde1422bfbd02b05b6431abf6d7ed05415fd686c82c0afe70f6c7d554e5a9ca51eaacbc5cb2b2d5fc600980b9042a4bea35cc6bd0d721e52bf7c6eb0f2a1af428557ed8172098abf5c5e704295fa635986b10f295f9e0e08381012605cabf2c1c72fc70ddc96557e1838e121ca1757df8f5a4cc2beec1c706ba4b2a9efc79b0a8e1b2438b93df0afd4fc605b93f08fe31e840e5848f0fe15f6e37286e30b6d5f6624987a10b0a4da4ab857d78cce2352b7ec6452df94f363d693cd0dc61b54382468d8cca12343465561838e5582beac11d03aa1ba49e3832f027a5804ab153ed838e02d43d08665091a4fb2be9c32f26155f4604a930305695586ab080d0af9f0cdc11d40978dd2025a156c2ad060d5f2e3cf97caaf9b1e943ac41d78dce075c19a811f2a0a58dc09e803d2f1d5f2e0e484950b0d5f2636a8f34af8f1b9c28457c58cce02cca5957c380864f72be0c5a50b5a130c00a83d2af7f5cd47d891e907ee46d2bded1ed23e613648de5735ae6a0ffc1f98fa8aee75dcc91cd2390452088c84957bb8c361092bdcc3cf2dca5ede2f68794af6b4b9422c57b3a6f6061abd8d4e1054a19f4b7257af821a042c1c893c9037a0544a3757ad892e54cabd5d4a3004a4f2402882a4af53078415357a7801e005c037528fa51e124c2428aacaf4b0ed41d88456ad2b1994b4a57a386ce0dcc68557a1838e4b2abcfc1c70f4251349655759aac2033a9d0c6b509794b16b4f88c698534b149d08c1306b630a29d0c36f06ba32ea962cc33258a3322956d2ad2eb24e82a19d43301a5555e2b09556af3b1ebc2c654058b4e5b3a275d405236e47cc275904eaf37166c2d2865caf3301bc026805308f95dce8cb977321595e5e2739050af2b1994b4b5793879e5e461ea805725e939966188c0f1cca3072bc7c05300dd5e3632d8760af1707041c0809326255e2630c865caf0f1994242868e832f20f441c8825105a065c18357858f061ddc350552b8152063295ad2b5234120be3c187770d49205630185ff26a106461ae82470f42199c0c8824b03260664a954191902a4d7c417883906920644a0c445d88ba3aa2bc1c1d502131ebc2c841038f5a1a9a001c1090006040aa64cce519922abca648cd4af031794304577f81524c6aad3c79f2b4d5df60b3816b208144ee1d9913aaef72bf45f0836d17995de614c9764aeef1e7c3cd8d48aeeb152429d8b5eaec3360c6c48545170d48ce2fe868aa2d3401c1359168a45748ac1f99232a82b)) (q (ReplayFast.packedGroup 6 0x5762f283ce82b305740ac4191b07e103c2b48dad25ca00249c9907f008615c42b58d4f03222db42408ad924d21eb434f84470c9e194c6b18c410a9a024c6f445699b5a18520c8c40f0ae215b42b58d5b0ab60642211c11f077f073409d4191881e15c42b6856b1ab636b40c8841702aa4b9402287528323108c1df840f0ae215b42b58d5b1b5a28bc516856f1aae15a4240845903223464398838d16fe107c2db86ef0db21d4432d8795270a50fa0c8c56f0ad615c42078d57145a0efc2b68d5b16fe36b4517841f0b6e1bbc31581550ede15a40c581a9039e34ac3a18d630ea21c94327865b0f2a358462093850322323a3a1c3bf0d8a1dbc0ca876b06c211bc3a14753839a061a211c40f0ae215ac3b7819b032a067c240808d0152310456c84230c56113c3a9826d04ee28f468c938b0692398441987d707e2032251ec56f0ad615c46ab8a2f145a027c05292db0ada356c20f85690e62559425b8d4f147a341e7708ecf09ce380a3a9c56f0ad615c46ab8a2d0ada356c517841f013e029496d80a90ad21d4c3989565096e353c51e8e491c72139c6f94a3d871a0294054809f2efe4f24b4195348ea715c42b58c412716389c1388e3488470efc20785710ada15ac6ad8b7f1b5a108c21c94310db1108e2078f031dc60fbc7b9440f9b5a12042078a3d08460efca7a87530db128f6211840f1a12341c51e4d09881e15b42b587ad1ea5341e18d8d070ef2047c0ea813d27524dfa683c56d0ade15ac3d78d7a947b103c3bf877b0eee0efc2b493010dfa3b2c1fc8ec88847103c3d78423077e1ad420787790ada15bc2b5937f1af5108e1df86b5081e1dec3bb84810832108a237d4712595108e23b981125e9103e1df856b090211bc6838d3b081e1acc35a8423306660b4c0892f50ce260aa211cd0708de15b42b584191add103e6d684811a7636842118d0708de15a42b58a3d081d108e1db83b507665a02207d3a3081e370cc1185b708464bd40dd8d090f293686683846f3059362e1948e549acf608c2db84230a6934ee683856f0ad611bc6b44d079a0e11bc2b6856f1eea359a683cf75090216440d2846f077e15b42b498250ce21ac47614b7f8d661ad4935455d82be514c2608f6c88e71064a29446fb02e15bc237856b0aba2dfc67480fd0ada35ec1df85691a76362c70195db1a0e4f1c23980e302624abc5748da1018e375a683c56d0ad615bc6bd8d0725863adc1558d231e2f057c7b644738dd24f1c08e86b72bfe057ca29933508e606f269dc37127a634ea2aed81708de15bc2b583bf0ada35ec0e6855d1b0205546748f710db23c5c1b993d51a753dc62b7856b0d6e1acc9e383551a0e348c1b382ab1d6d3db639883548abb055496a855d2bb6062278bc3bf0ade15ac24085d50ba260a46bf8ee50d0a3a9a23ac5e52b8111be240846f034e06d40dd84750b220efc2b685690ad62bac2498d830ce25fa4761c6e7077e141c261800d28ee19c42408f6d3072181cbcc4dc18baa174434f4d098f0213fcc08447588de06ec2b483bf08ea5fa40da856b090210647ba847707660f2c37387950a0e1cb42928675089e17542db891b1eda60e4249983d14b111d623781b50f1211d428446758bb24b9400785b688df0efc2378d090f1219d46c8c6b526fd19d63c496a50cea0efcb398d910bb24b94007913a9b230efc6e08d912745342623783bf0ad2120497a847d0d620f2c6848dc11b220ed4c1a4dc18ada15ac24096f1149d34261da85d925ca003cc1a446f890211bcc1b46b1afd21ad435881b70a0d11be6d683bf090211bc35a87892d4a19d433c8d090b6d36b61df85d91b2317447b6446f8f1255bc283846f1ee13426338856b1eea2964249891a881f169c2d583cb1b850efe1df87af09020efcb3a8d0882b3056401243bf877e103c30acd91078218541f083fb1b59185678b83e51b79103e2078615077e17947b28f6d07f660ea207c40f1b81387637381269b830f4c0049641077e4b94ab58dc107e23bea6e1d3a308ee11f421181b52ff216da207d4f11a123b0c25a83b7077e12042078d9125ca106400793a308ed36466c88efb07b23c5a6c8c3e107da3bb2207cd0908323b0c1e594f11a1212d41db8615077e15c42b68481307e0f04972800f004e010c9d198230b6e4bd430581af0a6a111c6c883fb1eca3ccc6f28e45081e3da26c8c5710ada36c46e18d911b2e3714207c40f04f23872c1fce9b07da3a0ac1ec7ad0c0e1e54bd39822b0631dec33896bb046e1c1a761cd09083260c47618f6d0bca5704c1c4ec39a121064c188615077e3b0c7b285e5307d60c62b7856b090260c2761c3bf07c20fec7618615077e60f4c1fd62b07a960f62f2983b8782370aa78cd09083253c2c1cd56b1df60fc46de556b87f60fb46d354f18ade15acab58d091d6253c46b486c919d13dc60d681b51ee214daab5cd09090255bcc1c87890f0611bcab58506b07312046849839036a60dac1cc4812ade34242838781302260de20c92f4b02306bc2388536aadf141428181b50f1211f2684c56b302e15b42b78d7b1a126032991c1d52add3db630a8f6507da3c02684cd0909025bc43d78d09876e0efc2b8856d0ade15ac2408d7b1ab6293cc1b83cd07964c8c68481a7037602ec2388aeb0926360c7b69811307216dc31f8453008200ecab458398ad2) (q (ReplayFast.packedGroup 6 0xe14502848d016a45d450d81c901a24b7445194b92f9545d61c28a05091a02d48ba80d10fa6219ca038a0f24b31b9cb52517583823f76aab893694af0ed41db8725305d0e1633e8384929327bc38a9453142d1da650b829d126d1c7e1e286df0a2221fa1c2c3b3076a030423f41978e3e065c4a4949f12ee0e143b489ab07620edc4c349f9826a1c224d5c5b30b421b624c5c3b3076a19c423f4987a53a49f426992a692ef0edc289850f301a291a3b4c64f07620ed422784810f4e1d7c393801f0b5e0e14a5787690a2626ac131829d24ba5a94883897704d209dc8ba4977931623e44bb8987039236ea3b4ca1b0ed226ae05497a48ed327f42d985a10b5e0ec42d483b7131e0d749239259098e49721c2c29d0b6616842d783b10b520ecc1da83b7135629442b6854114ba1e9c3278457089e52bc3af808d0152120424c8727123a263c51789fd016a0e140a6936b1436071c1ae80cf296a511c3e981110ed2219c2858461078a291a4d5c29d07620ed428985470a76295c3d3864f08ae1d7c05487271232262c4fc894f26d6285a4a7c7a32aaa4d0cbee49498e3e065c1da83b7129626ac2a3853b129e37fc4a449ab8e3e252c0cb88f30922144c4d592989b1719c423b49ab832e1c7c4a5851307620ecc1db89ab093224ec94e92931fba13541e29089128a04ac28249ab8e3e252c0cb8513076249f238fc7b328bd0a760aa9500832f250c6c5829d032e055451c815313ea24540e4871f14164dac522984506ce272238fc197122a0a74bd281551472054c4fa814513561c7c32d8a448e3f1e8c4fa871f13065f741ae8839105a0d1c15489c92a164f1c4f149ab83960d84c22429d832e055451c815313ea06bcaab8a411e5e282c48a87a3011a0a744d58a27091602a44c1835d288d26ae1d983b508fe19f44d594152935611e24c8476a93b5314a32949c853b0ecc1da80b3016a0a723b1c0c10ec5065e0cb89c8b08b0ec41da845708a218ac240814e853b289c3b189aa832f53340cb8a45053a0df4a4dc0a913050a7614e8d8baaae290214ec197148a540451c853d234d065ea808a390b66008c14e89e30586548c4fa871f05560edc79781cd301a282cbce8a37063a0d6c52086e1032e12ba14ec7a50b66008c3748d8b14164f1c16287272a6a1d7ca4d827f2a52260c1b781cd023a53c473f829ca5f30ebc99980eb25f1610e2cd85a70bfe375ac20c6bd0979534619794d0b07f156c0c356e1839a54daad5c37927f11ed69fc96e12b550c9e0e987b5064e0e92b46c1cd2d1942468488186b07b603499993c6b0771ae426146f38bda1bccae05839a61e061a868c1c50a7e43429f0c54b038a4f82c1bc087084960d62f686e72b8160ce2208284afef19c4bb74eb7afee3adac15c6170c321e52b45d6d32d1560a62ea908d8d6a1b62819d08d20660b6482f58258cb2191c2db5811a70a16dc30e82a2b01f1e9438556479526591c62c4be997d2122c5ff57d381de4c22881d0f12206135481957bb824659fab33c6b509854a1e3c4877b0e1543d6943966721ea16ec87957a98daa1b5c2db54d7892a1f8a194c7b10651492e0e697af027941d6a6b924b20da137c83a524b89c2138c925577f86fe345212ec26104ba18941aa577d82961c5429056c98c3a5b22b99c7a70d4d5bf6145807d05051f7e26587dead93583412f808105495a060c7917eacff1b9c283550f816a1444a03950f2f9559d632786a4ace7071429f8412abe3187413f8f46aa7b123c93f88a110ae123ca9e536da6da1a22a6ac11d21914e26b99938891af235c85f8275201143de37994d49d6f3adc87b559dabe237b2ac9c2550e5e0d62ac5c4632ff955be30197daaad708549738055054548362ec86d8a0af0b6417582ef20ad418e83182d705d24832831d07505a2418aa7ac4a30eda1852a78c6e92fa550ce0e38375012650caa0bd4170199529e1989566a8d70d7ca0d53138a8a4c4aa1fc59d0b5a1b629fcd59d2dc25c445a653f789ca35f2291c5232b0d3c2617c82c91e111156420886d091a199405a946b016a1234420883f0fae230c067868d011a18ac22a53d3855647ea9e8c577294d4e76221828aa53f43641635281891a425293cc1490689036e35580db27a1383e2e58e0ea4d745748bb833b2315064e01e980e819b03340c980d2a46f137426d905490f7160c277887b113d48be3ce814b0a8a1ee290bc1c7223b02d49fb8f5c8a43104ca658520a11719c483ec4990d4d41ee16d90c0a0d7166c2d386d89f3b12549fc93669b171ec46c54f9984ba0204b644f71843608747d24f6d9f324472194c3291ea71ba43854f318f3e5f2c24a939c9dc71e7cbe5849529313b3e3c49765062d3b2e30386a29d93180430285b69d871144bdd84589d6f5fdc90b82d720f93956917923709aa41aa71ac1e32f51389e30387ad065a1c2a701d4bb0309375e7c386a09b87118cb244dad8b8e366c6d54da1807a58c40bd930e9ac33584845928109aa4a7a6b0d07b09c2132c93c4d3b8cd659fa684d6fd0eb5323e19081f722392dfebbe8fe302d23ff251ec5730af249a2440c5770af20572418c5cb2b263e723eec79b1e6112c606d84d70d5612c23e2c3310fb91d4eac588308e875f2c9a1972e8c2b150c3e245038dce140a2b4c8891101103e1c8867b0f29064624097830321) (ReplayFast.packedGroup 6 0x497a00cc4fb00320044037833723260ec41d9973110d613ec2d98023076642e48e185cd007223bc10c823521c244a43fa804b0bbe200410082f705f20b0c8c048ef89f60064008806e914f15bc2b684b291171734786486b876246d23dac92912e11da6ad587b48e333cbc06546dd8dba1254a4045dd8056171c6cd90e08a171ba471344fb87620eccba944f78b9a4382252c7810eee1c1a206c5df2e250f1e38283a78f021d6a0b7c1c702de0344056898a832f1594a57416f8b0a4d244d240fb889e114c2b280aa81af14e42a5853d1231032e0cb8a2509f6268c1c4801f076200441da890f0166032c51080d7011a03ec3b48a170ada05bc50d83a7126e02ac0e0814b0cb6113c2408497019e52d450287d31292219c9a143a782de555c50d416f832e289407d8769142e035c04684fb019628844d1890f0166007c2d781c9094a3884067853f0fa624dc9af80a926de09844bd824702dd03ee06b808d0196288448784fb134614e407d8e211435035e06b8a1b032e505451240fb832e157c51240d78196288448784fb134603ec29c8e21032e289406b8559142d035e48784fb0196288425281c91346199c29c8fdf01ae1e7c9b39499032e50242dd8dc7113a4d7c46a85dd26de18444438a2511de0e9c2b29329126e1c64453416fa96227ba07dc90f094a072427d89a30196288433397a50c5660bca0140d7921e12940e480cb14421e7c27d89a30cce02cc29c9367281249c445192dd07d60342065c4fb1346243c0598197144a0e241d883b3076a0edc3d3886b0c9e282c27b85390aca15642af8937142e286c0e0814b0ada1294065845309322814c22889d10ce1f1c2308111078a283c2bb850b0f021e244ef40cb921e065c5128011003e13dc2b28a0b0c9e1a0404684430156362c1338a05032e28942af8a1b094a156450b856d0aca24dc0a581c10a7221ac27d89a301660e2447783a707620eccc22889d113e228c43387c726b24b74230845f02de032c1e3840d01ae03ec0308007227a3f6a27bca0b032e2894327886b09f6268c48780b307120ec41d983b5076e1da4bd2949b089e285c50d8481093215b40e4853b140a13dcc1789370b02052c44e88670f8e52bc2308111078a5c6227bc08d121e065c51284fb1346007c2d780a904c225eca58949d048e27ba0cbc88b09ee065a46cc4991b1513de7ee8a1b09ee24dc29c853d3091222e7ee8a1b121e12962408495091628846c58a04832f3f7450d879b09f6268c48780b30392104c45192dd032e023406741979fba286c3cd890f0392104c44e8a0b11b23f7450d890f039213ec4d181970c561e6c2b5888b07120ec41da83b710d6114c45584990db6281494496b9094923667ee8a1b0f36243c0e48413113a4d7c27d89a3032e18ac510863126de25ec122828889eb0724a8e8412853b13d428f419789ee236414e8197144123667ee8a1b0f36222c29c8a0b1386282c29c907710d63f7450d879b0ad6222c27d89a30712238446c88a5115615fc36d92898a1a5a945075077853a28847ee8a1b09025b146c5c3b3076a362a14ecfdd14360a7429c907693871d0436489c2853b3f7450d84f7126e0a7450b853d20ef13ec4d18667121e072424a8fde9fbb13dc7ee4949822241da445c3b5076e1c5c4a4486b89f6268c1d983b50cbe199c3358a21308e281227bc4f7143607143cd83b5076e282c435945313de05241b6871728be270a435ca0b09ee286c1db8a17094a1fa62a581c50f3614349ff94cb0b0513dea4f8a2124b2283c50587e9142e13dc48747e98aa654040d1979c89ef151438a814b0ada070427d89a30166199c3cc838907660ed41db93ff094622c444588890fd21fb440b886b06da13dc9b78f5d25120e0446d5057a0ae418a8bac7b127a941de1d983b70a092466479829d1231223e054828a89f73cbc27d47e3a21e433c16790dc8ed30ed41db8dfe8567521c3f182b289f71da433984fa8fd30ec41db888f110e1fa446c8171270203cc83b49dfb00a1b9c4ef8a0f0a1a045c9ca858092b7091441a476989f6243c1c28a05016a0ec41da949f14360724245940b0ed2115c046969f12f602a449b9175144a1e6c2a5895b2cc545d6c1783b5076e4f8429f9174ad3f13eca4f8a1b076a0ec4a05890f070a28142458769305e115c046801f0022099c055829d142e282c29d93e189160724b4f85808ed3072431586530c9e25ec512879b0ed2227c46593e1126e0a7450b853d2f154f862a593e08ed3521caac8768b0930a7450b540b870a281448784fb293e286c24581c90a72502c31586530c9e25ec512879b0826227c46593e1126e156c50b978baa2a0df44e153e183921e6c209889f26b20ed41db83812fce5e2c9f08145142e1c3c29b540b89f6243ca05895b80ce48d44ad540b89f6527c50d890f03920e14502848b2816611629c8581305f144c505569f91464b74a62549f893a5e0aa4dce6b093a007c1d88011076a113c22886530155517e07e86c911c545d66ff8a1689f728841c28a05121e0edc8ba945f1436543c252d80d141d045608a84a509f5517e0308385140a2884332848d016a0ec41d983b7282a28943cc92bb0bea1a3cc0688c72d3e283aa0ac1d52533157cbce51759442243c94c879f22ea286aa03c1d52f394a66487929914414d0ea038a0ea533))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb42bc81bb0ce21e5435397ff0c321a921e5c011036a16bcbe3846b079615e433887ad0376603435c86e70f2a06bc34685250e5a359cbff8dc1304d16be24c85ae91fb4adc8d6473180221cac39797fe8b5f19c43d696750ce21eb4353801126461cc433887ad065e02fc19b8335037606bc2bc881d0dfe17fc30185b307aa106c2d7872b2ffe4ec40f2835091f30b64acb45af883619c406087330d7a16bc35248f389be132493b48ef89b61364262927a91b3150c2a685491b0916be21a843908623f4c09a91e50b5e22be5bf90048f6b19c4081473180221a34398872d0e525ffc3da482386da334a3dac6710f5a41f2398c4190ce21eb40dd85790f2a1b942d946df838a070c0e08ace8d1b106436f868c8e3307940f1873106b11b7e010800f066e06d40d397c72f1e043cab4468d8b5616ce33880bf09320f5423b45af96ee2ca45b98b4915fe2ce45ad8977104621122d4c011036a02ec05f8141032604f22d0c5a106e60dc45bd45a199ce0de459c44fd8f4251ca1dbd44d2e5d0ed624a948e87671eb49ed43b18cd613f214ec7a313dd05bead0828081f7194c14140d3846a1822011c6e11409007e0668019811a0a2a008c0230022099c00c40118022008c477401181f6034c38c8011003e250c01183b7301a05bc52e8923149a2984a8789cd137905be38c802306ee05bc490891d039628a20b7c71900465f94420883f114a230caaa8a5b115e124c7b140fb803e004438c80230b6616842d785a901f5034e00f80110e32008c2d985a10b5e16a406980fb9306263c4cb854712e24eca069c01f00221c6401180d314ba072c4e1972706de276206bc4430309034e00f871900460ddc069891d01ae4eca069c6070e32004400f894300460ec41d981c72fca210445287d72aaa0a7446c8a2f090e553c068401f803e181c1d883b32e61007e00880230b4216bc32e9783280e0064221953e8023505400f80110f4a1c6401183b712422474c06860711b2193c0e587a3122e244c4d593db11f9007ea0a8719038e0044011801f1326296c248972706de274200fc3b10766181c46c864f01f6120495d80610c0e50543d2871900464f6c0b787d325ba4d7c45197cf2aaa07d44db93f1145d004636f941509261c640e387a10d02008c1d883b311e65554b9388a311524b744618843002218acabe972d0d1a1a2c32f85f5003e15941da808d088a034c0308fc8876b0ec41d983b5257a11441c2c47f093d007e496838512fe0dd449d401180461c640e39727003e16bc1d883b501f6127c1c282610022115c9c485650f69004600f85af04c2008c38c955511464b74008808d0156522ca58896d129e267a07dc01f076200441da80fa91e722bc14e85a90b5e16842d9898f09261c640e387a10f4a295c52888f300c2243c068856525ba1f5c41f88c72fba5cb44fe862b295523ce1db980d148e290425183b107660edc7d791c107be46ca36fd4150dbe123c48e46dfa82a23e448e86810e32008c0e59727144e0dd400f85af0dbe241c50788f28dbf0e149348023076e244c48e8921301a025c93f89171206533c36f492d92da58e44964a358f5a181c3824a29891e5c9a513c35d2e4d28967b88f6c90531614a3288d48fef20a43fb4a218f061d7250dc6e9062d285e39393b4941f0984a584a0b8f021d72502c4a3222527d60e6818493df2df4b8149e387ba410a4efd15d215a09b48cc49cd83923b8a4e1c9c3091e29824b8c37306ee25c24e4c1c9274d26f651a83851379270e24084831b1628d24d5c66b2d7126962fe848f268d0a7605a80b3053925861b693be92975bec44f4023a4b2258401194071482143c4a54977863e5af24b0c511129728dc0118513280e291a4a2c6652501250e3d1879d14b924560e68185019706b409e40238046245428880ca926f0f14a2c49198f421a3a48ac977148122be3328667053b28bc1c289b68047032c011855f0552143c29c8a450ac2154c9e39783135624dc4f1849d092e052c38a8387022e24545218a2703821e6405a86650539032e92c88af148e032c2b08944819722bc5239783093a5e0c0ea8a4b0abe125c526891714521e640e080b50cca5134a59948d12c2554406548af8a2628da011d259004622bc4a28a370ac225da457c023138616cc2d083b7128627244d288af1232137c26386d924b5250e4a5850d0aca250a4a5c5651295272652e850d1489269679780cb06e6273428689a4938715844d5c50f1285269679780cb06e6272249bc50f1471008e92c89c3126e28dc0b1802313561c62011c023076200444d289df021e41b24d5c3790abe293249bc9c3126e3cbc065837506f20d7c28789f51306556c52249379386058c45789df004600442af89ab1392043c49b49df804600441db89ee9387058c92c802300220edc4e189df115e24644f7c9a5098e043c83849df93be3cbc06583711391277e2868f2f01960dc44e649c392ee28da4d2c3b1076e268e26584e1248522be1d883b3076e490c279923e853b15b40d087ed115e222414e49378b66008c1d981d529a20b0c49b83db2059262e9ac883b072925ee0e1814b02e1252638a879d0e8924de1d883b3076e4844279920e9253024c3dc49198a222902487c94b28662472435c1b30f29177e2e6901a89f743a445b420182a60d42025d24f07ba) (ReplayFast.packedGroup 6 0x47cbe342718f3e19949f594c480430bc42c8802104e226b424f427185e2246c13889111272122c4d6891e84e3246c4cf82f104e207940f081e329464cdc14f88f50f12197c3bd8783123e02b40d7951706b250f4482879f03c6242c0e5845511ee0d748b190b504da425222ac90b03962414480856b08aa0e1c0f281e103c6481c8b889af228511564c1899a84e3267c17881e503c2078ca51829f0f121e0c0d7951706b209c44ab895512a60aac8bf427185e209c4a5187892a2e1dec22a943d13b9115617882711236117c4cf8455066e078c0f0829f036a164411c8e692c921c7cbe38a0c88bf5944a514455a9461dec2c88a03287a2572138c91b039215ac4cf82f10b2207840f187a304e2117c23089992a4a1154a51829f0f12197c056951713662782230c27103ca078c8bf833b22c5117e19c839303c624e44d6896708be0d844b5894314bd117e05a81c90b2207840f194a3053e1e2432f8783035e06d4a8b89e908be0c6c11c8e692c925f1c38f8a4888bf1e8c1c184af281a210429c886d08c2117c1e1840b0a1214d45248a530dc2045c28c427185e2246c13881e503c2078ca519337053e1e0cb6189fe927316440f081e3266e28c2138c7a3039216440f28271281e549422a89f10e3228ac29f853d1272548c51944558a721152138c59103c625144f8827112ea5c5c141808d0c564dda138c1e312ca4ddc1388277215125960f1826f04ea42a248dc02105e21644516899f12ca26b452c86650ae207940f081e329460a7c48d89110f121dec3c180ad035e545c1ac89e713f626cca1e8a1893670e1c0f281e103c61e840e3917f22c644944d7c34106070d0c1808303270d26b60f081e3266d267e17881e103c64cdc4cf49a78db60c624d0c79d2fc9267e1788591133e2684488891f091628c24d0c5a30b5608640f0860927f5267e17880210b2207845168a59123624449a790b5224a018410f8f2f27da28624cec0b52ac1244601082f10b222674488891a933b00841788591092a1234516499b921624141af88f093335144a078911891224424cbc54b281d264e1b08974931f17f427e43b7838e1e841db4985930a249c1af8974930b0d741ba8932930325e4511836b13d925ae4c88a1f06ba27fa4a2c1e503c60d441a981af0f0638d2495c9c113aa0d844df4923838e2512490c3612f411646060867d1c69008617894a303c2078c14f81a70ef600842c645698ad22392010c2f129460784a7e81e3053e02b40d387892a2e1dec32f8591088616d401085ab03c611042a98d0f2d6a130c09388f712e626044be89850a1e5aa247dd00104d642d22b1c491281d0bc649082f112d6078c468856322d523460f1952e8ac724841788f2f134207942d185b103c6023446889b90cba11143d096b32342457c8bc90af133a0d042b1892b1332264c16b94c68ac7158c47d849513652486178896b1e5e26841b7899891a323444958e6b088a26cc47d849123412346178801d001e058c05542f183c603ec178480f83c60a0c140862b011a4c4a309c0a90ca65ad2178c92111a20bc4bc6892a873307941a2d26721ce0b6490542f193320bc407e89a685e33cbc4d0899906e2070c4dc87a113260e6441f88c3107220b441e882111a2265c4ce81490e6a099c4c794c7068e0bc417983450e1e1db430985cb006201cc49182491366203c40587cf1166575c31c84952e59265e0f281e31f11263e79789a113320dc40e189b90f42264c1cc88410fce4f04155899b03ca078429c88d11242196c08e93b90631248e79789a113320dc40e189b90f42264c1cc88410fce4f0429c88d112421ea4ade48d192423cbc4d089bb131e24ac0e183791332234442088390fce20b44cf89af0e322674aaf899701e60b6c491499f9e5e26840e188d11076232c42088370fce20f4412899306f207840a585450e2a25fc0b8851f05b61284a78980d133653ec4d649979e5e26841bc81c3029205b4046971693273cbc4d081e1063a53c44cd498f93763cbc4d08977133a0d844dc88fb2aae26cca288547134d260e0549716924325b4490497f8a8a2522468cf2f13420dcc0f281e111a20c6c18e8f81133525de0f281e3040125c62898fcc92db078c4a1c65b050524ee0f0911e925b04d47c8492383ca418c875471982be1c62490c5a30b6a1b623f8c5130fe11d2e3d195608e931d2c3b28748923b179c11a93a4922f1894b10469d8cca13f2112c2250456427234ac6950d3a5fa2489c6731d9d243e85c84cb216d241e8269237209d240e3c4877b0e051a3637285f2889f124455743cb80220f2c22785b50af206ec3d686710d72436405f80bb28de06d40d780f1004a069c05281848b67069c0d781888b5f00fc03744718f3a4afc1cb444f8022113c33887ad066e02fc24c86a70bfe180c1ea85b308365ffc00797a725ca3f4a227c6710f5a0cd419b832f037606d40d3857908b61b9cc0697c70f2a063c238846b0b5e003c0f185a32f4e55a49d492e5266a149439286d9089e194c3468903234a0fec7d34903801e168c97297a718524fbc1fd97408d1b472c8bf90b522c6468413496e68b5f00440da97c708d6603433883cb066e02fc05d81a7035e51bcab49799001a00ec84843cb8ce21eb40dd81b50af216bc373980d2f8e1ae423583cb0d1a0084261468d8022)) (q (ReplayFast.packedGroup 6 0x196c100426d8f3e273a123c2470402196c7cd824784da07940f182011f1200840f0824712ea249c4c68149038a0e6447a911f06860a44147840d12e609f4a418978881b0aac4b7439983ca078c1008f8908bd09f62b58021071207940f087a32a4a210441c81a1126222aa123c26d03ca078c1008f890042091c4fd81e503c608047c48021048e117c0f1916b03ca08047c488d10c9e11144ff848f234109b6100948304fa07940f182011f120c141368978860b25b4100427d84ce07940f182011f12117c13e426d930a457a100c01d001e0c14133820104da12ba13ec1e322bd09b6010830504da091c0f1820122bd09b61828911086a09b413385a30b62240432e8e6b13f6151c4f9426d860a078c4928f2f122209f44f6826d040210d48d385610ab627ec4fb81cb1cd909f610083050042078c496426d92220804182802103c609b4a54893284db244421a83051e5e008413689ed029251f441987e72fce242a136c40d1222080421a83050042078ca468841107220ec3f3882d102251f413e839904e63fb4136817521ce154c22489fb13e6438c27093b287330c140108435291a20e441d882d28fa232c38c8201086a1d243628911073226fa13ec91104020c143dc859104f91ee61828267003a078c00780ab1fd910364888201086a0c14797802103c610344958f2f060a10d41008911081a00840f187b913da24b612391730e331c642268900881b008449a8947126650ec4168839081924ae50989f70f3a091c9668c2f04f2429a3dcc14b040210d418281e30f3a070c3dc8c2d1cd92496315916a92230c140f281e306a2054c1008267003a003c257490192720c1238cc20111a20c12100c435060a099c79781e503c60ddc1c08981040224d221ac3051e5e07940f18a23086a0d741ba8a010402253221ac3050042078c21a8969127607dc4f589432952280221ac337060a00847978a2303ca078c480824714021c641a8894302a629540a289eb129a15b40e189d5063a10d44208394920307940f081e3222e45b48b782f91f0227aa478c93f13b5200641f88c310821f5c01081e32e5a2444a45439786b60e5a21ac021071207940f081e3063a47ec89a916f06020a3c0d0440d8f3a5e84a4688f0872f0c749e94305860a0cdc1828e690bea078411c8061081a0e5c01088f72fb2181c4c8440d860a3cbc0f281e32e2e0a0c19b8e69081a200421a8607130658d421c844506a60d44bc18783035e4bd4934919090033cbc4a18924886b10341cb843506e60c744f544359e5e0e5c20689d5125625dc21a440d860a0e5c19b81e305065c5c0f0844b011a086401081e5002e16ac47a918b215e0b2c88f919d05f237343fa8801081a467c1ea91a521ee27ac3ce83ed25a6240221ac37306f224ba1cbc3051e5e25e41cb83371e5e288cb8b892d13da1c64509894503c60a0c3158e690bea181c21a49458a8a02a449a493f83ca078449f492d9e5e07940f0892d13ba24fe1968f80925b3cbc47a82ab138123d60f29178872f3cbc4bc89251e5e288c4bb893506fe2702182cf2f072e0c1451189ed11ea0d9c4e048f59e5e23d44ac4305860a0e5c797892d132a25d447b89450f3a071cbd08e7d127d24b6797971711ea02a4b1a48f5802e0784007911f215e08740378fa6860b0e5c010838903ca07840f1896912ae24b43ce88f5223e39f48af91790166071c49082910682210441c81a12af2044418286db0632255221ac021143e284c3338434928b264c4bc493f908220e4010838903ca07840f1911f22be45e40fb8291051e0d044b99579034224c636d96c0925b25a41b08956924b260cb1a491f815224ca46dc0a9050110d63cc891e872f0e5c4b4894313d607940f1835102a6253401081f71e5e288c0f0911f06e227521cbc1e503c60d440a98f2f072e10d449a8373125d203e01995a8886b008479781e503c60d440a98397086a250c40781f70e320de41bf89791426151446d828103c22494226912a924b0ce40f081e3214644648ac843722a24de440587f5089237348a748db9e5e0de44bc81e31e4d077635781dd0285203e4ee8379126110d64ac837912490e5e7978021086a0e5c0fb880f12a110d60f281e306a2054c1a9870f12861c644ee897313ca24c40e1854508690e5e0f0909703ca44cc0f1911706a2054c1a9870f0e320ce47978945101e0e5c18f82d905ae44d48a590390dfe24b2407c1e503c60d440a9871912b2258c492879d0386203a21ad22f122251d21cbcf2f06721c640f281e306a2054c0f09117028a008421a8935128e1e741908397108220e441b935f27e224fc46d942a927f150449f443583c2425c0f191170672254c8a4895d228a10d42239141227e4de49b28dcc92bb078484b81e503c60d440d183530eee1c6429c854b0a9a15145278db30b1e10f489f495383c23cbc19c871903ca078c1a9870f06a2054c88b9133212e3c9c4a2c97912a2262449383210a8a070c91784711cda00c416c85cb2ff637b24a1c1e503c2078c1a983510f0259c249cc1e322d50ed631583b4923f4db4a8a491b8292517a0e7c1cf296d2446315808d0511164649980931209146610e8fa681f7078c07d44af81562342230d2c721b5117e22f846112ea0dec499446186c60d94493445f92de26fc1b4892e88ab0c8c1ad895685e3) (q (ReplayFast.packedGroup 6 0x15cc514848715c528ae1be8ce29453288c51385730aea15e42a08ad6944f15cc2bb85751b0236142518d76944715e4511853b0a7a354c2458ae6944715d42bc8a1f0916357a50fcae10a8e2bb2509c539035606cc0c48f67031602343c2877d0ae615e43af862b088a10e4327844b142649a42ba85791e563bd47a18517099a35346b8937715c1284e0d985390356062c3c2877d0ebe112c21c844503123d9c2b9857514263cac77a8f431433145c2668d6e942714e43c2877d0ebe193c51e4a0f802601ba506c1cb212927ce4f98cf48c831b9437187890c8248d2502c32f0dd253c438585e7286e084c09f92c12655280e364854d0e89280631f864b0b6d27fe321865512c927f604281372ed927ee245848d1ae927de2e484e50e724c6446249f3967e151467649e9907e230c3cc8667092a27a434749f18126547a4f7c6e70e0d27b68bf91db05b242d2067c1c9019d26b63cf868e917f02cc4cf486f8a8a26b23ecc1c901661e7c333886f10ce1f6444e88bf01a25f2c1ff868e93d70fac6f349e9839202cc42088a50fae5f2c1ff80d093cf415481e82d9204927969ac97e693c3181c11e49dd87b640624edc92b027527662e886d893ab173c32e49d180b63f524e7c79f2839272e2bc85750ae62f945fa8bf702964eea4e1c093288d270649d8186937f02243138260937b07340c449bb839a4ebc0c2495f858a434a179c2f32aae2fda179cbbb0f4a4dac5ec895f039a0bcc18d831d178e0e3c08e94f1278e580439394b10ea6261412c943702811d4e0fa85ef0bce1172179c1cd2bb64b545fa8bbb26d62f6436280f30aca4cfc41e882105e60dbc1ad8b9b2a1a2f3a179c2f30552548c9e38bcf178e1d4ca8549b9a1d60b6c86249b7817e00924d9c5750ab24c049dc879492371c5c48d49afacd24e624d6c14b27ce5694b3049abac7e11ecbfe49a780a616ba4cfc49503924f3a4cdc48d21f9017e2d585e70bca017c01249998c061cc44ba816090ef21dc45c49958e4a1d6a4c9c6a113231e243bd8704931b179c0f085d10df64c04bf486250b6d034e2f380d28bd317a4bdb45698ad2008a008c011249526260089810930b0044bd44983802260924c0c011308525fe008950292fb0044ab741938022064a4bcc0111d9119d6008867492ef004468449758022608a4b9c0111e3925be0088dd682b300440ac496d8022380a4b5c0112f5525a600894ba902b004440a496780224f324b2c0112fb5258e00897ae92bb0044a2e49598022601a4abc0112ffd1906008864092ab0044b9f408b8022022a4a9c011274525460088f6a929b0044a734947802255ca4a2c01128dd250e008933c927f00449c2493b8022536249cc0111f8924d60088f8692670044976493180224d8a497c01126a124b600892d89257004496b492580224b6a012c011004916de00885b692430de4b3094710e91247e39c859291d7165c4754911a0f642aa47cc0350d5a23e2409c813268d242e36485470e8924163c186a692033fd410f900a90d706c443548ff838e0a4a47dc79d124123de1bc897e91e7136c47948f58cce24623b4c3930ed123c6246921691a30de491746b18aee1ac23a1c1cb0e850ab60e398028227044c15648ab816a5f82180c1d5060116d603e928a876314441d842918b6a0a4227bc03909ed20463d19702900758bc71448018e4a5a1a3e3c0311c1d1ee62e493f68e33071cb97466b8dc65f22309c7a32eed16c60c88e108b470644749459183223bca257c1911b6911a60c88f4c88bf06447a544558322390221ac1911bc110360c88f28873306447a0434383223c3a1a0c1911e890c16008828d00424f22181c5452cf90c06234966e857714444d542918dda0aea147c4e3210909f61ad971084db070c40142478c0e5a3a100ca25212642b41108f8c829b5d3485a411191f6458a07dc53d2855007601081e301f60a3ca54827d051e03ec123820100420e240f281e10aca184c3278455086a52bc2b6814d11ee02cc0e4801d011a09b44be866b09165314a5a87d302224d7c416831911aa4cec180897284db09f4a088200803b0804123856504fa1e9c327934b0b4600742d8800f04da109424c97b484db09f4100864f04d909f6123820126d6078c13e80fb11ea0a441478021071207940f081e311ee26444bc80b30cce071c3d0941922be447c73e883906820d0c3e38303115604444d3897285230a3c07d802103c652a2147c0fb03ca078c1008f89004224141828975052227fc14789ed11a21e84046849325a50a460f281e304023e24148426d848e08042b285a3001e528207dc26d081a0e641ae835b01f625ba22ac2010f4e091c309864f269626221ccc28f073110d612386131cd62632206c1e503c608047c4826d05230a444ba864f22d50ed67fc82691fd10a46123816303ca078c1008f890ca2247c144426d848e08049b5826c851f08049b5824684db0a3c1cc826d05220e640f281e304023e24010890513fe26fc4fd81c70cce0dbc24a897510025cbc18e88f085230e640f281e304023e240108291120a27fc4df89fb038e199c1b78455092a25d4400972e85230e64136c02103c60d741ad89cb11fe25bc4e7826d05210e6612381e503c608047c489ed13820d8c4c189788523072cb8b8283011a0ed2123c247051f5054100427d8506) (ReplayFast.packedGroup 6 0x6acb184a2983564c3a50cc1ab25191c360d5870c940b06ac86c49cb835654da4a1c1ab128503a60d580e8927706ac49d498b83565292027c1ab009d24c60d5931a91bb06ac46e45ef835617ba440c1ab243120760d5881c8f2b06ac498479383564c02354c1ab267115e60d593108aef06ac35440df8356037a28dc1ab0f2906f60d581bc88bb3f44bab426d83860dc44c5826c85c30734936813c8563259438341b9835627441e941b3835607843a687510c8617bc2db41ab836606ac0dc85770af20f641f68f491e3106ae74e81b307b606ac75483f3036506ae0d981b905623a8c2bc96491e2211741708ddd08823c8c0d5937c88bb06cc1dc851b098e11720d5c1b90af259240d5884f0ffe4c9471e478b80a208d4a1a477d86f250320d9ce85037206ccac48ea8836706cc3be878b0bea1c0a3a9c49517cd15ce2d3859f0c1106ce0d98f250ea63bf494a8ef90af206e4b248eef09e606ac2b9857719d2144c66f41b383561d4c77e8de30aee4a5477c8579037206ccb248eef09e6337a0d9c7531dfa06cc7544753ab1e06e222ed2951e290b8615884431d4506e674e82b11d461d4c0dc82e11b523aa421d83f91b6d0b8622e888105c229146d741b987720f6c0dc47858296434228dcde30a363c1c71184c71ece3d7a28dcde309be132428d8e088ea70ac475183ff07d20fec75481b911024c8222ec881149206e478c42f399960f1466342e1856210ec75141b983663aa44408daf07ea3bba0d9c3f3148106ae0d581b31c5a39fc1749626836706cc0d581b91b4636641748a18837306e41708e471e4a0ba476f42e183720ffc75441b983661bfc0d541b39d6639fc1758e2c835739e4179831b037206ac3c581b303ea0c5c52b41b385e60c6c0dc81ab08ba174409e82f305c2086418d87930f0a06e43be81b30f162944b578315062e1adcb0087530b6e281412c835685e70c6c3c5877d0e0d0b8617982e114520bce18d81b90356588c52a845d06361e2c0dc8a5b062e179cb5785d1062a1adc2db82b11d464a543c28577035606cc1798e471c8637d471280e32c02582c2798e372b420d5c7278dcb04aa09ecaf68b9a85e715dc2bc831b0f1606e452d831727960c5435b82dd14ba296494a857714963b7c7698edb09e60bcc5f589cb1601297618d878b0372296c18b8a5508ba06acaf64a5b863606e40d58a5794a204f252aca5514ad29663be878b13b21c2a52bc31b1495295618d878b037207d418b8a5114522944170ce5105c238da529c03d021d294618d92c31d6a38bc1648e36949b00ac11388309497292c5268e0105ba3812526c2e305d23b12525ce331bea0b7c71b43d78bca0f5a515c5cd05c628aa524ca491b7e0f7c77e4a4987d20f6c6d44a478bce1822522c3e907c236da0eec33b03b9290e18595069483584c2bb85791dfa3bbc1ff8f491b5128f60189596946f172c16c8a2a9467172c16c975a8da303649b945978da2165c9794a2ba4e651a42ef457594ee29c429e8a7285630ac43be878b0e1615d451582b108ba3aa410f8e2c8aeb0cdc52043a59956177a158c2b11482181c2b98579146649a474a42b194561bfc51e82b10efa15cc0d58575146e0e94bb483231cf1290651e82b10ae615d452049fb93f6353a520caff17de14fc5f64a3d945629042ec8a3d09a237f2520d605147b28ac94a8a3d1df213647aa4a3d94564a542ec8a3d2b22385251eca2b252a3a2a515c77d0f0a14e451e8a2b0eb128f61588a41147a5752520c5730aea2364520853b0a822e22520c5750ae623645c28547170128ae15885730aea29045158a451486291c52488d90a92193c6c14a498ae615d42418b80948f14ec2a085431712193c5c34a439486150c2b985750af22dac2a48d5a948b290451585730aea15e452285430a9212146ad4a45948228ac1588485148715cc2ba857916da14ec5b54a2b948e290c7b38a4509d228aa522ce231ea2139c5224a47899e13347a88a45887a3c1a521cf5f1e86139421e8ef894830ac429c87850efa28f43ae95d4947b0ac42b98575147a39c45bb4a3d8ae615d4b0d4a3981262b8a51bc2b10ae615d46718ce10a7e2ce2519c5730af228c6303849e945f17249eb92729457388c26784e51c2a57bc7044a2985ca3aca50cc6ff1e49284e15493c6856314e40d581b30aea062c0548a1314320ac45118a27989614f46224a238a8e14ec62b42b1836614e40d5818b0312284c5118a191ada0ac451385470a761df40d5857519e20dbc1d18d42944f06cc29c81ab031606245098a23143235b4158877d144e14f4673836f074634e2513c5751ae60df467042b19ece15d42bc8edb1db210fc21684451da23b5c77384cd0a2e57dc6a68d7305621ce475c8ee901c64b0c19795e1078a3b4a50cca23036614e40d5818b015215cc2ba8a291456289c76c843f085a3b4450c8ed6945715cc2bb8575189a314c2518c46944f284c5148a270ae60df4515854119c528ae2b9857519d928a65118a130a7206ac0d981891ece062c05485731db63d0c518842d088a3cec39f8c5b04ee390a511ca130a7206ac0d981891ece062c0548573144628a476d8a31145e311c5158d76946315cc2ba8c531b0a0df46764a2f8ae615e42a08a2d9ac6121c5784a299426288c2b985770aea15e45148d5b2c2a355a514ca131446)))) (q (q (ReplayFast.packedGroup 6 0xd4a7decfbd247608ac86e5097a12e47ba84ec3ff1f5542662a48547160d117622e9546a12f3ecc1f591c494b7296cbfc85b6a1230fb498a508da26e435c10f92309fd7088c1149098920324047f550858ce65d927f9cff31fd142068df91b107b6474a83ed0b5224a086c8c8507b871a06f283bcfff216209ac8b0507187da0f848d74b85803a26143ad4069805601a2294c53b17091166ac78704884b109429484589f933f244aa506f97ba0dd458140df9256009406f813ca037189412f4b57a0362d5c5a6836b16c941b61c785b70dda281409250638c4a146a82dd19d07ea3e9a81cc7ad0e061e343d68703304e40e282bcdd11d5609e471450398f022942819c539281d40a685791a904563e9a80fd7f104bd2d5e1ae837716ad406e1ba838106d2345280cce811b3a0fdc7525011a0820bbc8d6500fa3d609dc85c500b9cbe09a47145005a16a09a48b143b586de0dec1be8b6484df54bc1da827504de42927fdd1e907de46d27fcc2672b5e3fe246bc8d7215e3ff413c91aa93c741444f190449ff3397ca988dd09feb00dc8124f8f87f246e275ac5c71f1d38ce75a8e3305ca42027f8d40708825e0a7f6c61b25e9049e09381b525e93f7637683149fb7074cb1d46378c6e04ea0fdc1a7036a07ea7eac4ff0a3518a631485b69f773eec11c4fd1810a098a7e6c5cf1ecd3f26020813e9f8b31a465a8cdb1a7633aa7ddc5e71495361e14c82389707361c2a5853d17053ebe3c4877b0e0d3e6e395872f12f13e66be993169f231794bfc4f87871a146c794c6a91e513dfe3c681b70a113dc64b287029edb1e9ca8c4f6b8a965c1a7b3cb730cb93d7e37282168d2b175434a86d89eab4c5ca704f51883a4bd24c9c7ad132524163bb89049e9f06ac1ea4f4d8036030a7a5cc57041d3c1678282c29e8b015410a4ec980263b227a1c03b14913d063d28a449e7719cc146802107221eb44b2851a9e5717bc10a4f298e5616da764c0091d911bbe9e886ef0b6d3c9e82d8eb707e637868198de12d36442a4eec9dd201e0f9c80949dd87e62772792cf2521da0f9c8794f2587e60f6c87d4f238a76151c6a14a1f943e14ec29e8ae69e3b0e442f4936095ab2b542448ae29e33157c24f4f1581d24e5a788c5e907a51bb637886ed0b6d3c3e0ac8534881f1e9414680210dee103c4c246238c46146a786c6f70dfa146a783c441280d2df60e68b7c9dfb442487883dd21f13be6b6482a09deb18742db4ed1851a00841c8861d05323b42779c0852c193bbe7dd922307ea4892774c08101853b9e5b183691a253b8e3bf87910d413b7e76f924907ce48fa76fc3db07e6494a76dc9650e093b6680f8f7f20213b5e21d86a29da7264491a4ed19d521972767c7a50eb53b2600a896a9d8b3f3c2418ac69d731e043bb870496f73ae41bb837516f53ae669c838116b5016603e805929d13ad6719902e80b301f4498817f00b2250a759c1cd10e93a1632487a70d2a1d3474242bd857a16da700ce0124ad3aa64b287949d4704dc0978a569d3b549c4fec08113f93a5609b8e93825e06f2745c491199d3a162f785b69cff1f6c38485d512c939f64b481bc9c4f038c012473f8e721cfc8d649119c4e244273cc04d2cf139c62ec908c9437286c7f885bb1fdd286e2e085c7204104861d782c10242286a735c7a51ca324bc3ac4e4f8cca4592717c2e305ce43023e0c92b0f81096e15b825b00492a367178a8c9c8f5cdc8ec4e4385c642d2720c7790f121a9271ed2d12c4938de08e8a1a9c6b1adc4bc4e3385c60b9c88041ebab7207aa717d6b7090e3102546ca8d152138b63c385349c4f0bbc8314e258b9600d47a74e23973e2e445cb8b9b07622e3270acdab123f4cb448f409580620252708c2790c1e36b20bbc60f02ed020e04380831451383e8f3873923d9382687f929b05b2486a702c3c5237d380eb8d8ab49c030bbc8374999940a0b0a00bc015002e004c2ff899897772eec24296589777336c2478cd88a5b14b443545938e7e164a5dbcffb052528b651684912ddd2ec65dd8bb717622ef438f8a7c9bfb25d429a44fb8b861ce427d891e869f0d3c1324df5871a1cc428d4de7a172413416b91809bc70ba417590549bc340cc17782d72439375e6eb90af1bbb42b416f90249baf37346ead18b05d240fa6e6c2dd059645e26e5c2d705c647fa6e0c15b02ae00926dfc7070dc60b0a60acc190a2230526dbc511199536d633896ba95032a04243849117cd36be955976f2e8536a6248829c9b47069ca314da1871e04740de4d9b8f5a366630393da9b1702ec24f4d81866e1ebc0ea86e9023a53c4af6870a9373415c4dc90289adb095c0ad947f0545359e2e797809abf13fc29285271a13146c0d5963c99d30754655c11f0279315e02c80550379313607786c11ba9311639285590ebd30be5208c2d82f206f25fac8d723152fb604281bc97cb02d433294b293a30cdc09f41ab835627424c6c1ab131917a60d585e893fb06ac4fe49c18356270234ac1ab0d292f3e0d597f4978f06acb454b7d835660e25b9c1ab30552c060d5983a94e306acb70401183560042530c1ab1f31297e0d5929e881f06ac2074a5d8356368252dc1ab2fdd29660d5961e92c706ac4b14a5783565b4a35cc1ab0d7129560d597e894a306acbdc4a4b83564ac2524c1ab280129160d598049483) (ReplayFast.packedGroup 6 0x4ac641f88c32519267e29e9559133e22740cc888727cd28063728a00a54b3ec411390b8a193203486497c6a53f1bec37a879514aa276294dc54515d54a5624795a6a5271acc3a789d8a51b18c4345528b8cce500a944c5d32f0128063718a00a5030b94857527b81ce0b1293bd2b9231549ce4a98476a2532ddc69a835f1a3914a646c85470a5143c6660836119e916862d09129199141e68789078a42734e42a58b5aa1e343c416b9212a4971bf452a924aa24316b489048ad915a0f52930cd490a7a350292fcd1106ce351a872c2eb2e11380670090e4a4b72bc41b08ac28917122c92d8af1091a358a92dc489092a2b7292ccc3311d2311a925c7331e1948963229224a2331ab451e4b7b96f6312c6198379162922b645685e88d3f1a7c22950a7835a429a2c7c4490b1d23e68eb83e7237d14de47c89e7122236cc7fa415982b214da6c4c68523e1122e5798d89091635927d0d24b20493b9e01280e781ce44625aacb551dce3e82792c78d0efe1c2a77ecf251df93d4e3d78f52a2fb1c9c50c47058f1a1dfc382502d99da33d459f8cc1029653949f34de1a05a37828aac5d516e61d3432e5069976a0a745de452d8a5a03a2822d15520d20f7482282cd22f9495eb7586b720f703ac073907b058138be71790ad207e0bbc8cd42dba07e466c16d9176a4ab0ba416b9178a4a70b946d94ffb8d6e1b627c7cf8f1ff5493e4c285668c47138481f461f8c3e188a926cb7914de12545bb44b7896e59fa7ffcfff006e00cc7f14e2f9c5e40941729054a4970bb48604e439c864122908d2112179492610f9130a4870144bbc8f2aa4831d3c8ff4f2b948a3caa7c7d2411f1e46c2920c3ed247f0fcc8eb5011a02242ba91dc38106ea334a91bc6d70f2948be31286211e19484682882ef23ed296e1c786e916e5279e9a29211122324444f346918d22296a916c76d28e9489632b8c8ea43b4e5c8f2521b869657941635219a7e64e2c3b1515980724562378c6f1286d485e2d2859d0c11484647c8db3077a4304aee90aaa2e30fe48b8520780a658f28ffc7810eee1c0a8e0d771217d46f65cf8a79092a2e828c2c4cd254145ee2eb83c0a2e72f5c5f9837915fd45c61f091c6a2df5ef48b791b509ca479a647c7a5191d45be26f84db236d45b681b84cb224d458e91b890709c647ca895d12b23de087c85d51218b3e19725f4d12123712dbe952927d07ba4a4a4cdcb6f14ea122c5c34753acae2fa4b2b899b0ea545864a9847ca2bb24fc1524fff9ffe00bc8214275a00e42f413a91a8a2b300cc7f45121a242087c8585073a4c241cc274925c933b1e744ce5155a0a242f416b9184a14f06940c24b838af62e0a02cd5c700b137d63d68df484b7078c12d41b38caa06ca526c2e51499270e1ba89c29f871534b42491b86ce246a501c37f140509c6244827092171e6c48545a9834e16a24c4c01d131125b600e896c92c707344b14313a14e0c4a1dac3b51f85429e1b790a68fb312543ec497fa94625fa8a0c7a12281454601995fa928f00744a34933803a24ca88bd1171ce9453e0e293409adb02e46b64a01803a28028a5c01d0b6d17be0fa85eea2930dfca2f40db89ae036a8a2c789306124a61ba8928a28709ccace4dad84f236b28a0c5fd2f0d44fe1b393dea27b0734bd95137aea25d02106d317041a5a8a807d00f2349419e812905304f23f8a15ec157057941968339065099648b2834d04321620b5c8bd4629803a18a2833c4c709c241a247cd1bd22f642c447c90429c6738cc8334425884a114a89ac7b32de1283e0058a0ea26744cc89a837306f22cfa867c2eb05aa433a18ac3152d5e24b27eecfdd03c20c4200bc7ad0d2e005c28d506d8d261a642f3906ca26b333c1bf8b60a2672e246a3837119e944a669c837f16b52576b57895ca23f1ae42834ed384a60d62328c6070ca23b4a15ec01d057a0d5a88cc0eb0379445e6c7821b1c51444e8899117199e0d946885117ac220dc4660511396c258445a9510b9aee34741b08d349f733ee41fa91bc857b095415e83549047208c65c427d84fa5dfa314c9350c5126063d389810d4219b44c28902a213021413250ff9f6644ac10e90ba87632f645ea8bc307622e9a771c7692ef503a60748b0092971e6c4a584129db70bc408f964902813a16373980e9cd30dcc5d149678c0e259c7348ed31d0a08ea769ce690f4e3b8c76949678f4e1a9c4b386a29da754444c08ed311ba2612742c1f51b1e1e9c324863d1d0a3b6a4b3c66f003a259a87ec975126a146a377c6ef0a3543ee40a881ca1c71eb44c05081983a438c608491181e624427e1cfc32d4e30f228cd0af0a32447a838c67321bd40b681683db1d6d323e4b28f710e9a146a1ecd08120e2470c1ec91b49847308c6198c8f181143e662b8212a1ef409410f9036a1db42bc6d9919ca1d71aa44ab50e986da309a79fc35f1e7d438e1bc8b0a9f271e0c3af42259f2608948aa821d22113f0e1b98371163d367e7e1925f07fa49526cad255249a0f6c92042219b1e367c110821b1b2938c635b89349b3f363c6cf821d1c61436e0fa82110bdf363c2f750d98bd23d3a34fc69f26a6488286bc54118a543463bb87830d3d38b60d88e2ca18b5dd4bb450b7aa9a2bfa854c3b5166a0ddc5a1436986d22cd2260c4c123c9429e1ae837516650d4e1ab81571332)) (q (ReplayFast.packedGroup 6 0x276051809d12564e7a5f6c08117d93a2e4c592c68137003404d4e69814a027c4954e4f94ae53a2718c6e70e15364676c8d911f060fcc7be4d9187ea0ffc8094c3f9d162aaa4b9c973171e39a45ca40d781ae062260acbe1053a3002399c34d0e6518a63728628978b2e7c14e8b9497671eb400e8df514b12e868d691ab0e72469a135cf8d1f4609ac7bc4b97a4b62b3a5c6d6f32e2a29aa4dfd5b120c63d1a4b9c97317c20dbc5e0497386fa0ddc5da412587ae527c092491f9f2216dc4b9911e84231ae425e412580b204fc11095e9137e179c30190c9024a084434b93f521fa247a4dfc13f103e08045c6801d21c6180c83687ad137d2e3600e90e30c0641b45f54a8f84aa16da52dcbbd17822be441a8bb2937f4bfc0ae9752824b180c00e90e30f5a5f7c72086a525ce04947188706923f1eb400e84a50e0e29144be821104a24afa2f1c67312fd13ee2e3891f21c109c6bc8815c8117133c27d405980b226fcbdf8a5b151e01640459557092e58dc9ba82212bd207540a08da1282a4b6c08d97eb0bc60804138850f17352a3ebc1805894b7016424e913500b1239e2b687150f3219941c392ee8bc72e646248a8f162a312c61f81c10f322f92045c8e700b23c1c02c88e70bc61c24c00801d0eae022a2f1c8e700b2178c34d8b8c8bc7296c2f085cf0c12178cbcd95630e9a3fe43c94b8d80b2239c52d85e1021200740d4826f182a2e3252dc445089a60024dfd7830876501a473c059280e5e0c22188d68e671894399408b8e1207f4a1f8e7f2241016602c808b0e12175494395e911ce00743218c8e91cf016404587090baa1b4ca1f865c8da7007431f8e7e8d23047c37786910f12364489d40599e5e1b4c09f93752582022c02c870927064b0c1aa88e712e32e545c88b8f072e2e4a491cbc517ae0c745dc46d39e5e1b4c0459383250e01644738b9f17422bd45ca8a7914b612547a08b8f172225c45cc48e7a2d6235c1108931027d1b4e04583d7aa221f6a138d64b2385022e36988e704e23cbcaf48059027e4dd400e8b8d07ae248c0e6810d0282022c20e8954924700745c6862b0bea09bc5cf8ba114f22bd452d8f9d0a7e534c5ce43d7844210e422292d925e909c647386d3027e57a4110805926ea26fc797801d0ea62e3413881cd1d6604340a0811b01160f5c21591bf0222592a138c01d171a1d4c31585f51c9e09c424f811084e32e8453c8b97172a09c457a8f9d02d6248a5c6c5cf0c3a580c4b287a50e0e455450c8984937f239c2258445226d239e36985f500b24dd44df8f2f11ce4fcc7e58d0f173e2e8453c8b95171a12540e4866711ea502446388c90a721f5c421948b283205aca668af49f973cbc36989bf11ce04fc1108059003a41bca74807f25b2607423f84430bca18242e884a52f9a45ac52d48e79e5e26fc36985f500b23f2c6878753173e2e8453c8b97172a1e7c33280b527da1a3c47388c7114a0fa4be54fcb803a3f2c837c1cd013e3f227e5c0590da61d4c797808d137e17d47278271093e0532138cba114f209c45cb49bf8da604fcaf4822126ea078c87589bf039a04344aa80891f964b6496d847e9f9704fc11089310da643ac02c8753093e391c8e98b9f173614345cc49bf827e08844988f2f0da643ac02c89bf0b3616742e885d325b21294837928108fa11fc21497cd1f954a061ea97b12c3941be3a9849f20dd26fe09f822112621b4c875805925024a944df8a4729f94a9609f80590da643ac110893125024b6430485e508fd4a063a9849f02ba391cb2591bea0df5d3c8e94e4f973e2ffc5818bdd20de393c5f350fd83c64a7a5f5cbeb17ee143c5f74beb8a22144c5f550eb8da604fcaf4822100b24dd408f93570dce3e4475994eb0c12174438387a51f97235c52dcb9f172a2e8453c8af528ae2e8a369d5e900b2180c2ff906d0da61a6c52d90eb173e2e6c53c85111f9543ae00e8693182a09ba52dc44b226d1b4e09f90c90c0617fc83680590da6296a864c01d0f5a4f1c37487072c021adc8754a5b8f5a4bfc8b58a5aa0db00743d6813f023e4d54373967f13de06a435a90fd2b0d1b4e00e86030f5a1b4c1c794f1278e1ba43838e3113191b4e09f8059044224c483686d30932235c52d46d38c065f7c4df86d2a0db00743d6811f26aa59fc4f781a90d9a1ad44ab4a5b973e2e445cd8a790e3e2e5a314c7810dc618a2498c1e3008201f4ad8892b126108860d393e280b31174110820103c2179ca6a8141034e01642e785e10c121eb460a93f5257e296c8364c158c3a4bb202cc13f0402179c9ba92b90ae64b6430485d1094a016495f9701278d016609f82012572179ca6a8141034e016430485d1094a4b6479781cd11ae49dc60a8f412501305610085e7254a432460a52b9827e08042f394d50282069c0f093750f5a4ae49fa8211278e1ba438396010e620d5a95cc13f0402179ca6a8141039a069c95c8221254a235c97986970ce22a3496b52f38f5a07844c684a513de1c1c522897d25ce0964a968c14a5db1eb430185ff12fa4a7c38352db8bca3d3a96ccfaf0ba25aea95cd5cb00b24fd4a1a5281983a306c60c8b0b1512515c6085277a57249dc94091aca54b4a948c952d7a16a3eb41139190a59b19f406082a6a58f52442db52bf8bce55aa369d59108a51b3631086250f25165636985950d99) (q (ReplayFast.packedGroup 6 0x2b4a7b5cf6b2dc5355e8d88d5723a545a68b490bca477402c73d521f85a240f28f6ccc911d2338a854d23b215146be8209255215d26668d78998a30347b48c082d9217136be5b98daea4372aac9e28ab485434fd47a282a09e3b3c74152509980f2030a6abc4e1209130062b5856f0ae2355a581d09916063002905c43d22bb194c1d150e38bde085a15ec01b057a0992818c4c720613f8694e8cce9f2b0a5c77446458c8a3aa211fc23f1fc208a47ca48f391e627ea686d0e724160b2c9134b5d96ba0d946864d15a656513cb634cf19a2a33c467a854119d9433e165922284d338bcaff90d283bb09a40ee50abaa5a38ba830c72b06a9415e042921a986300748ae49a58f3e26921bec37d186140be04f94229ff3015490f4e318f5e38c225bc79d2fc5048e09184b69deb3fe482b45ab8b56438a760c6212155389e0f28e269d3b078c77a46dd8f3e1b7272ec5e11d51048635b812093671e944d940178362005a71ad5af1d3938060f28e34985f010461741dd85a207724bbc01d12ed08361069652970b1e945c245299d8214a486745998cc2198c2cc4d159c02338a56acc5b18a6151458d49fb9cba27ec56a4c419c5e4b248694b4d8ef655b24cdd64720c22a442468c4091e723cc2a6848a91e7266c8178495133623cc81749fb892a27ea0f5c03103d525a64b4818a86c70dec189836316990df61b7836306fa345230dc61b13a944c65888b1b163a1d0c5315005a00a4682160d251226103ae16182c101d64e3a1b4c31319720da460850ab85365a0a16ac2d52155080e1019652a57f0c1449f82a2a0271de4809529d83922aaa931c1c92d11458e16182bd05813f1e07382be958b2094a7d4a77adda5c2c562835f14ed367e6cf83f907f63f1a73cd2f508f219e41ea42ed8d8203bc93a40a3a53a501c1d1865b08624a747ff843d089654ac45782ed014639e48b142ed85da498c8d04e79866e39e294ec447074539e69348e790b5d4a0602885aea2c73b6485791ad20820bbc5334907a2c6241c8f684e923cd3f5640687631fa9498e9318b42817f11ecb1f80bea4eb26dc4a992f4a4c7476c39e91d4a4a340dc1779092997b32f4afe8cca8ad332e46668cad0ad2332a922d089254e135c94e521f852e083a7ffd60907453b7e1029280929b08144a649e7affa11ec8d946eb943e49d2358c6eb26fd0e8e35886ff07461ac411b85cf2f020f641d186b1046e04d49568a0f0b9e1784bc082671fe2111490f82811ffe579caf189e7069a2072358c6b12e61012e76f804b24891e3e3c7847ea48f494493183dd248d4ae692383a521cd4a964db847ca5474a8c55b849119e54a8e249848f156948fe85d888b236d46be1c682be8d630e8c35892071f1d0a7e127829e8d630e8c029865b026a0cdc19791af0dfa1ac28d7c267255a5e3c006802713ce063c161980d0b4e57027a8c025136e3d427c7cf8f235d1ac683581fd0d620f528d7d1d3247e46c27dcca5d03093e7e19b8d669efb443cae44b71aea62dc41fa97f296e33ea41f491ae846708cc52343a3af7e0e8c19b882287475efc18d83a326e20cdc6b386ff0cb6110422284972aae5d4c7dc8f7d20b61cf47cf816b16e229da1d1d7bf0882127c32d844508560cdc6b385e10dfe1c0423f81a7257a0e8c8b797530b42416a887d3f3221d02f6bd880bd01820f42499c933288a0a7a942c20512c5443e88797fd0b36596a941c22b2169426684c90b6853f0c1414f52818532253293ad27515c541be83783652e1949d6578854115d5497e887963e9e9b4cac5208f4d021d149635c8524a213062c9c69108a4b7078c10382991d51487e24f842b0ec547161699255215546cea7093092b914616632835b18ed2bee1ad8afaa23f3324685836516b502fe23c8477017e5d7a887d3f32ffa24cca02829ea20306bc0d38184898b13148d950f1a16a475c1158fac9f670c141514b8ba17647bc1158fb296e32e2c5b283b716e1208e6b38fd284fb208c9fc876904f93f56b1f820f21be015423f48238ed2208c9fc4a878922123c54349b7817626da536c05508f928863bd8a2094171de450548f3891229b20c0c18102f606f2292d3a90a4a3f5447950eb925e1d7235fd50725921afca9a4be38e4a610233fc2bf179e0b04073846d0cfd2a0e5f1979f150523ce35c939a91df23bc4794e0199ce14f46704d21af4634e41ad8d2091df23bc87584e51c0143ae4779185250533c629d854719e1261e4c390e5a4be0dcc1ad8d24a16f42dc5f746ef823e141c3bc86ee930f43c466748f3930e23cc94284c72545433e5c4854117010e162158384a1932fbc14e8bd68ddf1e043c486ee82334b241618119027541ee24f8ec2a0db0724a404345a0da0d12837cb8906ce2d4a836d0cf221e0b4490f502f933629cc2468b6ca0271e043c4878d0ddd3f2e83d82c29c03133c93a4daf8bd216da176ce0121ca4404176902e847f089c116910c813b02744dd4125847e194c7e5824102491a9e35386711b5d08fe7e5823e947328e45bb4fcba026194c7e55063817a2512809c60702493f2e3038058847f08fc02c4fa3aa224c2a581c54d16053e46569854b14d527c60e489f09efb46dc7d983df23893de6497875a9e0f06ac0de81b90176009276ccffd2342031c7d346ed8dda4c2a334c66917b1028e89984911719) (ReplayFast.packedGroup 6 0xfb60d381b50279049e1f6863f1f561a6c34c86930b9e00744ab86b90dde049c1ec4fabab12194c02c84470c7e112c1f686930b9e007440e873125ca58240058263227a2c2a743c3e107f63eaa1f6c69b0c0e3a4474c8e8720220fb44d38e809d0f3a441f08e86824f11d434d8653024e3a64808cd9d07f63a42093c5cf00b21be437f869b0d321a4c00e881d16e6249c35e8127086244da093c5e504e2049c48f412982523df2113c4dd02d2000a0f8c5cb00560b9411381f09faf08d47dec05107393e86085809a9ef310fc3514de3a60e000a5fbcbf706fe0de45da4bf795f20dcc57e4bd1a022378c7d04b1fa82e1c6258ecbcd053a2f4258dc93f1fad248e00e87a50c0218147bc486b8daa25e21d3c779074d1eee435892287571eec1d54b198daa25ba58bc01d162b2054bc242a7854e1d8a3acc759161e1c8c39089789627125cae64b11ab0e4ea43908758909321241de4b0f9d721d62586c0312b864cb251ad5a9295a18e2493c95723fd23c6478833511e2195451a8135124d2c2e13788af048d28d62ea85d7255a28d422290810882410445791ad215e0bbc59c4b098a1214143bc87810a6a2c0257ac03d02791b2e850909f0d95298e9cb88ee946b249c4788441088a04d40c64a0199e247b24c7c1cd2a75259eaab849e924f175c2e797be91e317542e7870891cb090c02c4845908a13848184845a1de132c81547c9831e5594a894741825a429a194c14b27f90c7e0fa8d8f03c248da123cb15063e2c6c123949f1639091e1238b1106522c5418f8b1b0cca4d845894329962a0c7c58d9783092e2c4c58a831f16361edc1c581d5124e0cd4a03855316320ca476d815d162e08441e284a30a1e4a42194c335162a0c7c58d8a63065238c45868b170a1e5a5a123cb15063e2c6c1238a630e82125c58988f107860f149a34741962a0c7c4c74327846a53f2123c06114c62c54193824700ce2bd458e8b15063e2c6c53197831b020cdc5869637162e143c24b96951625091e0308a6300ce2bd458a831f1636091c19b9636848f2c5418f8b1b03aa2c5c28794072f064c8c1238607066e3a649ba843b0dca06e43e44327863e605c58d431f8af64b142898a63039215ec5878b1d063e2c7c92a88a325ba0c9c3a0945511c91d065318b09016650bc57a4327a6ae0e441938b0d14c6072418f8b1f24aa22a4421889f11961e6c5878b1d0af6249c4228af5246a18ac50083370f5a2c7c493851b146a1c3c3628fbd0e810c9e18f857b064e23968408bf6864f2c3c1938b1c863f2c3c58e831f11ca0c9c58848e5863e204444e888711c90c7e586896715ea2c2c18f829d26ad259e5878b1d28aa2c4414e831b12cd2c3e53181c924fe22a4421889d110e1a042bd8b0f161a3cbc5889131063a2c2a587c79f11ca3cbc5318b1121025e82472d3c7124e3d043938725162a2c3c58c96f70a762394c068b16a68b1ba4a7152c5a68a2c6a493c92709024d144c7d7831635249e32f89271636263c58e81d514c64d8c58980b5282a2c7c3cc9351250e17d476d868f258a2c5a9a8ca6306360cd49a85363924e2c6c9b0c4972f054d461db8b10931f249ca4f8b1a924f249c2bd93510a72263c58e8fbd0cde19b43c1877b130a5f3432486931ee1263e53181c90ef6197c3c4898f162a144c97585f50e15263e53181c90cbe0c6c19a83371622263c57a4fbd9f7a2c529a8ca630cbe4d4458e94090bea17f457a8337250d4d469a887a326af3cbc588535194c619c458980b50ce62c240e4865f0f120aec9388b17078654129a3c2f1162d4d162488a62a687084c09243c987924fa462f53418a2644fa47ad72311e942de0b381ea9f271dec7c94b03960642da99ec5cf1d514ce609a97bea66b01ac9ba532d80624382994c1e31256098c130830514e145f62db917d1e8d4c862b2818c94db57245368216a637003400a806e8187013406146698cd22f0a98cc5650ec14c5e3128260a3e70d54aec509d803a3cd48ff89ff1d9d3e5e2258f968747175c1d14bf796365ca458846118c220f9c84e436990025e6c6fe436386260d8c5fb83688e7f1cf439f91f8940b47c439d91f28e672814399851a987b43a461e5315928a04f2988c77b0f061d6a832c47507b13956ac787088de3419472a431186221bc4a27530f8b8e5cf46d553019b1e4bce0fa823c9847308c5cc52efa33e46741ed91a4a5db1c24c0786d8a2af27643a787929de7235c779826e87ab17a41ea43b197d60ec28a9c3a3051537c60e5928a90d737c4191831f19f50d3e3938ece810b02144358625069d45368ab8ce289ab40ec8a984d522994b363fb888ca58f2e545cc8b9f17362e4c5ce81cb1b753eee7dd8242a53b0dc46094fbd9f7a15242a38b1ea41f10e4b5f92f4a2af123c672515583c201740124fbd98b6153458d423f847e3ef2886c323063e30821a5c34b1f8d2b1656288a0a1030ed484050a996e25664bdf505ba0b64692840d0a92101415e10d914c9a7755248cc4c2787ce483a5fbcc2706ca2c42153d4e1054e4b34b724be78f021ddc8aa436386c60da2365d10d214116f62de86ca8c233ed41f491c683bb18440ee4bc991d236da1d8cbc9053a0ec25e4cbad17ee2f2469d8be681cf06f407390569c7b38f4466510da21a086c8ab4ad5aa822b5292ac79b0b0d49465668acf0a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e62e28e649047208cba1463382ca39ea187c30f1e9516e67b186310f324f9228bd18b24ee42bc6e682e32c02410214ac667052914561fe972489071204bc192a2845702fc93440efa09a03bc1f9904281df409407782190456087c7c29281206d03be584904f0bb241542eb9053204a03bc8238427086641247f190670d0a3852077cb09209e175c82985d920aa1ce4812859f0b72183c0bb8fe3087e41243428633116622e445b8851112e22f4077904b099e145cafa84830a9d03be82a851501de40f44838a328a2b413c2618515209a241cbae4b098bae414c812842f08761124823904916123f8a7cac5b7125e2dcc3af45338f0610dc299922083bb171c0ee47df8ffa00d417787de8a5b06c42964e7f824e39fa617c183185d05de2e381769637078c58d45438b8a4c7a194c54306510a9e06082a69287060c4a14579830615e23d4c7a91f2d0c363c4830c9da7056c769464d80aa3e521d1c64d074530b602080ab02fe060c616502b8396498a4f9c9f320591b760e486dc933f12544cf50198ba24a7a72ec5cf1cb9402e1c8925a9d1700747454353871a0d4a296c1a30a5926ce39289b285db007495f41e583ca0bb2727c1831c9d09c62f282709fb3174487e4fcdab02490a28ec7150a7a14720e7c55b0152073a7dcc9852f993e5e39296f49ebf1ebc3858f531ebd3dfe5f6826092d300740e689689ef30cdc3844f2585164202308c6112e913c7e02292e29d9357c4bb34ec7a3b642d48d891911d7f0b941d24bf7a0ea43b2583cbf717c22f041b88b068a0b141c28285ed07a53aee2b292bc9ca7462c8d48229215d26b60689369135938b682b90f29c0700ec19b806e9bef1244ac180ce9b3b16cc2269100983f0a3c9224ba384f2222a5d0c4632c8105de03a8dab02ee183c13c8b0d0a8a4c3a5c1c44b1ef12c2e40e805896131a147084a379d9201ba518c1272e8d281616591888bdf08ec2f796f893ef0634585492585de0e92415ce03090e124466c4791835e069c0c34787831a091a39fcb832ec1163e2458ba28b1b152c94d44c5804a06ac4928fd91611122e5d0873f14090cee8d391830676459a17cc2f9098a46d217cc4cd09b247720ddc7ad0e0d060e24581bb1d020be42c68eaf09a63a5c0c18f1e8b1b38a417c8eaf03763aec73981bb1d020b641c783a4891706ec75d8e8105f20e3c7148eaf1ce63a7c2728a36871f200c09a9116837716341c782f908663abc1dc87870f2206ec3bf8f97087e1124af98e9125ea3a7c39c848a8b1b1dfc0d4843f0b1d0e3e3c8877f2b66049c17c8eaf1c521e443bf86a51d5610fc7408ebb007239cc35682d913ee110c74f42f985f20e3c7528d9d07fe3a621c7c38f026a39d21c7c2f906363c9217cc6ff2bd21bfc02082f92f1e3dfc74c911717d61dfc0d496552f050be6415858d2b620e3c9618d8f071a39d472f8e731cf60cec17c900b183d20ae37f95a32032363c0fa8135047516362c686ff0b1a04d4980458d9b1e07d411d8e5300d60074ad18e810432099c71484f70ff620ac1c792c30f2206ec3bf81a90f1a3afc2c68a311bee607423e81931d8d37de6fb8d8e946306a43bf858d085a28c43c881bb0f1a38b423f95871d8f4dfc23a4ebfab463a0410c82671c5213dc3fd882b071e4b0c21b84431b1e1e440dd877f2de24bd46fbc60724d23afc6fb8ec69d874a947614ec1aba60992511ca2321ae316a732c03329b91a4e3c8877b0f121a4c7e64cc5839a3b02265d1e9099647821bec37d09ce13848f3437da09a1364827435d86fa39946698c1d06ba3312732c7351cca0dac1bb8cb8908b211488144d5843608a426a4ee9908a0b8c1659059098e4172044c1cd01121afc760c13d04a6245235fc08902a627d435f8337039a054c1c68f4296fb4c6c161470395c6503c56446bf81120efc0a9801d1cd227d2129c01d1cd102260a9810b021a0224197812d14e20c1412980810d7e5a0c98b85ad25920d5235fc6bf0112054c381952306aa1cac8ff81fd111d1c0e1978335026a073408c92c30d761c0c3d680a91d811afe044812d14e2094c086810b060a0cd41c686ff0d7e2df40c18ec1024e0a2a760c0a305152df61c68089025a29c4086810b060a094c35f81cd2a191afe0408ec1262e2072129c089065e1afa044c38d02a6094c5148089039a042c08686b100f24af2129c25325821afa129c1cd071a054c085810d0d62022403e808104ae094c6d08b7d21351ac600e893b12a90226086810b02a60e340e6801d1dd21afc8158355031e4b0c16186b10e123ebc7dc9031136e272c96d811b011211fa7dcc183021a042c0a9838d039a007418282571f722552818c6bf030604340a9838d039a007481889cb1f7224ac129909b9f760162818c2210102030a815c38d0f064e0c252872b22ad1afe0a986bf06a13ba6086810b02a60e340e6801d29e24b046d08c57060a26dc774878b270654d26dfd2c31b7d404605e95329fd7181c1214fab844608a484d4f2b9fd64232773cc6503ee32c2506c38707063082044c1e52ba2022477344898cca122450644bd898612f49d4931b2ad10c363bc830d1331234ea5e88d294db4e0c9438f2a882b4c943fe87cf0fea2144018860f00ea1054a1380990a2a583a377c1a7036a2bd235cd2ab2c825d0a34cd4e12a6629b2093c607024d) (ReplayFast.packedGroup 6 0x524233dcf2f011242042ec85d10c2f46a42f5d19d07e646920c1d3c7057253c4197801d0cf617ac0c186170baa16da33dc32f278e0ae433d86bf0d5a29143d6865d0baa1c2235fc1fd1d711ab69e382b929e20cbc2d2859d0c3218741ab81af13124dd400e8099286d19ee9e382b929e20cbc00e85e70b9e16dc74e949126ea06bc4c4878a8cd70c9401a92cc8b832d5c2e0463988321d8a319d3c7065e1ba43d797d50e0e3d4c15c89d88b83091c79f8c3c8b2f5d0cbc08fd28afb42f413b91f48997006458543518f023ca21a5c019026224ea18ac00b0036089a14fc00b053d0b0600c81cd1cf90a7e00d829e84f7006409f806d01bd09d632f80ad264d089e4a6897e843f047400841ff8a961df20f9c00d056e0c520b4c8d7115e1e1a0abcc131832152429d824725aa305a0a1c2dd1f49039e073814302ae42f4b9586332ed605a45f484e11b660ba4bb1416981ce08648a397732ed604d401f978f02d245c49fd843b087e27da0b4c219228e00fcbc7815701ce5dac142843f22e24fea0abc1430432451cbb58157237200fcbc7843d238e0f849fd4157aed618cc2708143217a039cbb1974505d236ca0a1c1430c6607fc7f9802f01ce05a48a3821f2256059c0f98d0f238216ec51a87392b1e055a0f9d76b087a07ca10fc43b03e65daa0ffd76b028610fc0f9c3f927f5050e0a1976a82d3445410f90a481cf05a493781692ed6039c0a1c3f317d1039e04281572ed605a40a1863309c6039c22591c10e76165446692d1044e1124895416982865d8c0b491f5088a112c7c741698c6642f401a976b010a055c27180e704ee4cbc3fd87f9117a22d42cb4157a18249248fb414380323fcc8a3977313fa18cc09b81352ec605940a1828b11ae091c88093d90ced050e0a18ff30c665d8c0b280e7010a451cbb9976b026a2fa4956800307e64c148fb90bd04ea1fec44d4143a2f6451a073c0850432451cbb9976b026a4844160821f07e60f9c85889a72165021600c81692ec608648a3977313fa18ccbb5812f026e53c419a922f06a2099413383390d7e02140d78157238a4e640739093225a446c01a85c103e603640a187fd224e4b44738810509c22fa20abc6b716f9039e8e2939904f607dc207408580325dcc8a389fd02d248bc13286bf29e21bdc37e97630c665dac0978137003a3a54073808502ae057c8e281ff0dae19ac4d7913b06963b9c487821f09950d2e1a5912c83ff5dcc19a81fe881f5b74630434b87ce448a0ffc633228e5dccbb581350b42599c48784cb043e45b20b4c0192ec618cc8a397732ed604dc91c94fd0dee53c419a922f02d21e0c339867b0536103c74a834b238a05dc35f81552aae261cb278bbb19e22f220b4c0192ee61bf4a7e8f0d054a29540b4417784fa05dc8404169aee60cd437e97630c665dac91c81690a72490490681ff17d25e142708639183e168424091c52aae47b20b4c0ad2ee6451c19a97630c665dac09a923900c244aca0385b302d213745bb8b5b14de15f43a54639a7f65bc44fd4633a28e5dcc09a90f720a103be07790508b9b573c3c743adab9e10b41434391883211fa1c7c0190b9e1bec37a860116e626147b3438d8032492a15ec01d0b6e099439582bc87175994549435180323dfa16fc2dd05920b7c813413980d604e213dc27b06a232b41bc8cb686a30dfc1b88cfe84f72d1c5988373169506de1268932836300c42e38a3483530ff4941418392a226420bbc24d06a206bc46940ff9db638c204cc06b00da3702039c3ad00ea1efa00ccd8f1c52006410f81831d4900660398e7501323abc37f8e2900323a9474c83f91d22109c21e843f08763a347558dd102ee3a7a04cce991c5202646fc82ef0b96138c07f8ea5030638943ef8e972b6e1b4473941838032562440140ff9c5202646fc82ef006a363c10f888d0ff61f7c45e8e972b7656dc739409981fe026475740ffab46006204cce2903063bd404c8ea51ba23bac739801905b21ab474c83f9147a3a4426d843b1d3d01ce0398ea501320c6c00c81b70352562409c4099903e0062039c01900e6568c2fa831b0e0901ce2fa831b00321dfc3c6845928b50066740801907e63a6200cc0731d020e340d481b1072239ec72f95cf1d1a0064a3c95b104be3aac6e8860b0b8a09ec6e6827b071a0e2c1c78e29161a4c3c1bc90e880330e441c695cf1d1a3a04133801903063744019807501fe058c04c87cf0ffa3a041c787e481ff00640c180ff030b457414540ff9cf600646c78e751dd63c247394019830a457400c80fe830b099c0c2863301fd06161c8838d2b9e3a3474080ff1c52445c2e68b0c80e701cc12281a9036203fc91d808d030a0a044b040738c720914740838d0716060c1c7923b05023a9473d8e2922b2374475581270b9a13dca7780730ffa1f3caa194951d3e058c5aa844109263a4231ccded030603cc1c7862b048a343c7408e290c7237426f6c62b048a06a40d8828301fe45ac0468dcd830a258612386338c6637e2407c06b00da00923f2c4f71c5118e62e6803321c21ff4426937d0ff222d43e787f5101653bc40781c1263a58cc6f6880f0c7215343cc89610fca55c260fcf2f29e2168404495ac961328643854479936e11e2268d009018e4762147cc1f051e13a426892a08b2f1cec2e18596946741cc27184dd24cd)) (q (ReplayFast.packedGroup 6 0x1312358c0190d61020e00c808291a700645f648b580323d0a457c01914d922b600c933c913700648be43d580320f52399c0190e65223600c8fba90ff00647e34875803236ba434c01921f1191600c86448a4b006429241818032060240ec0191e9919fe00c867e9007006491247f980322eca3fbc019123d084600c82108fcb006478347cf803222b2348c0190d211efe00c90188f2b006493d479380324b6a3c7c0191fb11b3600c86cc8f1b00647b3478780322f9a3bfc0191e29187e00c861e81d30064074477d803243ea34ac0190d291d9e00c8c8e8ea7006486c40df8032037a3a5c0191d251cee00c8f4e8e570064788470580323c32368c0191e951b2e00c8eb28d8300646af46bf80323aa235cc01918ad1ab600c8d08837300640dc4699803226ca0d5c019035519ee00c898c8bd300642f4466b80322702326c019179d16d600c8bc68b0300645b9457780322c02299c01914c114a600c8a5e8a37006452e44f980322962266c01914ad132600c8a54886f006452844018032292a1e2c01914910d5e00c8a408677006443a42c7803228a215ec01914310aee00c893a809f006402742b78032207214dc0190f29096e00c8792842b00642bb41f78032146a0dec0190379078e00c980d0dce14b47594177892a5ca205bc1770f5a4bf435197df0c0e5e0c05b81f70d461eb4bef8607105e08545d3825b03c5085605b97830d461eb435292fd0c0e20bc10a8bdd0392181c5ea85f505362f641e289370a220aec434886710fe1d9c42b889d09f210042c084cd17ad0a6e00c801d0c0624d433687ad0c0e603434886c117ae144c7048bb484b70cbc96b421580ce3eb20fbd6490f160bc4a7881f719fa381467c41f783ee320c642871f18fd07de10a81f717aa1c7c5ee421597b207de0fb9124816f5e0c35187ad0d4a197c97e97df15322b3c56380b7042a59243c582f129e22b2cb508aba842b1a8c30397df0f5a29fc41792d714fe0cbc0f1d0db269d05de3d692fd2f06048e76284911f9d03c6029839c810b0d5c07880412c5a096c03e808502ee090c098806b2706250c19d812282ef00640f186cd0df617444bc860114aa043c07082bd1b0e0a6c514408580320d5c07880412c5a02142e886cd278e01f412d9567048a078c835810f2656276480c821501ca038415e86b320c219f414d8f3b02ee14cc4a18a2902b2075410082b716061d4c6868a5a810b03c404282c72706048a163c0f106ae4caa15bc4432f06159a091c04100fa078c01280e1287e47ca042c35701e2096c13f824d076658049e38123010a11747fc80510262250a091c0f32ace02347718123086e110c23d9783256a1d4c5828bff26b6300a091d4071606469a078c13f00fa078c01d892b01e2075409e40f18032078c03e803b12560adc835943f024617444ec9019027a1acc35a81a301e216d40128f3b00d61822091c25b056e50fc83593c700760d5cab381e32b1e048c1268f172df2493c12f978f274a1b2c583924682470adca1f81e300fa00ec4958357048a5764ab3827d2b1e41ac9e3803b027a4a1c0d181a7146e25ac152821901e2128416385670886048c34c86b8858f0b1c12f8d0d24ba4ae428989f2858f048cae0804a856f1adc12d82c7049a132415b931b20d62764b7c44c9807601f40f1802500a253c4b7542c78d6e00ec03e81e309920094163805129e1132698d943f2b5a025caec433b81820cea1abc0a904b50cee00c81af0c9a08ec524425f8a52551446c96191ae5096e03e943f1e8e0224a75951b027d083e00c8bed04c902e605c8f3482b72a1c542849317fd02e600c8027003a1b5c36a980f01721e0c49f820f245e097cb66801b02b65bac1aa420f804e1b5410780eb81d63e22107c019301e0cd419b80270f4a02e43c186d70daa007449f90db01ce256418d820f16e63fc434887530761083e01395ad066a0cdc0d9d16b172a2e4c5c78b9106b653fa05cc019301e0cd419b86d5004e3c343a687250e4e4904ad694070172406c8b581b301ce2e645cf8b9d172614ec19d41b3a80e009c107880d2afe00541789749272e0d5c5f540b98032603c7869241280e1c8c39387250e9a0cd419b86d50dae1e9401381b3101a0bc490c8be304b60a8c8b580b913364b1c1ab813502d216cca8d4357a12e055c615902884b726fc131898f02d2002cb0b41b3afda30c20c1c0190365009e013832f0dd2603c00c801d004e53c437485e70306181c40a88dd1cba2e120c1d4f1004e0cbc37487a5278e060c2648707278e0cbcb00813e83070064a7885e70f4a4f1c197801d05721c9c522895126222e14366921706ae08d49ba4027a9e24f1c19780270306580412d86fb099204fa12dc183278e009c797835d2c02410419782f7231646a48578e530a2e19aa0c1c18304b5132600c823526360b1452c90850ae5060e797802706ba4f1c999983d065e49dc8c591a5235a42bc8d185cb09921aac36788cf0ffe07c47d3958908ea4bba013cf2f29e20cbc0449081030619ec013825b0f16562493b8d6d234a46b48ce951b09be235c876425b865e1c22013c67b065e1c249e382b9065e0074013897900b1009e33d81831e5e022484093c7065e1ba417b872f1f5e132c9ba82190412096c93b91ab231642bc01383250fee5cea33dd3c7057219ec36c425b84b6) (q (ReplayFast.packedGroup 6 0x1dac01984df0b5e10a479982b52fa20e3443294b30ffe13dc72245af84f23912296c5710ade59aa285ceb1086a136c27287390b8615c477d84271c8a3ccc13c8dc688bf01d42b8856d30261bf221ac1ef1d5910366e183f51b8901de73080771de107be0f7845f0b5e142c758840d11e210d474185c90c1a19046f28de907e637ac34d852d18be3722306c4df11d910d6758850b08be07bc220840d886a16441a085c909be19020f7c45f0cea16bc2858eb11bbe103477881ef08823cda0f7c4e50c1a192471f87b9109e1ffc39a840d11e23ccc1f98f390d3617943049603043207bc73346fd8ada15acc0a452d908e212c428889500ee14b46e787352c05117e33a850b1d6210f42eb8435081a1bf4223845e8dfb15b42b5981910c22254ac885b109d2605233ac42b0b4519262b6856b0f7213944494641b032216c6be460d8b9200cc1de884710a2606479983db1e1516be2d78eb08b9b1ffc44c45af84ce168c7158441087a482c7508e831cee139492945438f5e27ba296c56d0ad6153a285c4450b450e3615a92e90a850e069bf950503aa1ebca0386c12f050dde4e58794867328cc82043079a42332465d836119cd0abe0e3975882270074182824f02250a4e07381b2846350fc1c641e98ec617320f3c03b02fa0f120f1c6f1108a3ba41658dcb20bd077e1ae918a83b700740048013023606043e0419d803a043409582c082bf073400e81b5009a02ec98a414f803a01b403582c0822724ac0de40f9a5622682051ca9d029e0c6c19a8c8118ca071c07c839506de028c60440f9953a053c19b8bab18ca0cbc637833519020c6c4d48841114a1f5c4558c8b01f2044c64d87ad07964c8c64c84911b521e8c2888c9503c62ca4b3992cf192d044e41f88c3107a20944028067092617f43d0868b2ac21a3c118822f0b8e067405787710c1a07a41838113055e076a07cca9d029e0cd46408337175621043eb88ab191620fc461865f0ce2326c24985fd1231028e54e814f066a32040e38c65066e2eac18d81e701122ca41b8839510821f5c4558c8b0146197c3388c9b09265d2a051c14f18ca0cd464081e701122ca41b88a9d066e2eac0338fa7153a053c19a8c81066e2eac0e3831b18ca079c0448b2906e20e5442087d71156322c197957f01f2028c37c80e681f304dc19b804f11ba380c2d783cb22a5028e0a78c65066a32040f3808916520dc409a9041025e057c07c87a50f5e1eb437e8c9d0ace028c24540f982be325c0d780891652053c63280f9153a0cd464081c706360dc41ca883b119620f44128339065e31bc0fb852d0e4e59fc64e8c9511ee077ca7d41e7953a053c19a8c81038e31941978c6f063631dc8c282ab072a20f441294fb192a60349999178829f3cbc64081e7193a1e7454e81c7029e2eac03383770bea0e04149883d1082319440287d7046208bc45581f5191653c420f850b144a4c6c16192028a1715cc37181ba883f1bd44ec85d10df61acc6da81f68703053c64089fd17550dde0a781e718ca32045d5832306ee1f6c64d85fd232d0dde384906b287e4e0c3bc86e90dc6436c33a8f8b306a463a0f3c14f17561e940f3980f27061ba432441e783ce1e9454e8c81038e053c5d58021292e2ca4632832306e20e5442087d71156322c1bb870712b2096c393851686ef1e943c086e50dc61bd44bb41e7829e32045d58c09004e31bc19090ad03ce31920a7c14f282a0e0464d814f0f4a1904604850b18de008464c8f2f19020ddc20f86010c0a14444978c9518ca27bc348831d071e1b344ef448980763f2220fca9d2f9622a4421894f2c7227ca1c0c14f0c8230242858c6f0c0e5154640941519320dde54e84911d0a32542888c65063a59b20a7c641193a053c64c978306ee127464d4377a80e14e4bc184810f5e302454e86312aae2ca4221809307024d341bb88c70bea4a321bbc70b087611046c898352029053e64e864118122a741bb8c9b28262ca40448c77029e3cbc640414f953a072464e836b0922504c5948631029e325c20f8021091251b4394897927050dde54e84910c823024303945519020ddcb9485110fb61b9c64a464180421d0c64d86070c821f6a3a1c7431932263c0ea97831e5e32044c492991939262654e83792f3e125c64547439e5e2a74640850b18de26243a1831d18c9262654e84930d0232040108511192a0bc4c0686e718ca0c744c488e9079a16a450c8b2928ae14fc64e8c970f4a196cc07899512b21a6250cc11f039a0b0457a93548a17360464c8f2f1902142c64d93c70dd22a7450c8b2901124614c1e81770a22325250cca9d18ca0dc4a2b979f28a2327464585390a7e1e9464b8707283e4be24fec32318c9192686d80e68c7b192431e876693e72ca40448c769383020c0c949b383564e4a4d7d5a52e3d263eaab8b288913327464583770c6212224c6c4330a5d253657f8bef17ae07fc5f9490f8b8e509487045f3a95e17cc487428f929a0a3c7df90549313320464d8c8b076e2a724b0c24703860704545494d851e491482a84cf2105250e5f88a8317ad24ce6638cd1195a5e5466549019266240249dd08d1e5638b249bc937043608a48ad49339266086c1148ff6926f444411190a292673fbc1118fe680330064751430f80320c3a48fc0191611243e00c8f9491bb006474a44c58032) (ReplayFast.packedGroup 6 0x1d1446f88c31c7e142c32085bf0d0d066e1a48dd307c600cc706850b1c3d02560b585a3088210a41a48dd3012a0f8c270816b0b4611042148e45086a374a0b5c3e30772066c2b885a3093215ac2818b6d02d60d2468386748337140c1f183b9005a07f413385c9283e106422b801d0baa1e1c1b484210a5e06bcb0686b512a611fc306819b09fe1e343d88b5708bd066e133876f033615bc2b58d2310e62ba46bf82a729da327a306c5d50ea2190c2f485b68b9307f42818dd30ae215ac5b6809315b107f628185a3093e10640fe824702d6117a0fec5a3093e0f8c1dc841908ae196c01681fd30521acc297445f86920f8c1dc8dd31daa4104683845f1dc105ae1a48dd302ca05ac70c45038a060d242d185bd88820632281c5030b4612640b183e30ada15ac2de84290ab615946c18d851ade0ef62e484e11ba60f8c0198f69077a3cca2e4c3491ba60f8c0198e0d1c3e0ef631883bc8b7b168c281801d09320d241f183b9005a1dcc2b68195033e1dac2b5926d08ae119c23184190b92106c6c18aeb29662fec28490130ba2053c95d45038a0615b42b585711ab60d242d184292d19140e2b6856b0ae2356c0aa83e3077200b4a18855b0c3214c21b6c4e11e650d2630683e3077200b41a486b5273603941b68503003a16f44ec810f0b8700f4bdf45bd81ca05541b5450386da00b41a485c30a060f8c1dc85710ad6358c2de8619b052115a2dec56b0b8615c46a7860d0ede066c0ca876b0ab62db48a48cd88b7315ac2b88d4f005a1ad4362876f033606543b581552cd22db42de8d1886db00b41a486b52736183428183e307721c944008559035a115c2ea87510c86007480985b710ea5fe21b5c6cb021a26da1a4c5030c1a0f8c1dc802d069237fc29784570d6607f21a4c60d0a06514c2e185a31ba60f8c01981910ee61dbc2b8856b0a7215642ad834916ee2db45c48b5309322e1c1b683bd06d616e21b6c3e30a063cb42638f32869318342ac85390b8603cc2d18dd3005a1b143b7819b032a1dac2b5836d02e21f843f3882d11c21d14692834915e20914049983318b50db6306855b0ab2170c2b5906f1982170c306855b0ad61564837836d19e918362e1856d0ad615bc6bd802d2b0e60322e6d2f101b9170e01685710ada15bc2e685c32b0e60346aa45c3805a170c35a83812735170e28185cd01e6154ca2995571bfe14bc2e1878126fd173624b85a287031b9c1c045c3805a1b143b78571033606543b5856f1a962da46ac85bd1a2d140e28185c3280d14aeaab932a8a07168c281849f0b9a15b42b585711ab6353c2e4802d0ede066c0ca876b19b218346b1906b22923874b678b6d0a561b2a306d58b0f4e1c942f4872b2d9e2e84995812502aa08522e6c2f10b91140e01685030832561a281c5a308c6140c2e4c56d0ade15ac60084191af5170e21485a28b7b0db447145afac020224b1645578df6276494982bd130902567068e1f012a37ca2a7ce4908be38fa21acf33012a3da21f1ce8307c6109c2d143e39d06374c74785a3005a10ecad1843d1d5a02546f98e4908be137472240958ae20ad442888b310ca1ffc3e88773032a067c3b585c704f236ac04a94b3263d07462ab815503a2061a1ded819260656fa0f7d5a30059037635780dd114d076630c825a805b10d401681d903de0ef46f785a31d6210ec2138de907c6377a21ac02d03b20ef42d18eb1087637a426d8de4877b00b421f85a2805b3ac421a802d077a170c77f44e5b0363bc21dec02d086a1834758402d886a1734272802d0b7a168c0f7842d077a3dbc2858f36877b3ac42e483bd109622540f7856d0ad616bc2a7873d1dc9173621a85a303b207bc7588ddb1e061ca477f44e5886a168c0ec81ef1d6213946ed8f031dfe1734394c3e3085a3bc22e6c4e5086a3bfc75885c389b63bea272c4351d62183427284350b4607bc2e68f6f1c9200e428585c28b9b13940f78eb10b9a00dc2d78dc500763da41ed8f212f1e393410c89248b9b13942e68e4503de3ac401c85af1ed117360f78eb10b9a387c6e28e4d07e63dcc7eb81351cb63b34324c21b1d7d173675885a31b1a16bc1f9889100722144c0d83db1c96365c71f8dc31c751396758843503b237a427285bd007237222e1c42d1e6d16be2e485ae8b7b3ac42e481d903de37bc6f485af9092363203bc07f00fa01da285d5f9303510d62d181d90886374a0ecc5a30a1616bc75884350b8619040ec85bd0852383479980330b860ef442787ff0c820fd41ed8db11e1600f4bc78e3f043209e427b45bd8066170c1de884b112a363442787ff1c921f1c77041d99d6210d428585af0066170c1de884f0ffe076442588951b1a16f42148e488b7b170c3208e8e8b5f142c21a8eb10b5e1924213843b0b7a03cc2e645bd9d6210d428585af0c9210ec2138f371b1a225c4668895116e1ce4706881f1e7238fc13c88eb0b79173671f8f371c1a36342e681d88c9316bc778850b086a07bc75885710c923bfc39c8d8d112a22dc6d28e610e522c4c3d484191aa51ca6c1684190ceb15c42b58d4e8c931ca42d7c50b1d6210d4741843b0ae20ad443088952619142e21a8eb10ae2142c2d7860d1dfe109c72486491e6d16be21a8eb10b5e10ec33a872988523bc233ac5711c72192615a88650ffe170c13c981e8b5f1dcc2b88195033e)))) (q (q (ReplayFast.packedGroup 6 0xb6409a8c1318522e6447e8a430a310b66b04916e852f0204a4b81ab26d6555c14b94b105b207f43d2802713de4434a8387bb173e2e6c286918085b34daca4b919b010206ac0e6810b021a01648c9819d0a36004c0288a21141646544ae896b09b6308a14bd49703560a5c0a982d8852f4c6430e949703563f4416c4081852e4c64a4b81ab2aae49dc1a1830f010201e4327844506925834951900486930104a9194b101c60c14a944081803a09bc30e808120c65a0a1a1c17902a63bca187c2970356525c16cc2c700b10a5e14b82a78aca288214bc1ab026a4c6400e86550c861afc84e85e5103e2dc211bc91d0c6d07be58a8a448357525c9b581ab17a207bc0fecc11171e0c840138c0c83df06aca4b93190c564dacaab8bd118222a245c78c19267e20fc461864f1836125491941aba92e4c640e681ab214e09bc9ec861d11a6098a0d5d49726322f4400e95570aca193c2258e69088a36749078a7117763b24802419b8c9e49a20cad23d21ba0b649004191835e0a5c10b8ec1273241aa0bfc9c3033224a20b5c50507a103760968133185d025603b87ad0dae007458c407f8f5a1bdc2c086ff0baa007436a89350ecd01ee18786b90b6901de222844b024e1eb4353405b8ba213242db4005800a3a6a016cf551ef9001603f8ea7005a1bfc02d800501e604fa02dc07700b601fc234405b80ee0254002805b09c200dc216807b00ff0fcc02d407b9e72142c2228f7280ef01dc04a803b000a016c270978f043208dc7158a2b1ced01de0b58e8880b706547414005812a00140c88005012a01dc0bf805b00364abc04a405b812a05fc020802d02620754099801d00b6009407295a300fd016e01695a300b60174016859100fe049435a939b079a127a03bc00500b6025400e807700f605e40d5894480f7001400e8095008201dc495805b005a393c133807b03de164471c807f085a066c22286b52736561c07281fd1de2214478184c5004a22cc2e392f7079a16e203fc0950082164477b819b10c2214c06e962d1d7901ee04a84490886164203bc095005a01e403f807b1b420cec96195db054e112403b8ef70b9a3af2153c5710ada15bc2b585311aaa35ec24b858a80b705ac04a8eed087e0d0a002c095005a001435a8dfb2736016c0ea81fd023e13320fec09500820074072852b0049016e04a80e503fa016c0bf92ae83fb025400e80e5008205ac03c89b7004a19d402b84d90686110c78d405b812a016c0d68c2e80b700b435a833b27350016002805b03fa0fcc70d41fd82d60d04705405b800a0fd46c94005854e0fcc0b583f503fa00142348343068212ba002c349000a00e404a842d088a36c42858dc4802b016c00a804102f205fc3f24005803a0254020857902d602542b8856d0ade10b462f884710a221c4256800501aa104401280531e150d260b58f131b723d6c1a0d80d08e90a9e22a83f31c960a9c1fa8d96854f05ac71d8095008204d402996490af20074098846b01bd07f604a84c709b20e642218f5683b34dd429a416b83b205ac0fe83dd1ec907f61ed81d982d6065478083e71df505ae0ca809503b205ac77d819b10ba1ef42968e5707d23f5c6d3416b812a076421681fd02d6215442f83db1ed2606c799416b8bea0f7c29683db02d507660ca81d883fb065404a844503b316441ed834083a31d3412d419f92a217440ec85b683370254222842d09ca3c0a0cac02d0bb2105c04a41919c0e10fc2d8416b812a36f472c8fd71ec902560b585a3085205ac1a485a307c6025470b83f307b60fd470d8e0b1b86364a04ac0951eb206541a485a307c6374c0c887730ae2125c24e819b03a22d9c69381fd1aa1066e2d18095093a125c0cd8f5902d60f8c6e981910ee615c42b68b131a5235740cf81fd82ca059c8b283f31ec1067e0ca83e31ba64df442588950ada15ac2a891511cdd066e0b585a3033610ac1f18f6907e63dca0cdc16b0b460f8c2158f6907b61034790419587c606540cd84e71ec1066e0ca83491c2d06561a4819f07c505ae1a483e302d606540cd819f89c2136470c419b9ba605ac0cd981910a2211c1a483e318be153c6f9419b82d60d241f18dd30ada15ac79b8e0d0336059c2a888951096317c71f41959e6605ac6e9981910c222541a483e31ba63d8470b84e70df905ae04a855302d602542d185710ada125c6a6416b82d606520cdc34907c60db47064195812a168c2b8856d092e15845b5416b8b4602541a483e3005a05ac70b84c71c26125c35a84c307e60f6c00a8e1b2726382a0b5c3e31ba605942708edc812b0d242d183e31ba615c42b6856b0a0602545c0816b07762bac0498195033611042b38735033e05947068dc71c3d067e2b88ee51b8e3b520cdc1950ad615b404a85031702374c1f1816b15d6024c62983b908ae196c46c8ea0832b02542b6856b07c605ac2818b810b46374c214819502ce13847b04195812a15b42b583e30b4610a41a485030ae2356c20d846315d606540cf87730ed612646c194b317f6293c0168e0b1c320f7412f886b1c3505ae2b6856b1ade02560b585590b461104214850307c615c42b5809516da2ddc5c48499077a2e1a04ac02d02d615642d18441085214e42818dd307c600cc36281910ee61dbc0ca819f0ed615ac04a86751aee12645718a391aea52cc445819b02ca) (ReplayFast.packedGroup 6 0x84c013852922d62b541a290ff171d069624c80170c0e1a5c05385ff085a0694ae5839d2685069630180770f5a1c1c044959b0c51029e00e86ff00b200ec1ce8a37141e030c08d95cb185a1f0200bc0770b56069434b80170f1e01dc1414017834a1a5c30380a1014e02a424e842d0932110c21f80150f5a08947eb839d146e4c6c0618f2f05e253c41d98707002e23721d9c0770f5a007430185ab1ca2099c371897d0df218a4531825504fa42ac87642258c0e01dc11283b30dd21be4208d2e702490ece3d6801d03ee37d4a498282844b01dc00e82252d260a0c00e80770b56180c3d681f712ea3944128873312ae1af4477825f068a338c66f851123cd0896301801d12fa094431441a5834a0cdc03b83d6834b007403b85ab0f5a1a8433684432f0a3ee4a8883b30142029c054849d087e00540d290df01ce2c0cb498beb16dd069600e80770b561eb4350866d08865e147dc80a1014e02a424e8015125a0cbc489845d1606425a02ac055213104ee3d6801d0ce64f6c1518df5137d03761be904309ba46d203cc07901b9005621681a509325ff42088095083604ec00e80150886126424e842108365ff420880950276089411e8b0323cd106e24c97fd024a592420d413b80a6380a00ac1cd1cd2027c09d906b002a2512210c4992ffa10b421f81a50822106c19b80f12e69106e3ed98350249104637f96490249069624c97fd0f5a007481c85ff0c061a5cb24815d034a387409287f7056e1cb4be0440da03e098a1ccc67b24bd06e6026847e834b06b40d281b5073206e21f1cd0f15190f7e43b8634820f00d408343d18aea1634576853f15e1041e71287fd25a21fd443882ef106212c42a28106877b476485a827723410eee0ea8da087331264c10438b84ce2fd44ef831f80fa546a18cc6d70daa24fc7a042ed86e22bea15ec953018507ae94e8c328363106c93941ab865a08e20cbc5d1057a18220c5d2df2f95055e00e893480430a34010893e810339a409e4071a92e01c404081572962009cad64157831601f403886b7292e1e9436b802701122c6c32640818316525c00e9523032e02047a385a50b3a188414d4081aa46062c0ab807f0102525c038936b022245ac0fe8c0f035649aa0cbc07f032d06ae37b86ff012a02e20c5d32102af1594a4b810d039a01fc038936b2aae058c0f585af2a460bb47c992bd031605540a8958702ae54ec33b85a5063d055e46b87350356055c61591ab215e3ff40d8915e85db01fca5741eba92e0204096807f295e07aa096c12d071507ae0bc810d0216073403f8081292e01c400e936b099a30bc4a282bb060a1ae4044959b075e0c640d982010dfe039a03fd49700e201fc0e680710eae07ac9d5813c83d707ac0e68081292e05e408582ed071704ac02c42ed803a133415d8fc883d7073403887570102525c9b59557031a062c9c6815502a20d0cb00960d03fa01fc9359195231630ac607407f8dee1bfc03f80b883bb40948298277208106ae85d91df23e2459c8d381dd230502060f5808100e206ac2ea874d0ea21d5ca4b801d0daa01dc0138337071e0db42f7810b021a0bb21b6d3ad27560da62d9814e810301c40d585d50ea21d5ca4b801d2a5257c430e95230d6e3a7444d8207010208ea002c005270d0d2600287ea861f00143f642a7800a1fba0d0c00503410a5e002877484af095c7fa90b084af00e401a90428357525c2b281eb039a00747c994af04ae05e419b81ab1262368416382a3111906ae0bc810d0216073403c8305128a0aec0d542578aca16cc9d5814f066e4eb20f5c56503d60cdc0c341eb866e07aa102c1cd11a64ca20f5c10d0aca073400e8969002601ac4aa4111a35e471490f9024810308f409781350b66053c11e4071af1a159412b864f00e20a5c1028e2f04ae07aca3c80810432555c0b182a70862112c951843d02210a9e038820509d60a5c717825703d651e40409557254608640b18187088a0a9a12bc01d01020a5c18741eba96254a40c6407180e21d820d5c209111901c6510820503d651e403882970102007412b836903560da4817834886d311f423b843925790d2600e823b04865724a70805d03264c2212bca21040a07aca3c8071052e020400e8445257a40bc215847f0356042c0869155047507ae10294b12a5218740e6910880e3081412b829701020864aab8163069252c4a94952724ee01c424f9269216a53040f5900086930814a3c936b04ae0a5c04082192aae058c1a4862b24ee2eec15391db23aa401426d8c1b180a30646f88c108693095c4b342a79d8e10c4225811084af02043d386071e7a5462102d49704ae159414b8081003a08141874257839a159400e81532962095c1a4818925662512102c369054e08120c3c1cd030e49b40d7814f275d08160e685650102007477c82a3040a06bc0da896303110da60e685650c3a57c4a9d43498e4e1d72187c7a50eb10b661c5849109263162160d0492362249485a42af821a0b0214bc3370101044608891db216a40048e585cb161906ae32185e5115902060d59319010204d414b844b0c9e111441141fd83fa009c8868b95063a2e42040c081052f3aec14b4081852e02b40409319292e4dacaab808d0c9e49dc6088a89183207f460d87a3092a0aba14bc1ab052e020498c949726d6073409681811396)) (q (ReplayFast.packedGroup 6 0x5624186876106722f4418bc48b19cd0c3621d844917a24ad435188d70516306a185c33726350b06ac48e5483e3563cac489f88373014c0dc41ab813e25120d2c00b0911041624f841d08fd022e08f813b0a1100e609f801d122a00ec3e0402b8056475c8e9808b0072476cac78036805700ac01b9589035604fa01bd0b50072476c7c785d1226e00ac82491b1006e355c8e981f12322390c0d29305020a58a406c91d122fe063c1ec86f308ea140418b82a7846a117a0f8cf8f035700e437f91da834b1fec2ef821908be41f201cc039226e00e47c781a5043200e48d890b5005641241ec85e501e259745188e46834b00e4015904923a6138c160414d84ce009a01cd1d300720534ac481a5134e23e20d2c02b209242d417785cb23a6138c10c832d1c4a1fec3ef88bd23a25634b40414d80721b1406ad5890e1100e6015813f23a600ac82490b51f5a0ffc8eb85d30b960bbc2718039269e0fa47129373237e1f7c06a80d90bca47448bf818f26665a8c186870103561aa490b4039a3a600ac82490b50b960bbc01a84e301b64744626917f01b238f4ac6402b805600e438491d323ae04d4045c3ff1f5900e6ad18f8f0057474c01c91d10056131c20a402b8072474485a8523232214ac01591db0d56172c04586cf1f5a233c01e95890ffe46c42ef83d904325e3a015d0b5007247448e9802b22fe05348d883c9237e0fd41a08fac829b1744ac8402ba16a00ac8ea8523232214ac0d280e32c1605348d8402b83e21bfc0159137232207c40158039216a0a9c165917f25864c2483242a7805646c401c91d1216a602c1de812703e2174401591b1216a142c1d241f1a16a00ac8d8803923a2476c35581f123220b9451741f1826a44dc015c03923a242d48e9802b024e568c8ed95890d563eb404591911f3e0fa48df408b8b960b94aca81f0805700acad191da805700e48e890b523b21ce436295891f5a29348c8802b054e1a043038e41077a13ec045934f13da0c2c07190710ff10a9e01c91d1216a56247d68a4d2322474c1f491bf066e4a2201cd0b523a60a9c8ea834923b2148c8c8852b09b2476c26d87390b2a233442684150072231226cc2a723aa474c2e8854509b214b22a2c5d1216a148c8c8852b06924684a618db30a5b56448d8452b85ba46821a4d1d30b9e0d2409a95912e9d0d2640f91b10b9e00741a4852a8a170864523907c8693474c15391d509b2464485a86b5033e46842f382dd20fa0e92153c2a70692173c223850b0a57007489b83d900a659248a285a913824bd2285c4470a150d261a48523903e142e09a913686930d2420ac81f23610d2615391db216a464417280e523a6137c0a6c3a51b66086496b907d04ce391c0a6803d0bce24e449842a781ca1ad4ac386ff0a4617448c891cb1cc60a9c8ec90b5089206942a990011c8e45fc1658414854f44dc1ec803d2c92007493a424b816a220c1a441d1854e205c12541838daa1954321801d12a616dc0c181d10d1914161c2847c8a070474b2144e787da495a272c4e7024e139227fcd9f2341139e7ff84e68457039c11590f089cf5e6c26e84e5826a133226ec3372e8d1336b04974289931954321801d0eaa1d5c15844b1a0561b7c5b044afa32648ac84883f924610ece18d83b30fc512b636e97ca857b007449f82bc88bf014422f8a4688d35e0c934445f837650d2094c12929c1115631c849e84a3179c0f087be840f007422a8cf70f4a081c67582f10dce27bc38585e5221e1b344c24207983611a410384f11836007422f93f304a2115467b87a5130a402ca7090110c0a195c3b18429161d117e22f8c1a88d353f422fccdb156e007419b809708aa32d467b87a5282a33cc38f8ceb05e227bc742910f04a221aa22ad4a719a22adc3ce845519e6555ca0397831682120424b8cdb016a3fc44e1939d1835115622a845f1681115624194a719a20224661836108aa503a22fd4a709060d4466844558a8e339221cd26d273d05a61458168886b1ffcb2f416b88d605aa210cd8923dd106e01a827705d257121d9c2e514090bae5118a27188d0b563b0858e854b538411c42a19b6a11da0ddc103024e5f7c00a85ff0c0e19cc00e81bb0df20adc6fa82a505421894145840c854b0cbc0ddc1030c06049c3d68673003a0a9437481ef148a06ec35986d8854b040c30185ff0c0e19cc00e82a10f1e129479d825105d6247451b86ef0549040e3d6867327b618fc00e82d502061eb432586951ee10e760e489ac86a30de44cb4345ad463f72175c7ad0c0617fc26582a106a2189420642d58c7a2602112c2eb05a9084e37a861f00b508467cd93828197068c06541a5808a1adcb168565241904ee00e811f26aa4dfc09e8053141e064a053c77f23c9029647a8c38802f3164b948c3a802b005c052843f002a4aea00bc0a5002e127424c801500ee1eb49ed86a12d5a029c7de82f1004e45ac0738e22814f01dc3d6978527b60cdc01385ee814b005c3d6801d0c0e1a5c05280a7266e4bec0d781a7116a049426586f90e6226fa053c0770bfe181c7de84cb0f0204ec0138f44814b01dc3d68443003a180c2ff8499002e181c34b80a71ca2127421f80150902069415b86f90e6225d410980a5013e5a4c10888ef16e20c6c98d8135066a13e44888a008427007415b8975122e394404d95cb073a) (q (ReplayFast.packedGroup 6 0x5ff44db82ae829f0074942405f80be0074085810d136e555c3039269029e00aa02fc14f00be181c085810d042a0734358833b0f26555caa58184850f00740a8c9b70309053e02f81cd003a042c08695570c0e127c4db81bd06d6046c16393dd2151017e03881af035a053c0a9815102f204349ee8607039a007402f89550662454c1ae405f82aa054c0bc817b2aae469c02f82e705d5017eaab81af035a053c0bc8155021a4f740bd91a70dd63b640a981510216017c22b828708ca0eb476f897e80bf181c0d781ad029e0434085815100be073426e8140899f00741c28ec286cb0dc41b78246844b089495b434186ca0d02083c4cf020d057e0af82208273046c09c44fb8dca247a0f9c01b03e513ae14089f684e709cc51a44bb8392267a188c11d06210b9e1338ef2859f195c3224229859e0b9c8134223a07e12ec1148223204512ee81a821b20750b3682a9189059a0b6a1e8c3d109261cfa006cce9274257ac25d85270efe00341e28da289c748b484a44db93e2521c0cc89e5113d130e249883f118620e49af88410fae1e8433388d52ae2536c2c2449b817e039a233c3fb1f69117e3119192884b0b8c16e9040813f02a404f87c1039a05e47d086b085f30be48ef91e7098e46da20fc9dd202d0ece2488d44874f070c0e38a66830b127c934802a801f003c022804103090d2e7aa8f8085134a8c015400f80820a2c0078045007a0a2409382bb9ace2dc2007c10d001e0a242e7803d0472179c7f8865b0432099c022937505760d2c220842b22de37f41bbc25f247d0d2e01e8045226d0aee144803d0b9e003c11c85e70c8e259402087bf1c0234546c38280851301142e1422f8c42189415b4213803a4c6c507834a83bf056c01541bf809a5e0a053d40f259633d459f89af19d90136026877b0e0200dc3d7849f05120aec06587a50eee077c053942904bd029e02687af006e562437d828903be13ac3d2877b0e02127c15d87b10b421e5c24080610bea084c0fa85e7123a5d1ca68802708ae06fc1338463045e029c1788beb2a72144484783138646338a0efc04d0ef61c0401b87af093e0a2415d83ed0df656242408539088210a423f84750bca4ab438086fb07da1ec43d287af0ef6077c109891d286e510c013422f929a08bc4048807114a20fc20983951a69084ea78821283bf168401b857326360b14c1e87bb1c5e077a15dc0cb07da0b84365842908ea11fa144c037009a1ebc24f87010df61ec43d287790ae6283c98d9589003a00f4098812b0576136c03789b7011610ac21480512656298ca78815306ee1eec1838c4103bf077c7fe40a7a1124a9c883965d24f9013601b8573242e4c6cac4801d009a501c2ab80a7063604d4197833505120b0c24b95890bea592424b8de12991029e00e80370ae6485c02694070aae0754507931b094a3ebc38389ef148a1b6cc1a80a7035e065615d83ec814f4c6c01b85730586075400e9217280e155cac484810bea146c05384970abe154c6f08cd519ca32c467088e719cd013601b849f0ae6485c507931b2b12007402685d1032e107c2ab96bb0e9a1c9c038869908ae058423382c702d1013601b8573263656242408313009a065418d832f066a0b0c1d9891123da0e9c29c82f11ace115a1d9c31b093e120423182f112220e9e6718cdf1992144414e4195809a0c4c01b849f242e4c6c240801d07da0ac42528faf0e0e166c2e78a45133260d423f840b085210641708fb904be06545578ce319ca338459c8ce703821e7cbbe404d862600dc24f85732b12120409a84db094a3ebc383842b08320e9c5228f2f188233c40264313806e15cc98d9589051204d426d89ef0852298a144d21d23ca13ac17889ef098604dc36042139c5e01363dd91ec806f181c01b8335065e049c0268a0f2636562400e81bb042619c433686970186109446e42138dfe1be430185ff0f5a0adc3be8f871332524c687828506ba26e45fb4037824e0a2c01b8607009a032c1f68a0f2636009c48e87ad037619dcb66825d13160b0a01bc6071e5e013450780390196049c98d95890c0617fc3d680611a1e0a241238027123a4cdc5bf821325fe592454682f1006e1a5c7458529022207f4608831308bd084e013891d266e181c79786030bfe1eb403097830936120434b8e8b0a5204440fe8a8918220c4c1d941dfa45243548fd8bf522310136303803d00de04c40278127141e56242ff87ad003a01340ef86f50426187c33886970849077e3038f2f026a00f4037804d00a253c409386030f5a007425282b11f5e1d6c3138d0f05120d4c0fe81de809b181c01e806f009a049cac484570262146a26dc135007a01bc26d92d90371136e01e806f009a04d424f845103b64caa23cc01d08f113663d289ff03ed122625280312705021e4db8025010e4bd20cec2c7033a0384087446f8b36169c37292ec806318043df402f806240940178fe8806b42040f84031806a00c47f1445f88be0ecc6638ccb199e1c7c656445f956a486c2888ab08767071c1ca88410fae4d242c28c62832b0ecc0ca441d838e0f22043c0870379105633986712cf50f263ce846f12910ef64cd80bf01ce46f21a4c71705560d9c1a343418292542219cc57d235109e693290e704f24032196c43f087605a218bc43d00550c363b0831683e307c401f96072b1e) (ReplayFast.packedGroup 6 0x1bec30086f50b02007402d865f12f21ad435986ff0ba21e34a538e0104f209fc140828706aa02649ba42878bea09f48d291a3233e145c27983e119d62cec8b28cca850301540e693b7007109fe23a82a484f300744bc86b5301909b6303865b003a0e3a125c05514a50816219843f08ed074e23e842d08fd05d6102864c827705d4601813b160a02245e9955717fe2fc40ad8513227e2efa0bac24b02772efc5f8813b17f205d45ff850d0a923cbc13c41759e5e2f7c0ba94150c662f2a0bad4070a723cbc5ef81d517e22efc0ba9299180505d61b880fd0f3a5984364883d108220ec49088210fce232c17a817514061c4c6d6413b827607547978bdf03a6300cc0686e70942022c18d886f07022ff20e9d41502772ffc1368bbf0dce09fc0e9813a84ff2fc42a4827997be0dc49d9426d97fe144c5f8426580aa0b82127c54b09b5092e0388b0483f3070c29f81f8845f127401542298dc61b0a105c0090026082c4ae42158cca1e7c4424205857e105443f41d7905600aa0d5c5ad057209920bec01d024e05f4a4f81ab0f4e4bfc546802b0d2e1df20d5d49f0356049c0be81d7040a00ac4178a8d0ce20ada102c1270932081482d881f06590816ac4964925dd075e0eb8f2f0b81075e09381d70d2e007437c8df483af00740158e41151a19c46fa40198032546a0d9ca8d005506ae00e81ab1cd21d020d5c6070302562401b803b2f1e00541ec418180aa0efa0bed16b11ae099c0be81bb2c4105f6117916a82f72474457416f862255fa0a8c01d21d5053e5718a6f0a7e2b82096c0e300aa043a00bc017090204b4bc18c58825b005c2bd82d8802f04b4123814f025a091caab8c5902a2313c624850d1e5e30ecb228016825b05bc62e941518923cbc0a88c4f18b214340b1812d002d05be0b78c59290e22a4421948d1e5e30ea0b7c16f18920544627850f152607046248151189e501cbc180270aa6125c6128c5518860e1c011814b049505be0a88c4f022e009c61241519892054462c811f02de1edc7ac81d7301a0bc43e28179860214920b7d5571876501c0138c251836091c18e826d2d5505466248179048e15247978c3b02de05420bcc07118ba05e42a38c4882f3312462e8179048e2a4c2bd84f105b2144c60d879b0392161c44f88cb26b2228443e837f140603f43648fc3028e1f743c287110e2621ec25985c507bd04ee1788335027505e60bc831b02a20cd461d4179839a0154655416f804e309418e8c1a82a3306c2bd82d9281a0d941b9814f80e23172096cc3b06ca306a089c2db059a0b94114410d80aa26f2076d37504420eea04ec09d14f102de0fe8718813b2e7c29c8f2f172a158c5ca824706e22e3a040c055013901ee02a81cd003a020203bc0ed011a555c56780771a8a124c05b8bdd00ce17f406687d7118e02a46a28c39251a01ea05bc0ed00aa073419b836d02fa035caab8acf00ee3514249802a80ef03b400a8077016d042e250980c81db555c66780712aae34d402a89f502aa073407693d921ca41049bd81f120ea599c1d789a31bcd01ee0388d4680f35bfc173405f80ee0054351405d901a039a02ac05500ba194c0a7405d82160434aab8287029e0434b03807b00ba0154054805f0216555c0e68079025a044c127829902aa133a03cc0550152017c0e680790501053e447805480f701ec096c8db00a901ee02f805502160434aab81cd00f6044c127817902aa0a2c2f194fd2c0e41ea041d3dd0e1101ee02a80a9039a015402f828b00f309fc30e910880bf022402a805f021604340e6817b00f2111c1e2807b0c3a044c107811b023e42a203dc055021605ba03cc0550216568414540558112017c09681cd0216043403d81bd060a14cc038807900aa559c1ae918b22d607f203dc0792ace05540bd807100f2017caab835d00f607f4175922680f705540bc817b00e201e402a805f025a042c08695571a1e08142d6943f12be33c413c4079826a015402f812d021604340e6807100f205ec0c083051e5e0224013853306ba541c3688519036501e619a807900be0074085810d025a0734aab814f02a206f203cc10b021a017c09681cd2aae053c0de830500e2015403c906b287e022401386ff081a21a41d7829280f3042c086805f025a0734aab814f037a0c1402a808300f245ac044853280f3042c086805f025a0734aab814f037a04d402a801d136e0c1403882d5257a122c03c807b0866316c62584c52eaa1434628414f8686053a041c1352f7e0074085810d00be04b40e681bd136e04d44d98b7080ab015402f812d0216043430e820480ab3cbc041813500aa042c0869557003a01c40a78215136e06ac2238185042f049cbdf41ab89ca111495e414f80e205ec0a9815506ba0bac8d34083839a0e7c02a805f03fa01c48c5808906b90156086805f025a042caab81cd003a020c0a7826f068630bc1e289b700aa04940c2414f821a017c096810b039a0c141a181bc810701c4137844509c9017e19b805f01065f3c121812b029d020e044805f039a3de423792872c024f1c10b836b048248d4aab801d00d604acac781ab128a0abc0418d8b08a50dae0e6805f08de02247bc9601278e085c038943f02160434aab801d048239fc035812b050e0aba173ccd106c2330a10bc401266a085a02ed4e1023e042c086801d00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x60fc6b740f583124f1c08e832f05520b34aae80610332124c06840c9818a338c15d8d1d1e5e2b8c69a808d0192340c05480268193015447d8839105a21043eb81c7069255dc0cc8d690192018421140c5857634747978d3503122ddca358839105a338c06282e11aed03160c48f2f1a6a0aec68e8b77225251ac41c882d19c6031451c8c4701ea340c5098b7715c6062479782bb1a3a44a40628a39188e196c3d2801d1a6a51ac4208839105a20fc4618ce301ea340c047886d029228ec51f834726761c3c3b6871b0e3a35bc522899512b20c644fd8d4f2e1e510415c85bb0bb503d60a483492a1635dc6b7865b0ab20b92062cce31a6a51ac41c882d10821f9c0a48ae3038e05cc29c82e11aee0314681831d0556542c1728d6f017e1f248bb40c5a8d620e44168ce310821f9c0a481c702da03d43eb8a3b147e009c9e382670552124c1a392790e3a0312172c7a506821c3c3af42e18292557c1a4824985520b82062c7a12aea4b4c06680af0162092406287c285c34f1c68142bb83123cbc69a8ae305760b840518ce301120cdc5bb83710986506a170c2bb03122b8c2498f2f1a6a1e840e382db188e338c1b7941910821f9c0448b77147250cc4e18061033205b407989d085b7537c0c242bb83123cbc69a87a115c6071c5f782ad0bfa2f9403380a31a9e53f40fa8313176d07e67d78707094a13649dc41899e5e339415d813b15ca06245bc81c11a6e0dc4191839510821f5c4558d5103f235e49b082da83f32b9469b82bb027606245bc81c119ca0dc4191839510821f5c4558d5105c207e46b8872505ca35d417384911ad616143d286e7014619f40fb42e58aaa501a0fccae503122de40e08d37057633941b8813b06460e5442088a503f250546ba41f9892207e216dcae503122de40e08d37057633941b8813b06460e5442088a505b50b8657282bb00ce04ea15dc2e103122de457282bb002e024c0e08ce506f6501cbc1853909024d3442082f51a6e0b941ca42f5a8960b8615d80171aea3cbc69b87a303122de41ba8ae52f42210445282e11af200740d282eb1ad50b9615d831d004e3412170cd7503122de457282bb002e0b8412742bb8576529c69b42bb83122de4572801d057635ac0d28d7906f21e7417288412f410b9600e81a51af26034250818916f2229441b971f1ae20e0416dc18916f235d4172948685772b9415d8d750f460b6c42088a505d71444aa942db83122de457282db2f410aee15d8d811a0a0c7467242e78a2236a215dc18916f233941b882e71ad62b9415d8d750922144419542bba82a339419b82e71ad606245bc801d1af20aecb308d75107a0754a0397831b021ebc4128d05061253ecb6581f50552347c10884fb1da609b4175860508765ce4035806d101e037c0db93612cf50bae21d918e85cf06245bc801d301a12840d28d79057621bc6ba83811ae10aee6bc818916f20b840ff428591a60a120c4d5571aea2b948ba8d37038e01c46bc879d05ce062429c84131152210c25b8c49057623fa0c4c18922ea34da0c4d5571aea01540e680710312555c172418985d635c40aa818885d735e41c98ae50392556429e889d113e22a441688cb10860e6c624950d19ca0c1c68f957b29f22522173d81705cb35d4170c49115c90b6e1b88ce4859b01549cf42bb86360a0215cc7650eda1a3a135c7b3088e16220f0cb3f167214ec59e41b980aa3c7a0d4c5d5078102fe19b8ff103523cbc329826b017e06e409a802b0c9e10f40f090810c2d09be02983d484d702fc0d4869b005506a605f8317032a00aa05fc2b909020aec166864b0c7e0ae424089051e760b3405f81a91c6a06e20d4c2db017e2a340d4844d04dd06a615c82db1502039c05f8a8d059a06a47de81b883531204073845122d24a040d4826a85b7120415c87b5059b0ae4240926902b6126c24082b9057710c47c742b98902173c0939269050e10c415c40bf874612048ae8653086249a40ad80bf050e039a15cc4811f1e049c6b3819507b10abe391872112f23ae2152c055039a04e44dd806d12d90a663d28923078d06963d2833705e2603403889ef1d0a1ad436b803112a65dbc83f932b027d011e18a8227101e003c0d28046852712349a442178d061cdc14b420d83aa55a20dcc17d037210f4bdf41b9837205f419b97430862039c4d5861083730cdc0be81b928725efc21e8431005644d4c108a8083c311142de41b9837210f410b41b9824e13320d3d16907e641da0cac1b9032a457447881a71ace039c2f8963f1da2497a0d3c195037210ac2228b71009a0cbc7f880e71faa127a0cac1b9088a0a643238659041a0654073804d0bc23fc4152419583720a643238659041a07845238965250e1c2c3d7849f070a06bc0d380bb04424c6c0ca420d9ace083407341b9888206e4a03818483730a4c24b81b92f7e359c2f082a584420e120dcc01d092e0a4c14c865b04ce10ac2228441009a4c6c5079383250e06e4012803d01960264170853506ed0a662158445088223c402c804d1fe24e0c943801d2636283c0c284d90372580c012803d13ed0a4e2158445088245741498135065e3fc40c28fd529fa38d4275429385765efa143cd67054109e65dd802a84db57049ba873a841b58fc40694e1041a4c2206ec953070a458204cc37d01ba46da02dc60704da) (ReplayFast.packedGroup 6 0x12fc3d6829b0112015405583af278e078c79787ba81574c6c089804f932213e201fca0f00aa073400e80cb07da04f43e0804f143239a4936803f0aca156c3d6803701121f3c8c7409f813e0aa405582d2813f027c0558297824e264a04fd58f05aa0af498d82df2dd602ac3d6908b05760bc414b809f293e0b848228bb085c324ec1ee8faa85bf043c16ac297015608ea169c12728910af614b80ab024e3e8a154c0ab00bd0a5e055805f024e343c13380270f5a02ac0939785052e3f32055c0370c0e283c133803b050e00e4055409f84ce0aa401d801d013e0c7c09389de857760d43ed42a9824e2fd201ac76100690a5e0938d990c0e5e142f7428f80da075403580de811704c4045428780aa15e4a8d42718f5a1162135c6ff027d08fe2ad813283a30e240e84217a9fa06120ebc1270d45066e0938eca800b02cc14b800510360bec46a4127817e049c369415180aa10e2099c0552d1904a6171816709d2378c7124119a9c217c40948f7d068a141a064c15f1431031e24080c7282a066c22384310192175c143860100b61e940a840c9818e505421885d7017e0f0424082430456056a063c4310902175c05f960925ca0f040638009302e49a40648647023219e4b51980d1b4639e208cc0bf090249a46d192f48193605c16c84310bae099c22380c908965ac4240926925ea58243c840c984ce007424080c9023249a422391210bae5e24b58843124e64bd4a798271036a5bdcb3f411984ce111c2eb97892d6210c4240811904be53cc4794119ac0e111c05f803f047e090c0ad40c9ac1202fc09980c7282a193c21e8172818f10f4063826b018e04640eb84310bae60841e080bf1b45031e223843d0266031c05f8172818f45ec08c802b29ee112c0c684310c564a3c23d80c7156e2aac5338b8d152a0e9c7bb86670a29031e0c6862b092633dc6688b4101923dd43ce83791eee33bc0639312826704ccac78127017e194c4724133887a00ac2418119817e375cad180bf21a5035616f903f05d20b4c8614045810604cc02240838106207c14d80bf0366020cad18761037204d402a8337066a501c8ff8119087e263406a802a823302fc3b0828b1e4a235c81482d481ab056c1e88b8a81070a6c05f80d50366501c0b4843f02220a22022d5a3008a020a06ac2c529a203542ec86b7042e02fc19a96eb24ae56b408c801b01120af43828727069a0a0c01a421781aa1adc281813c81ab0354a6882a9036602fc19b8335031e0a3c15d81b3280e03140c4879f031e60343e4801d1f9621fc2d3859f011239ac815825f0b4200ac926849515c22b9c5648abd15be39b41e4948d07061b84421821685530aa40d99407003a120417094d105ca035418d80bf066a3f2c43f87c9031e169c2cf8089301a0a3c7358189018a168412f940f20566024a9c8ac519f5035606a813e85cb534492b42e185760cdc1f641b388765e0c15881b305360cdc05f842f08920a2c46b83bd00550b16022812c857706bca1c803f07890ac60d9829b017e3b5a0d9c29b066e02fc38085d308765bc422482b11b6a235c14581b2856f0734365879285630a6c15b82b1087602fc41742b1853656242e99591287210ec19b801d0ae64a248b082aa85370a6c38495a30bb20f0409f429b8ba6564414d42ab852600aa14dc2c1027d0a4e240846884c75b542074261ae461a2a12ecc150c622f12100d4b9052506ae0d58a8f058907e60078e2683df0c9cb2441bb81ca60320d0d5b52f760afa0c3c055030d06463d281f8821f4c6c125409d8262027494c809d2f0604c4bce843b00aa00f408780e52f76038479781a0813b0154797809d006a00f408780e52f76038409881a0813b015401e810f003604c41ab801d0daa1b5c15e809d0e9a136204ec01d00aa04d4098812b1c9e009c961803d06ae4cac087801b01c20394bdd86d50dae0af404e8f2f27320d8c6878191043207f48c54191803a015409a81310256393c01392c3007a0d5c995810f0036038407297bb0daa1b5c15e809d1a1e3cbc9cc836303e21e944b8803109121d4c025409da7321b5c3d286d504c6064412e960d0d9a1c8c0738f1d0476235c04e85f283434204835873b25dd05ce01590d3254505b602d819482c3068440c82948293256414d41458cce02cc24a839c824b127c08ec443280d03260e381c314e9030e2e885e50c121a5c1cc81248017181c00580c90bce049c0a2811d297e4b9c00e8603102a39ac7a0828b0892030a0a2c01d130a19b407a411d8c0e002c064801d0c06205408e84cb0ce65d7cb1580c2823b3f5c01b40c38c0e421489c8fd28017049c06487a70d4a007440a85ff0c0601c4093800b01921e9c30386710cda19cc4c282b11f72112489b8a0f2636006409b80c3142e26540b0874a81eb007440a825a8017032400e87a70c0e03d405f92fd0d4a19b43378985282a265400584532442004c50793931fa5002e3d386a50cda4cc497e93dd00160a2c13083e3005503d632780c9003a1e9c352866d0cde2614a0a80c90f4e1a9497e8607132a03d4ac487a725fa0804540802a81eb04942298a0f2441032634d8697003a1e9c303801503de06ec3be804d082103160648071018903267978d3515c60aec68e8d7711f620e441688410fae442c06281c719c6073402a80c901ea340c1a4950b028a)) (q (ReplayFast.packedGroup 6 0x1b141f88eb683171eb4aab801100aa0f2c338935308fa4dec15b417380220a2a086c32f031601542d9810d031a0224aab81cd002a1eb4015817502e61bfc488937b105603c49ae417380aa05ca0c5c0550c0e05ca0c1c03726f505ce02f818c82df012c1378fc082db015409f416187120bf417f8160819f12540c580ce82331b7c815824b0961044e7978c32820b124c2478ace81bb2aac2498cd08193032457984871ac90326249848515b902f62d08189155e3354bcf8cc881773fc400840a7892a2724be5408ba552066427a40118022049c05f80bb2f36022c2e786930c36061406480bd090204140539792817b004405d80bd024e4484bcd808b033e00ac220916f088a275430e818527e602fc79785cf0c1217d40c381270c56062406280a316f640ac33382612426567a064c0bb0022049c04589d5030a02f479791212f36067c2e7860903620374220916f03f601545bd92ee81170324008812701765e6c05f818502261754b0193f3023260d4ae0816d004e5be4045416d8022049c05d81130baa061405f816d09020fb4082416d8022049c05d81130baa02f40649603017e00ac0ca823b004e3df208cc011017e2392089c0bf0e110416093865d2d623fb2064c0c90902031c95540c9805610f4b9840bd818e0c5a05dc127017e061426481910daa1d34189818280b704b4869402d801e04b2008c267017e196c008802d0176562410c805b00da01ac7d784a5017a1104215844522de061c1828376817b016c0938185017e00ac17d81732546038c717402d802202fc38481a90059029e16f980c805b3e3c05f87090022049c32c864705a6065411d9731009e04642f8980d0d6a3a72008c127017e04fc02297bf017e04fc0938045226e02fc05d805b094a17d409f8055024e011432d862b088207648b780c50312097c7ce85cf024e02fc05d805b0c023ebc00886e9268a0824a78944f0f162744110800f03f2038c016810506020612016c16f2365004605d8601017e016c7d782cf094a3cbc2e78127014e00444e88221001e011418881a7128e089ca8380bd097208a2008c3150b9e00b409380bf054e56240f7806d00d653f40db829700222b6c24f8a771b2902ee2e78127017e359c2b9818502da0372053c0bf050200b430080bf00b63ebc16784a51e5e173c101806d00d6191c16a82d3014e044c0ce80c901760b7c0fc8228833b049c28280c88227049c05f83ed0a0a0e1456d8e330511029e093902b171a184c05f84752c924dfc25084b9031e12d416f819d05f6044c50f8481014e2aaa101c127017e27441108045034e572411c41a7824e0e147e9416d835e0fb410982208193049c0c2402d824e2bbc315802d150a17f432c8f2f01921a2c24080c707b25e047c740c9824e2bbc32d8af10f322b3c05f862b118223244658843291a29cc04480a904ca2b0c5cb8746805b049c064802d02da0612016c0c9017e069c384928705ea00b495580c70055069e06480bf0bea016c3008faf059e2bc4797812715de1e645508667017e18ac56781850d1214144648843291a057c53940c9817e03241a581a70e1208ec35b85f105a9069e05f834b0dd208242e786012b324c240b7c6472d4503260b780bf2b9208ec02d86011f5e0b3c5788239024e2bbc3cc85f51542199c05f862b08ea59240298f2f159e1a244648843291a0324539416f817e02f48878203049a2afcab38acf02de1c247428243005a261c0f88ab5063a12ba0b7d10f049a02fc05e820300b642ac55a416d8cfa03040b7402d824e10f40b68345024e111421e80bf032a086411d9731200617c401681a70d6e0b545484345817e049c2ea9567159e1874578843d085611049c1819504760d1435a86b7156a14bc1b986eb1a190d168a585f12e6108be243822e86871acc397914a86235c84126932b1f660c440718358865b0ecc568424b838e29ca00ec01d0495032600e80c8851f007414741ab803a06aa0a4c01d02910cae00e880e808f007402340dd803a03720d2c01d0349064600e8190855f00741574031803a00c2193c01d091106c600e81b0810f00740434211803a084218cc01d0631067e00e819e810300740404313803a183210fc01d043d09ee00e827a862300746e04309803a249a182c01d1e1d056600e8158859f00741674301803a4a9217dc01d1ea10bd600e880285cf007437642e5803a1a4206fc01d01bd0b8600e89da85bf00742d44011803a004216ac01d1305064e00e819285a700744b242bd803a256215dc01d12a90aa600e8952853700744974297803a24aa012c01d0049092e3d6896e809f11d40274095812a110c00581d6812b002c0938015012a4344be64223824e54420f1c5490145076605f842b03b105be09397ad0a09040e8b98942820347d48fb873923dd031e09380c681570394125409fa1660f9c85e404fa9c208ea01fc03f0c0e049c1eb403f809e027c01f80ab024e01c43d6931b141e073400e80a90cd604cc01b908b0202563ca1f983708ad04060548037052d02ae7ed81fc809f07340f3931b0f5a00dc04480ab075e013a055d49f0f5a07340f3803721160aec178803f01564f1c5d8829b0ab64c6c25f809f00aa00dc01f8163024e040c0b7846112762404111893705c213846d98101220902ae2ad931b039a079c01b82bb05e2) (q (ReplayFast.packedGroup 6 0x7dc373802100e2291438280e301360d5465e825b0a72002c2af8097a226143404b85590ad1025e0058071012e05ac24084952e665b62010c6d70e9e1e940fb86e70e0a2914005807100420d941ad837103b22d445a2831d021d00863a787a503ee1b943828a450daa1b5c010916301aa1d3c382807100161e9452286d7004207640fb86e50daa458c3738b5d03664e6c07a810fa32614342af911281eb0b7416490cd218e131c865409b834606b40d7813d0a364dd2010c6d70e9e1e940fb82d30dce1c14522875700161b54038836301d6091431382590aba008404d9399035a068c09e809d26e9026e161809b11ad00861238c07141a2a2c4b08c21186a30dc059811702960c3c0e8888929e9002e36b80710f4a3cbc005810f0042053c07a8b5b223e0dec0ec81ea829f053ca0a86d700161e9401081f71e5e02ec37386e504b61c14522810f0daa01c48d481a702ca14e40d9813f2446375c1c5916307de49620b2c6e7265606cc0b241a78366069c0efd32b02c9069e3dd813f00d605961ea804a829f002c3d280bb0ebd03d60a781d906c9008605d800b0f4a03d479786d50dae00840ab818901460aa432f8165282a27ec062940f0e061f6445f94091a4e0fac7ae41658daa1b5c0ab81890042028c154810f1e5e01c40b28a6f127a25045ad8b67038e053c3d0836f06ca12340d3955b16ed069e36e841282cb3cbc36a86d70042055c0c480a30552043c038837106f6281c88f8a091592349c089848d2ab60594062410f80163cbc36a86d700e21e9459c8cc9021e0dd41af8c131976076405d875f0a72556c0d341d9948a07dc1a9825505a5069e67189c7138a2abc154802102ae2eec051818902cb1b744e7410f9e5e3324557800b0f4a50540088ce301720624a2880f58a721d7a05cc6d50dae00760ab80f50039002e3a7800b0172501c67140b99e5e002c664807116721c9c65d835f0e4a3384557853f28a2069c0c4400b8e4e3cbc038800b029e447a005cf2f00e202e408c800b105a20e441988a50e4a069c0c480c528322b24862936681731d3ca03400b8e4a1c9c3a78f2f00e2002ca03816480171c94393870f00e202e4087800a8173447c6858d3301724cec5098cfa82cb35bc68e91132a16092499d410f872601c43a7940702321c943a687270e1e0c6c37f832f034e0624062879f2e5e210441c88a5105a043c59c914d2ce63382087c3930232043c0a7c35b06e22d3a087c79f2352043c209868524c9043e3cf814f092a043c05c8d010a7e2d22087cb4f2ce6346a05cc3412a162dd2005c0b907261b5c14d87230f061e043d2870b04a204842f2800b05ce04443dd95a3021e5ce205cc3370219025e03883932e520a744088363113a4d7c04b816507265ca4038829d06c6204444e935f012e02e465e81cb03b1025e18d8a69063a0c8cb6f82ed012e1ba498586512db607d4beb96d683b32ccc6dd8b3d0af600440d2c7a5188905961c985132e5201c405c8cbd1022227444393c302ca1c3c3928329197d059603885132e520e4c05c8cbd02d6204445192dd053a0c6c362857b00221e943af81a501e605940668061027d06969e185491022228443e84ed0946156465f416b94ce4f0c55440b98a260a7418d97290daa1b5c03881cb07261e9437380b903ee197c0ab96e925d617d474240b98a26204444e888700e215ec387872501722ccc0f08b3d02165a6205cd3c3197e042c30a400b80e215ec00887a51672113c0058cbb06be503c29c853f19c21c943af400b889e1b5436b87a50e4e002c0c4816b0a22337cc0681a505ca59a490b86e7301a3a14197818f2b2602e20b5c727138e2714557807116721b54b94837502d6304c051824d063203aa005c727155e1b5436b87a502ae002c3868a450dce32c466f871f2116335209cc3ed02710076093801c836b562413841498dae052201cc0550071015e0da8056837b01541b641b784a60c7a0d8c055198906a605f828a834f049c58b41a1824e4bfa0cfc1270d4106760938d9a832b049cbc240eda80e0754a688d81065e03b47a981bf2d224f1a03fc07f0f564d2a0c8c2190455062e19b8206830724cc5554175a51e3f120b5c9cd0959038e0718dbe82b707c49774139827209ea097c1750cfd048637f8120821b1e0c193405780ae05aa02ec05d0dfe03a4aab8011039a015419b9217065e0224041815b046e4ab410b810d025e083c8b58536821b01549bd810c80bb03a40e6832f066e020c02e415b81120cbc0e6805510fe0afc1859438824708f40ad405d82460174b984123aaae03a40ad813b063600440e6808300e2048c4b991ab233a46a41f9825c824701c4074955702b60c6c05481230306555c074849f039a022419780552b0a2facc0682f1023e0684211846b037a0c2c0aa96671221060e0449557182a41a458e83670e2e4324364913f00ee11c429c854102662fea091d55703bd0436a1c82b716e103a602a8123002a27d49bd8055024600544fa818302aa44040e68481065e02243d68175021a0ac403885391e5e555c0c5831b01d208c48f2891123d9062ebfb97308247043415887ad066e555c00881cd00aa048c0f38037141e27d40aa869e824700ac1978089039a1eb40ba810d056201c429c80551e5e0c6caab818b1056048c516855b06e62b5c7d3871508e2) (ReplayFast.packedGroup 6 0x16410d80d3225d016685f83a505ba46aa028c0371f6e04d400c4049806e3edc00c8049026a4662024c049225e137c32490be8093006401b8fb7007a01441f9806f046a47d2020c0550082099c31d916a806f47ac00c804923760ffc40f91f4803300647db8037237601261fa91ea806f006485f80371f6e47d41ff91ea806f005482980370dfe47e41778eb50ba600647db805923e210ec1198449225e1344024821d00d1016600a9053006e1bfc8fc84e905de3ad42e980191f6e08cc897821d1c4a041c9b987fd23c6036496891870006059c804843f008610cc01581e5251d00de00a80191f6e414c8cc91eb07ea0ffc1fd83e9237647d401591c9084e10fc21d92890bca473c80491f1043201d485f82390252043cb2691f90f1e343a00cd1eb006e42fc01091bb20a6138400c91991a760b8c10d912f123a05346d94019804246ec85f905301aa1bfc19a805d23f25974133801911ad00de85f80212376414c8f584e1006e466402c80d587e647d202cc6ff124a47e201bc4e114550086ac48e55002a008201ac9e31dfa0b5c83c8c272429005679787ad002a067c337801501c600d40eb8481006e590484282f129e2039c3398789002a038ca4f80350fb60c6c1d84037802a19bc07180d5002a1e0c07187ad006e1cac0049477120500de00a81d7087600d401b801d293e425c0758b02806f005401a80e708ba0cbc8384015802a00dc01a80e902fa0162074c015022d038e3d681a08163117c05a405f8162034200ac0e3002a00d4078805f2b120f62071c01500be5f0c89b4035806a00540cd4035833a0cdc7f581170c0e0654035803501c608ec3d6802721c5038ea2a80e30c0e03a4b9897f71eda42042f54035822e181c11181b528aa066c09380e92b1e10ec01a4117824e0a2a075c0e901d6094c0a840f580ee2d82075c0e90599038e0758607024e47d430386810432038c07a91a90c1e171c13b931f0bba07b445d82dd0ffe13dc05a410f85c642da07ac0f501c6181c0eb823b084e562cb9840f58c0e4732071c60701c62e0c09386070d02086407580f5021e38448fa410f81c6181c0cd8427239903d60718607024e03d480e84271d9503d6075860701ea3e0c093902104321a0430794490bb903d60758607024e286c81080e304321a040eb9449084e407498f8135117610d47f240eb8c0e42f2071c0e3021e049c30380eb21ea086408b91a901ea22ec3ff84f7217903d60938681263e164c07a84431d9503d6303812701ea4a5a08bc607217a181c13b91a8821f181c8dc40f5885a3b2a075c12701d603d43408607043247d48e6860f1b5a42f207ac607200d03ae071860703ae10a48dc91ef01d6401c10c90bd026a5e5c5d140eb8c0e075c95d958b13c1038e303812723e9037600e908081ab5cc4b2097be8173047402640b5a31a0b047d24097a80e1ebcbe381792cfd02560058708810f0c040298086809709b42f285ed0e1500fe30086e50e1500be07184e70981008e00e8cd3155600bc668803f0cca123422d802310c6231c4368f5d07860bc41794023805e334400e8cd30f322aac0118b35038200fc05a804b07fe0802025c02f19a217d4025803f1556008c59a81c1003a334c3cc8be5176a116c07683371c62060a025c023166a332400e8cd30a9a00bc66887991556070401f8665091a02d4667851324e227ac053403f805e0374663802f19a200746698023166a4d84667804b012e521c630889d2a661d8c4438455081650b46664023aaae008a017c02f15564c8c1178cc6805f007466981271556333c0118b35187e00ac1278c11051602346678aab01522cd40178cd1012a12646699521198d00be0548b35085a0234340802f093e012c3b1402f999e2aac6308e210a923322011cccf005e008c0308098805f017402a81cd195636da011c03f19a20174667802f187e01547f08aab0b0e029c45088a3015a02cc44192dd18c2033404682650196076c10f855b0d9632b46668cc90046332a04cc05d02d900fe02e8055007e04fa025c01d166a3344669804b012f2cd46678aab092a334ca4388a3118622749af854b0f3e3f8405988bf2f8a55c414a8061176a17d4979404b98c233446678aab2826304424a82db221e256c65c402f8f36334c00ec01d066e007400587a505320abc8438010803b1e9400580bb1d9e1c9c39084a523fe1c8c1848f2f132a01c400e932b026a207c9d4980d2151007605d876100e20074956818917a22ce45578cc9177232ec03387a106be124ca1990ec803b10ec2e99289282a10bc1508bd104f1002e017801d00161b5c05d8169082e0262017c0b9003a002c3d29407008a00443af872516220be2010c1370105007636a86d7003a1d3c0178f19057a096c21d87a503ee1b9c010816e805f00bc3d2874f032e008427f802f0f4a1d3c0cb81b30042012c3d285e92c8260d40a4402f80421d3c03887a5005e07dc12d86e70366077c4e89835009500be36a86d705520aaa010c6d50dae00840ab82a905263c6401540218e9e1c141d086d70e9e1e940fb82d30c161b9c372825b0e0a29143ab800b0daa01c439a80d500420764075862704b215749d081b3013604fc3788d6106aa0c7c7828845005e135413b890e8043157c3a787a503ee1b9c0108071197a096c5228539012e002a06ac74f0f4a)))) (q (q (ReplayFast.packedGroup 6 0xa42dd935f04e64dba034c06914cd004e03c806302f2011c0098023039623a4a07800514ce008c00e8ab900eb0d840448aa8800b602444e935f0cce3f7cacf879f1c4222fca40936f11aa00a48a1833d067e001419288271bb1004e031801322ea299a009c0790cce011c3cf817903924d9c45f9481113a5024030935f0bea23540fa917500262be2031c0470a92018c7978047038a01e40bc980902c6000c011940f06a200745c689d713a61b743b44063808e071403c81790a926024454884300c60074797802300ea523455c40758046011c03c854902c60044a2880dd0077021c01d4063803a31ac03c8047152a515c03a405f80c6017a043c24d050501e60ba8075008e01e4a078087003a038a043c547031101e61c9801d01c60de403c8089029d01be00e8089066e0d7481981bc80a7156c0aa818d0a6206e422b404780de014c55a8f2f0046071c07887a102f201f49658839105a5e7c66c8047003a33d47bc85f511ea319ca7e94df27e608d46608245013251ec59f4047956a03c4797807d00465e7c66c804700462ad40e380f10f424b2c41f88c302f217d447a868f18ce197ca7e867b27e5011e0118ab5038e03c43d0807d259621043eb81790022011c00fc061003d011e023831b027e0114bdf407d803a44cc044898680a73cbc0118bbd156a05e40298b3f0022019c00e8cf5291a21043eb801e80a72ad40788179008e3cbc0118321196653c40fa805318ce1ba418d820b043d014e3d08667105223541168812808f011c02983350045014e078807d177a17f455a80530f42071c1568bb7017a319a03ec06f00a6011c0788179156a01f40118b1f011a06a203ec331008d014e0238ab500ce0cdc5de404780a604fc022804680a7338c03080b50772014c023903e80a7018407980b0808f01547978023003a011c55a80f100461c6441d88cb076e336467a8b3f231e4e0c38484af0d8a118c47b8ced2f7e00f402980ab02b1011e55a80f102f217d41c9801d19ea03e460c8055167e070434e8cd909fa199c63380c10cbe01f4030812b058e04c401e8b1f01c20234023804d010d01f68998eee80eb3cbc011406f80063062034c0711571012e1c386e11161010e0548132800b199c059838902c2001201dc01d004b3cbc13e4003809602ec0018025007604fc37f8075067100ee012802b000602ec80788d722d601f4133951b03621bfc1fc8338804b02ec46b916b00fa012c1338025036e546c01d842d039a555c22180d70b660da40a980512f1e07a2012c0bb11ae10fc001804b00de04fa001c0bb11ae45ac03e804b04ce2f440018043255a0094221830c8087010cb6881cd05c10096034800380962f4405d88d722d601f40ee801904ce546c0b1802504ae4ab4001930510962314858827723390096ac480248097015405d826711ae53ac8b5401386660902006c7af2f06501c006833700264c6c9b084430aa606fc02592071e9215dcc06404b83aa020cb98401380361ebc9b08013079e10dc0ae906b23fd006e08f80970419004e0ea808316e100360ea800d2c6e050408d8138801b006caab931b14a61ebc0ea801b2636004c0258083280e03b4aab813d0196046c45a817b037e1c248c78efd083e278c00682e315722d0c5e08093127613546d9401b83aa002400d96370273020c85440578a1e5e5200dc1d50012501cbc1955700da006c09c80df0326015c05d8443294e0a2c0ad401b83aa55440ea87af007e006c009826d2aae02ecb7e815ba102056a009c381023e067a004c009002601ac15d40bd83ea065a034c02b030a01a423380bc830b00ac0ce913703420cdc0c241a19d0e470c1f28fb0833f150cb33967e833b44dc022813e817b00ac03491e8802b005405e4103802a040a022c0150089020e00a8082833700549474197802a085a092c0150249062600a8188818b0054062413b802a04ea03cc01500f1005e00a8016832b0054196418b802a062a0c8c01508a9061600a9288830700542cb417d802a0b620bcc015090505d600a92a282df0054930416b802a15ca0b4c015242d059e00a817482cb00543094157802a5aea0a8c0151ef5053e00a8b40829b005465a4149802a321a09bc01518d104a600a8cda824f00546964123802a324208ec0151941045e00a8ad0821f005455b4107802a2d8a080c01519d503c600a8cf281df00546a240eb802a344a074c0151a81039e00a8aa281cb005463d40e3802a33da06cc0151949035600a8b2c81a7005463840c9802a2872063c0151a7902fe00a8d4881430054654407580d200aa037c6ff2f7d0106ad186ff2671009600a8709017e10fc2198449005601bc02080a100ea031c01282d880eb00540c2941500e9028600c810107f2383a012c0a100de10cc21f804301920394ac88479004a167c1e6939a81931c2421f84330892031c037802b0192240c10240c9802a04d44f381910245031e2c58b4d0b1101be021806f25c901d600a80c880df00543848449120e10fc0158433017e0064077818900de108485e91cd083646a2037c0c70d0a0062034c3fd07f23ec2024c0150091016600a849e80a300540c2404983a6061201bc22511fa0b448c44019802a00648f58037008a46ea01bc0371f6e006402484c70156478a024c01500a2466402491f9217e00dc7db80d50ba2) (ReplayFast.packedGroup 6 0x1db4465800514062b22023c0891582001489f8ac88087059405f8ad319125f2c24a906c805f011c016816500a6519c0e480430036008c012858711464b7406880ad00ae041c5ac953d0cfa00ba02bc01b004a014c01681650392161c45192dd019a023411f4047805a014c0e4804302ca006c0118057004a01442c3946d11461e0c96e80d1015a02cc1c880470291015e0838b250166029a029c04300062a2c535804b82aa02a42ad94cc808700b40b2801b0046058c36f8043022e2b4c7c8914f1146230c01285fd10b2269494a83c3153219940c89421158d010e00d8025005a0594a33801b0dbe008c2c388a325ba03440598043017e34bc64484190ec6011e1e185fd10b1010e00d86df005a05942c388a325ba034405980ad0046228442b94670086011c01585fd080605241e18190808f008c1d485fd005a000c06480170566049c0a4948901d5010e016854b02ca006c36f858711464b7406880b3015a519c01a8859005f0f0c017403b9406001201ac65f2812049c33e8148805f006c1c88050805b006c0628023005a1b7c56780ef003a351c3cc8be51a565f14642867d0182000c61c80051236510c688402d803603d2014c0f727210096082819480370094a0a80290046019c56987992aae29ac5648061280e03b455d93610aa62b1c56686650096006c5654029a80e154c01483b90f5e0754bc19361024a00b498d81bf005e60347a49730805f12f425f969d0aed00b69b081d50aa6008c01285fd00520ee47da8b7102d6057425e980c8053075401481092f3a10ec7d44029804607543d78109010603b405c8029026a4e0c440893a80534c6c07681d5010604243d7802913325bac4814029800a505475b906b092e590401a4025804a03a42a99406804b062408b802300ce505405f9557020e0704bc193610902049c9a487d3110e4ffcb8f810b018d008e53f801d17c200940118bd90a2200a457e813b0f3e0bac450887d2a1e2f545eb87e917b6001453f813b29ae3f0c5e684a108e500a653f801d17c204ec24a8089000a2f3489f8bd6804b008c5ec8bdd01da2f0ca0a807726c229fc09d8bd500ae040a011c11f05e260340118bdd03aa03b40418005031e0e0404b801b26364d84b2496671e4d008e011851317ad008e17883c314fe04ec014980d0942008c03b8bdd15fa50540128be080476034250811f004600740308be103022bf4012c02517ad00a643c887d10ce22847ae97cb17aa4d845ee402394fe00745f0813b092a072401182f107862f5c28996771142215c0148402804729fc00e8be102761e7c2bd8bd90a220baca8780a7114222745ea81990166220c4438ba700460f0ca7094f10cd100a61dc8a7f003a2f8409d8495039215ec00882f1301a0f0c250911d09762f545ed8bd70a26151cb3b92e111421064046887d08ae156c57e80259f860012011c7632a66064420580fb17b5007e6eb8004802b38bc002c005002a4dc40114015800a555c01d80050f5e00a41c9941503aa501c0768083002a007c5838025066e084404d8013005e0d5200fc005280e154c29c803b008600b43d0801f02f2071cbcf97a109c62cdc66b88410c5e23440a5841d0fce20dc048817101b65c7a021c005282a0032016c005282a038c3ce80290276007caab9783280e03b40bc814f0a7205fc0c5948d026e21043eb858500c2125c00d818902ce143c0804029803e071c0028029064200b43d09361005a0014076801f17ca32ba016c00501da0532014c01f005200ec0cd85fd00ce00b201dd361000900a60029361003e066c0338029005b007c002941501c626740944029803e019c0e382ad0f421c64a2684fd18c62edc13a9560803f00149b88023021e505455c955714ce00a4b30883f1186007c19b8a7d26c24504556401f800a007c558801b301a02ac674401f800a007ca034029800a03b4553940726e2008c18d8321013629f408680131562007e2a9800501da2a9c3708aaf2aae299c9b880230706043ca0a8ab90f322acc9b088b10cca2ab2009d78303aa1ebc17886e70d5900160098aaf00523cbc01180470392007c00980790f3e05e4051801d19ce515c4f48b392f421c6418380050a7233c4a95802d1e2d00a601d802922ea14e400f8013008e2ce429f854b19c2339c39287d48077008c0148539003e004c0218b39292e00ea021c01300f2011c00894570a7e339c0d28ce08077010c6784029808e01e4797802328a2007400f801300220a0c1268306803f004c0018c12802701e400180470052004c54493671152210c00f8f2f016e008a00fc01f294e008a00fc0470006004c031824702f20e4c037401380263cbc011802902f2011ca4b801f157201d4a07401f8052011c03c81791e5e008c0e598091152210c38c831b0026228c96e8011003e0202009c0631e5e008c023802900f2299ca2880131642004401d40298052021c023853b0a8e018c00880531686069459e4053808e01e40088071157233c405480530816106410a8cdc8053011c2a380630006091c0388c1c8027018c0018047002614e429d802900d2024c123807f182d024e3ea872500e22cf2034c029008e004c2a3806300062d0c60e81cf19e100a602380130a8e018c03c8179004601a42898028810f144c02340298166072c3338811014e3cc494580cf113a)) (q (ReplayFast.packedGroup 6 0x152407e808a8037001c009c1730035004600c94a7007100360038f2f1909001e003801100e20032008c0070af60044011802b002600cc0148b2e8067001c0f18013800e15ec00880230056004c2478033154a0d445324033800e004c2bd8011004600ac1c9826328a100ae005834e8047001c00e802e801b0224017400780560e4c0018c0b000e02a4011800d003a006401c83370112012c0c380a3194600144c385390d921072015d557000f004c011801d000a5b54003802b2f3e4d84593402b8146001c0098023038e007400296d5283220fc461883b119621043eb87e7107a21f400687a101fa1b24501854d02e20664c0b82b901a20ffc1fb84ee800f004c01181c7003a0014b6a9419107e230c41d88cb10821f5c3f3800d0f4226d44d88b2b0926028c07e86c9140615343a487130e220ae49a6814702e218bc2fb808f012206643f980d100ca001a011c005154200341c9801d00461ebc00987a12aae51840518a650aa603f436481c306062a7a006c01d001a329a009c013003a0282009c01301a61cd407380ed0066036406a849106a1004e00c8039066e00ec3d781d52f06004c01582f7000a04bc1cb4013803200e419b8211000a0c748c99407003200e419b80a30136004c287811c80771cd401980d501ce036424881ff063a0012019c0892aae0364017cf2f005600bc644803306b60012019cf2f005e322455280a102ee144c051402f805600bc07380050146123c9a0402f805e00ac797814901460d840e487170922151ca42889f1196242c002402f8056028c2a3802f06c25142017c0a30a8e4d9c44f88cb00561c5c79780052e0a242a015c02f003a31f40158004805f50549b88c7d005e555c591402f98e6039454b83792f3e4d8463a402b81ca2a5c63c84951e5e31cc1b9940f0053151c051401b8006301a00cc2191e5e000401c801b0076006455085fd282a2a94aab978326c2299424080331535006600d8003003200a4008888f181500a6aab80198076124c01c80010f42071c5f2801b005600445958019014626c44da8029003a329a014c5fd0926019c0e387a1291a0de4317862d0a9a210441d9165269a1f9c3eb88cb0eda198c047809100be03443a281990d8e00a40b8402b80560004a0a849703aa324c59380a3005e32342a9979c8077006c000803901ce0364a0a80a12aae0354a4688410fae22ac9b081228037000401d80e70922007405083510036035201dc00101461fc400080390646001201cc039175a00ecaab8af6807700ec000803926e22eb201dca7b038204ec01c8bad282a2ebc3cc948d007600ac24b944d175100ee53d8493027500e60518a7b02761254797800100722bdc0388baf0a8e503c1b08089174900e653d813b092a0d4400e8bae806b016c00240338cca0de48b2402fa91a210441b87e706f2153438a83c912f6135c30a402d903e5624135881f004b2f440024023954a0dcc54c401b80ba05b450780388003008c0168001003a059400d81c9006600bc0128b5b0a222f9402e8055039a34c469380cb02be0cea012c02d0036000400e8025006612540e4802f1a72556444e88872e3e128401a980d1a6100d60168511000100960168001004a00ce2898188804b000c012802f0226012c699402f805a144c0004025805a007400080250a2634e2012c02d003600740b280010046000c28980251146230c96e88a110ae072424a948102262d6c051854b0a22019c03485fd17ca48cc69880d1006a0bc405683c3080a4df4423880b2c6620d4a218d0a804b12549b394870a8e2d6a00dc001005a144c5644001803a014c012802d02ca006c0008119005e3dac2c1889d10ce008c01980bf16ca010c6a18d39007634fcc0682f12dee0f0c9e38f5d101a53f4697403b9146230c44e8887065217f415c4033800200bc00d802d02ca04647b585831146008c01288c3113e232c01980e916be34cc2fe82b9007500ce0298025005a059400d8001005e3dac0118003006604642c1810711464b74031806880671c5401681650036000408c802f1ed6160c44f88cb0076006c0008119005a05940118025005e3dac2c18053113a221cb8f84a1301a0544a1688a311864b7469884a900ce281c02f934925c202440399232804b006c0124001803600940b1802f005a008c001800102de494479197cb0bfa019c45088a3014e215c96e88c3015e102403488b92465000600d802502c600bc01681650046000c2bf88a11146215c44192dd118600040748d43159a284450a85fd00ae07240338be500be01a497580a72a7a10243b88663015e00cc73294950f9a1f2c08a83aa800300b400d8025000207240234001805a059400d80250afe228c96e8163004600040348047808e2b4a034c0670199000601681650afe228c96e889d110e228442b80230006000408b80bf00ce1c549a480d1024e02b40cc80b3015e148428f8149081619f423f83c3080e100c2fd838d1cca134c4a54001805a05942bf88a3118622744438023000617f491992eb0cca018c486890915a6000402b87cb10a2166415a851d094e2b22031c5fd25d61984332857f1146230c15c88a110ae019c0538409033202bc29094952606577a02bc5f90c5e1a2a017c023005e019c029c01b004a00b40b28023022e2b4c2fe8047023229ac2c392eb113e) (q (ReplayFast.packedGroup 5 0x740054007800e029200fc00701b90076003809c8037001c1b24017800e005a00cc00702f900560038246801f001c0fe400d800e0ed2004ca8b000f00340038015001e568c0088029004e5e3c0044015801a001c00a802d02d605a437f85d12296055c2f28b7107b202e402683ed00910056003802b004e010c1f983ff0052269c011400d804a003409a8011804e008c02283f50051003601280050e1200b48698029004e00441fa802280130f6c00d4007866e003400a8019001e001c11c8047007209fc0dd8036800f00b4003823507b200bc0044019802a00b400689d107da001c11a83d9007e00bc1478058802b02ec0068015008a3de404a828b2e62021401c4015817600347bc8095250e0fb400c80850515003600e86010c0a02ecb7e8283008208d40068e37003e005435b916306860482006c01d00da01ac05d802d026204ac02a800d01be064c019980d04fe0f64236803100690076797823b048601ac05d803d003a0a2cb7e8283011a012c255803b002602245c6807d008602cc0b28df68097090c00280bb00d65bf4195971d0dd20a440f98269307a563c0279730808318143008239008e09fc255834b1f320102023c02d16e1002e0058ddc8087002c04f4041851a06aa003c1ef000d00fe14f8006807b0a347af403b851a3b0201cd10f000d00de76f800680670a3440e402fa9fa001a015c00b217900a600590b0804f002c85c402380163e32010c00b2159006e00590b280330a8c0034013a15e002e00d80230042001400c80130016434c2e8818301862dc2010c00b2f7e006e02280208033002c0028023048600b400d801907ea009c16890ce804f004c90282dd23f9008e00280130042010401b4021800a004c088401b8016050c7d340198026464c16e82cb2411004e0098019000a006c00940198bb2006200dc2c517a1006600e8ffa8027004c02a801300324b2435d818f00164dfc99590a88033004c096800f004d004e00c80248017006c009804101760084143828300160212010c01b01760a2c04e801280370084009801980321bfc002861700360ba4828401b800a185c174904307e6413200cc005084a3752009c025000a04d493b4011807a04b2006c5790509002609280bb0515001e00c8039001a512c0518011001a1ebc00381491532006401c81d501da0cdc9b0800918da00fc63f83d32f2a0bc46414011801a001c00c80390a1e320c0ea833726c203fa006c0190072529c00680110026001c54c8149092a023439a802f000a022459293bd01fa028a009c0071e5e004a008c00d000e004454c8149191212543cf80050146006c0468071164a) (ReplayFast.packedGroup 2 0x1e5e001c0018005001e008402e80010036004a003c007282a555c0044007866e001a004c005001a004a003c007002204fa003c051001608d401785f500060064030800700f60a92003c003002e199c08c8015003e001c8b281450011002e00287090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34783 : (runProg 6 (evenMask 217) (s34783,get4 s34783 0) p34783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h82 h88 h90 h94 h100 h102 h106 h108 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34783 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R Z6952 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z941,Z4510,Z7574,Z941⟩,⟨(R u36 Z1839 36),Z5309,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u124 Z2682 124),Z6124,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,Z7157,(R u65 Z232 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4776 u72 72),(R Z7761 u108 108),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2030,(R Z5457 u106 106),Z2030,Z2030⟩,⟨Z2859,(R (R Z6362 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z481 u12 12),(R Z3998 u72 72),(R Z7277 u82 82),(R Z481 u12 12)⟩,⟨Z1355,Z5067,Z1355,Z1355⟩,⟨Z2230,(R Z5633 u106 106),Z2230,Z2230⟩,⟨(R u124 Z3115 124),Z6559,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z710,(R Z4286 u106 106),(R (R (R Z7496 u24 24) u88 88) u108 108),Z710⟩,⟨Z1520,Z5183,Z1520,Z1520⟩,⟨Z2476,Z5859,Z2476,Z2476⟩,⟨(R u127 Z3253 127),Z6727,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7034,(R u65 Z31 65)⟩,⟨Z978,Z4544,Z7631,Z978⟩,⟨(R u102 Z1906 102),Z5341,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2739 113),Z6166,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3760,(R Z7185 u82 82),(R u102 Z283 102)⟩,⟨(R Z1177 u88 88),(R Z4809 u72 72),(R Z7836 u108 108),(R Z1177 u88 88)⟩,⟨Z2083,Z5496,Z2083,Z2083⟩,⟨(R Z2907 u88 88),(R (R Z6387 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4040 u72 72),(R (R Z7310 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1399,(R Z5088 u90 90),Z1399,Z1399⟩,⟨Z2319,(R Z5692 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6595,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4326,(R (R (R Z7515 u24 24) u88 88) u94 94),(R u15 Z741 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5205,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2528 113),(R Z5987 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z6776,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R Z1021 u88 88),(R Z4660 u106 106),(R Z7690 u94 94),(R Z1021 u88 88)⟩,⟨(R u102 Z1964 102),Z5393,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2783,(R Z6207 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z346 79),Z3827,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z4838 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2133 u106 106),(R Z5528 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6430 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4163 u106 106),(R Z7345 u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨Z1464,(R Z5112 u90 90),Z1464,Z1464⟩,⟨Z2354,Z5744,Z2354,Z2354⟩,⟨Z3198,Z6631,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z760 15),(R Z4378 u90 90),(R (R Z7533 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5234 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2545 49),Z6015,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z6829 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z7104,Z141⟩,⟨Z1072,Z4728,(R (R Z7726 u94 94) u108 108),Z1072⟩,⟨Z2002,(R Z5420 u90 90),Z2002,Z2002⟩,⟨(R u63 Z2808 63),Z6311,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R Z7237 u82 82),(R u65 Z437 65)⟩,⟨Z1301,(R (R Z4884 u72 72) u106 106),Z1301,Z1301⟩,⟨Z2151,(R (R Z5567 u90 90) u106 106),Z2151,Z2151⟩,⟨(R u63 Z3037 63),(R Z6519 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,Z4232,(R (R Z7401 u24 24) u88 88),Z669⟩,⟨Z1504,Z5144,Z1504,Z1504⟩,⟨(R u102 Z2389 102),Z5832,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3228 u94 94),(R Z6675 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4438,(R (R Z7554 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1823 36),Z5267,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2621 113),Z6075,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,Z6878,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3514,(R (R Z6957 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z951,(R Z4527 u106 106),(R (R Z7583 u94 94) u108 108),Z951⟩,⟨(R u36 Z1844 36),(R Z5320 u106 106),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2696 u100 100),Z6132,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7163 u108 108),(R u65 Z239 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4785 u72 72) u90 90),Z7770,(R (R Z1127 u82 82) u94 94)⟩,⟨Z2038,Z5463,Z2038,Z2038⟩,⟨(R Z2881 u24 24),(R (R Z6367 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4005 u72 72),(R (R Z7284 u82 82) u108 108),(R Z485 u12 12)⟩,⟨Z1366,Z5073,Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z5643,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3121 u108 108) 124),Z6570,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R Z720 u94 94),Z4294,(R (R Z7500 u24 24) u88 88),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5189,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2501 u108 108),Z5870,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3257 127),Z6744,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R (R Z7042 u82 82) u94 94),(R u1 Z36 1)⟩,⟨Z985,Z4628,(R Z7642 u94 94),Z985⟩,⟨(R u102 Z1952 102),(R Z5356 u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2750,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u102 Z293 102),Z3764,(R Z7195 u82 82),(R u102 Z293 102)⟩,⟨Z1235,(R (R Z4814 u72 72) u90 90),Z1235,Z1235⟩,⟨Z2096,Z5507,Z2096,Z2096⟩,⟨(R Z2911 u88 88),(R (R Z6392 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z4128,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u79 Z557 79)⟩,⟨(R u124 Z1427 124),(R Z5095 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2330,Z5727,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6603,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4343 u106 106),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5214,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z5992,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7088 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1046,Z4682,(R Z7694 u94 94),Z1046⟩,⟨(R u102 Z1968 102),(R Z5400 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2790,(R Z6219 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R Z374 u24 24),Z3832,(R Z7218 u82 82),(R Z374 u24 24)⟩,⟨Z1289,(R (R Z4852 u72 72) u106 106),Z1289,Z1289⟩,⟨Z2139,(R (R Z5535 u90 90) u106 106),Z2139,Z2139⟩,⟨Z2984,(R Z6475 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R Z7351 u94 94),(R u15 Z621 15)⟩,⟨Z1471,(R Z5120 u106 106),Z1471,Z1471⟩,⟨Z2361,Z5751,Z2361,Z2361⟩,⟨Z3202,Z6638,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4396 u90 90) u106 106),(R (R Z7537 u24 24) u88 88),(R u15 Z767 15)⟩,⟨Z1791,Z5243,Z1791,Z1791⟩,⟨(R u49 Z2549 49),(R Z6035 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z6839,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3683,Z7112,(R Z162 u12 12)⟩,⟨Z1081,(R Z4756 u72 72),Z7734,Z1081⟩,⟨Z2009,(R Z5428 u90 90),Z2009,Z2009⟩,⟨(R u63 Z2824 63),Z6326,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R (R Z7245 u82 82) u94 94),(R u65 Z447 65)⟩,⟨Z1305,(R Z4890 u72 72),Z1305,Z1305⟩,⟨Z2155,(R Z5573 u90 90),Z2155,Z2155⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6532 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z690,Z4250,(R (R Z7408 u24 24) u88 88),Z690⟩,⟨Z1508,Z5166,Z1508,Z1508⟩,⟨Z2401,(R Z5839 u106 106),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z6683 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z878,Z4458,(R (R (R Z7558 u24 24) u88 88) u108 108),Z878⟩,⟨(R u36 Z1827 36),Z5289,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2632 113),Z6087,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z6996 u108 108),(R u65 Z23 65)⟩,⟨Z965,Z4533,Z7591,Z965⟩,⟨(R Z1893 u38 38),(R Z5329 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),Z6143,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z258,Z3742,Z7171,Z258⟩,⟨Z1142,(R Z4795 u72 72),(R Z7782 u108 108),Z1142⟩,⟨(R u36 Z2048 36),Z5485,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2885 u24 24),(R (R Z6374 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z512,(R Z4018 u72 72),(R Z7290 u82 82),Z512⟩,⟨Z1388,Z5077,Z1388,Z1388⟩,⟨(R u36 Z2247 36),Z5659,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3125 63),Z6576,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4302,(R (R Z7505 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5195,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2505 u108 108),Z5955,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7047 u82 82),(R u1 Z41 1)⟩,⟨(R Z996 u24 24),Z4638,Z7649,(R Z996 u24 24)⟩,⟨(R u102 Z1956 102),Z5362,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2768,(R Z6186 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z305 15),Z3774,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u15 Z305 15)⟩,⟨Z1248,(R (R Z4820 u72 72) u90 90),Z1248,Z1248⟩,⟨Z2108,(R (R Z5514 u90 90) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4138,(R (R Z7319 u24 24) u88 88),(R u76 Z602 76)⟩,⟨(R u76 Z1437 76),(R Z5102 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2343,(R Z5732 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6610 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4353,(R (R Z7524 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5222 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z5999,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7092 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1053,Z4696,(R Z7701 u94 94),Z1053⟩,⟨(R u102 Z1972 102),Z5407,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2794,(R Z6232 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R Z378 u24 24),Z3854,(R Z7224 u82 82),(R Z378 u24 24)⟩,⟨Z1293,(R Z4856 u72 72),Z1293,Z1293⟩,⟨Z2143,(R Z5539 u90 90),Z2143,Z2143⟩,⟨Z2990,(R Z6496 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z646 79),Z4190,Z7375,(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),Z5132,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2370 u38 38),(R Z5820 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3214,Z6652,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z788 79),(R Z4412 u90 90),(R (R Z7546 u24 24) u88 88),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5254,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,Z6849,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3697,(R Z7122 u94 94),Z194⟩,⟨Z1085,(R Z4763 u72 72),Z7751,Z1085⟩,⟨Z2016,Z5440,Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6346,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z455,(R Z3978 u72 72),(R (R Z7252 u82 82) u108 108),Z455⟩,⟨Z1309,(R Z4900 u72 72),Z1309,Z1309⟩,⟨Z2189,(R Z5580 u90 90),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6539,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,(R Z4260 u90 90),(R Z7437 u94 94),Z694⟩,⟨Z1512,Z5171,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6700,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z888,Z4482,(R (R Z7562 u24 24) u88 88),Z888⟩,⟨(R u36 Z1831 36),(R Z5295 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2636 113),Z6100,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z6915 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z7006,(R u65 Z27 65)⟩,⟨Z970,Z4538,Z7604,Z970⟩,⟨(R u102 Z1899 102),(R Z5336 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2731 113),Z6155,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3749,(R Z7178 u82 82),(R Z272 u38 38)⟩,⟨Z1168,(R Z4802 u72 72),(R Z7823 u108 108),Z1168⟩,⟨(R u102 Z2059 102),(R Z5490 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2896,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4032 u72 72),Z7305,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,Z5083,Z1393,Z1393⟩,⟨Z2303,Z5683,Z2303,Z2303⟩,⟨(R u63 Z3136 63),(R Z6584 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4314 u90 90),(R (R Z7510 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1629,(R Z5201 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R Z5964 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R Z7057 u94 94),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4656 u106 106),(R Z7679 u108 108),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),Z5369,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2778 u38 38),(R Z6195 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u79 Z340 79)⟩,⟨Z1274,(R (R Z4825 u72 72) u90 90),Z1274,Z1274⟩,⟨Z2125,(R Z5521 u90 90),Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6408 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z612 76),Z4158,(R Z7338 u108 108),(R u76 Z612 76)⟩,⟨Z1447,(R (R Z5108 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2348,(R Z5737 u106 106),Z2348,Z2348⟩,⟨Z3194,Z6619,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),Z4358,(R (R Z7528 u24 24) u88 88),(R u79 Z753 79)⟩,⟨Z1712,(R (R Z5228 u90 90) u106 106),Z1712,Z1712⟩,⟨Z2541,Z6007,Z2541,Z2541⟩,⟨Z3317,(R (R Z6805 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z7097,(R u65 Z128 65)⟩,⟨Z1064,Z4710,(R Z7719 u94 94),Z1064⟩,⟨(R u102 Z1976 102),Z5412,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2798 102),(R Z6275 u108 108),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7231 u82 82),(R u1 Z414 1)⟩,⟨Z1297,(R Z4879 u72 72),Z1297,Z1297⟩,⟨Z2147,(R Z5562 u90 90),Z2147,Z2147⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6508 u94 94),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z657 79),Z4210,Z7393,(R u79 Z657 79)⟩,⟨Z1499,Z5140,Z1499,Z1499⟩,⟨(R u102 Z2382 102),Z5827,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,Z6660,Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4420 u90 90),(R (R Z7550 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1819 36),Z5262,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2575 113),Z6062,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,Z6866,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3707,(R Z7132 u108 108),(R u65 Z221 65)⟩,⟨Z1095,(R Z4768 u72 72),Z7757,Z1095⟩,⟨Z2025,Z5450,Z2025,Z2025⟩,⟨(R u127 Z2849 127),(R (R Z6356 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z476,(R Z3988 u72 72),(R (R Z7260 u82 82) u108 108),Z476⟩,⟨Z1343,(R Z5059 u90 90),Z1343,Z1343⟩,⟨Z2210,Z5600,Z2210,Z2210⟩,⟨(R u124 Z3106 124),Z6548,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z702,Z4270,(R (R (R Z7490 u24 24) u88 88) u94 94),Z702⟩,⟨Z1516,(R Z5175 u106 106),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5851 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z925,Z4496,(R (R Z7566 u24 24) u88 88),Z925⟩,⟨(R u36 Z1835 36),Z5300,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2660,(R (R Z6114 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3491,(R (R Z6932 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R (R (R Z6954 u24 24) u88 88) u108 108),(R u1 Z5 1)⟩,⟨Z948,Z4522,Z7577,Z948⟩,⟨(R u36 Z1840 36),Z5311,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u124 Z2684 124),(R Z6127 u94 94),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R Z7158 u108 108),(R u65 Z233 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4777 u72 72) u106 106),(R Z7762 u108 108),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u36 Z2035 36),Z5458,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2862,(R (R Z6363 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R Z482 u12 12),(R Z4000 u72 72),(R (R Z7278 u82 82) u108 108),(R Z482 u12 12)⟩,⟨Z1356,Z5069,Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R Z5634 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3118 u108 108) 124),Z6563,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z715,(R Z4288 u106 106),(R (R Z7497 u24 24) u88 88),Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5184,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,Z5863,Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z6728,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7037 u82 82),(R u65 Z32 65)⟩,⟨Z979,Z4550,(R Z7633 u94 94),Z979⟩,⟨Z1911,(R Z5345 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6168,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z290,Z3761,(R Z7186 u82 82),Z290⟩,⟨(R Z1179 u88 88),(R Z4810 u72 72),Z7839,(R Z1179 u88 88)⟩,⟨Z2084,Z5499,Z2084,Z2084⟩,⟨(R Z2908 u88 88),(R (R Z6388 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4048 u72 72),(R (R Z7311 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1405,Z5090,Z1405,Z1405⟩,⟨Z2326,Z5694,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6596,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4328,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u79 Z742 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5207,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2529 113),(R Z5988 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R (R Z7085 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4664 u106 106),(R Z7691 u94 94),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1965 102),Z5394,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2787 102),(R Z6212 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z349 u72 72),Z3829,(R Z7215 u82 82),(R Z349 u72 72)⟩,⟨(R Z1285 u90 90),(R Z4845 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2134 u106 106),(R Z5529 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,(R Z6431 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4164 u106 106),(R Z7346 u94 94),(R (R u76 Z617 76) u108 108)⟩,⟨Z1465,(R Z5114 u90 90),Z1465,Z1465⟩,⟨Z2355,Z5746,Z2355,Z2355⟩,⟨Z3199,Z6632,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z761 15),(R Z4380 u90 90),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u15 Z761 15)⟩,⟨Z1765,Z5236,Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6019,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R Z6834 u94 94) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z147,Z3668,Z7106,Z147⟩,⟨Z1074,(R Z4752 u72 72),(R Z7727 u94 94),Z1074⟩,⟨Z2004,(R Z5423 u90 90),Z2004,Z2004⟩,⟨(R u63 Z2811 63),Z6314,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R (R Z7238 u82 82) u94 94),(R u65 Z440 65)⟩,⟨Z1302,(R (R Z4885 u72 72) u106 106),Z1302,Z1302⟩,⟨Z2152,(R (R Z5568 u90 90) u106 106),Z2152,Z2152⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6523 u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z671,Z4234,(R (R Z7404 u24 24) u88 88),Z671⟩,⟨Z1505,Z5145,Z1505,Z1505⟩,⟨Z2390,Z5834,Z2390,Z2390⟩,⟨(R Z3229 u94 94),(R Z6676 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4444 u106 106),(R (R Z7555 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1824 36),(R Z5285 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2622 113),Z6080,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R (R Z6887 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z6979,(R u65 Z20 65)⟩,⟨Z960,(R Z4528 u106 106),(R Z7584 u94 94),Z960⟩,⟨Z1871,Z5323,Z1871,Z1871⟩,⟨Z2700,Z6135,Z2700,Z2700⟩⟩,⟨⟨Z244,Z3738,(R Z7165 u108 108),Z244⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4788 u72 72),(R Z7777 u108 108),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2039,(R Z5481 u106 106),Z2039,Z2039⟩,⟨(R Z2882 u24 24),(R (R Z6368 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4006 u72 72),(R (R Z7286 u82 82) u108 108),(R u76 Z486 76)⟩,⟨Z1369,(R Z5074 u90 90),Z1369,Z1369⟩,⟨Z2241,(R Z5656 u106 106),Z2241,Z2241⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6571,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R Z721 u94 94),Z4296,(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5191,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2502 u108 108),(R Z5911 u94 94),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3258 127),(R Z6748 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R Z7043 u82 82),(R u1 Z38 1)⟩,⟨Z986,Z4630,Z7645,Z986⟩,⟨(R u102 Z1953 102),Z5358,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2753,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z294 u72 72),Z3765,(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z294 u72 72)⟩,⟨Z1236,(R (R Z4815 u72 72) u90 90),Z1236,Z1236⟩,⟨Z2104,(R Z5509 u90 90),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z593 76),Z4130,(R (R Z7316 u24 24) u88 88),(R u76 Z593 76)⟩,⟨(R u76 Z1428 76),Z5098,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2339,Z5728,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6604,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4344 u106 106),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5215 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z5994,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R Z7089 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1048,Z4684,(R Z7696 u94 94),Z1048⟩,⟨(R u102 Z1969 102),(R Z5402 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2791 102),(R Z6223 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z375,Z3847,(R Z7221 u82 82),Z375⟩,⟨Z1290,(R Z4853 u72 72),Z1290,Z1290⟩,⟨Z2140,(R Z5536 u90 90),Z2140,Z2140⟩,⟨(R Z2986 u60 60),Z6483,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z622 15),Z4176,(R Z7352 u94 94),(R u15 Z622 15)⟩,⟨Z1490,Z5126,Z1490,Z1490⟩,⟨Z2364,(R Z5817 u106 106),Z2364,Z2364⟩,⟨Z3203,Z6639,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z768 15),(R Z4406 u90 90),(R (R Z7539 u24 24) u88 88),(R u15 Z768 15)⟩,⟨Z1808,Z5244,Z1808,Z1808⟩,⟨(R u49 Z2550 49),(R Z6036 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,Z6841,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3684,(R Z7113 u108 108),(R u76 Z175 76)⟩,⟨Z1082,(R Z4757 u72 72),(R Z7736 u108 108),Z1082⟩,⟨Z2010,(R Z5430 u90 90),Z2010,Z2010⟩,⟨(R u63 Z2826 63),(R Z6330 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R (R Z7247 u82 82) u94 94),(R u65 Z449 65)⟩,⟨Z1306,(R Z4894 u72 72),Z1306,Z1306⟩,⟨Z2156,(R Z5574 u90 90),Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6534,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,Z4254,(R (R Z7409 u24 24) u88 88),Z691⟩,⟨Z1509,Z5167,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6684 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z885,Z4466,(R (R (R Z7559 u24 24) u88 88) u108 108),Z885⟩,⟨(R u36 Z1828 36),(R Z5292 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2633 113),Z6091,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z6905 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6998,(R u65 Z24 65)⟩,⟨Z966,Z4534,(R Z7592 u108 108),Z966⟩,⟨(R Z1894 u38 38),(R (R Z5333 u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2718 49),Z6147,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z261,Z3745,(R (R (R Z7174 u24 24) u82 82) u88 88),Z261⟩,⟨(R Z1153 u24 24),(R Z4796 u72 72),(R Z7787 u108 108),(R Z1153 u24 24)⟩,⟨(R u36 Z2049 36),Z5487,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2886,(R (R Z6375 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z524 15),(R Z4020 u72 72),(R Z7291 u82 82),(R u15 Z524 15)⟩,⟨Z1389,Z5080,Z1389,Z1389⟩,⟨(R u36 Z2253 36),Z5660,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3126 63),Z6579,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4304,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u15 Z728 15)⟩,⟨Z1606,Z5196,Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z5959,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R (R Z7048 u82 82) u108 108),(R u1 Z42 1)⟩,⟨Z1005,Z4646,Z7670,Z1005⟩,⟨(R u102 Z1957 102),(R Z5366 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),(R Z6188 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1259,(R (R Z4821 u72 72) u90 90),Z1259,Z1259⟩,⟨Z2109,(R Z5517 u90 90),Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z603 76),Z4142,(R Z7321 u94 94),(R u76 Z603 76)⟩,⟨(R u124 Z1438 124),(R Z5103 u90 90),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2344,(R Z5733 u106 106),Z2344,Z2344⟩,⟨Z3175,(R Z6611 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z750 79),Z4354,(R (R Z7525 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5223 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6002,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R (R Z7093 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1057,Z4698,(R Z7702 u94 94),Z1057⟩,⟨(R u102 Z1973 102),Z5408,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2795 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z379 u24 24),Z3861,(R Z7226 u82 82),(R Z379 u24 24)⟩,⟨Z1294,(R Z4858 u72 72),Z1294,Z1294⟩,⟨Z2144,(R Z5541 u90 90),Z2144,Z2144⟩,⟨(R Z2991 u60 60),(R Z6500 u94 94),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4198 u90 90),Z7385,(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),Z5134,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2376 102),(R Z5822 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3215,(R Z6655 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4417 u90 90),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1814 u100 100),Z5255,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2570 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z6851 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3701,(R (R Z7123 u94 94) u108 108),(R u1 Z200 1)⟩,⟨Z1086,(R Z4764 u72 72),Z7752,Z1086⟩,⟨Z2019,Z5443,Z2019,Z2019⟩,⟨(R u127 Z2841 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z459,(R Z3980 u72 72),(R Z7254 u82 82),Z459⟩,⟨Z1311,(R Z4902 u72 72),Z1311,Z1311⟩,⟨Z2191,(R Z5581 u90 90),Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6543,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,Z4262,(R Z7440 u94 94),Z695⟩,⟨Z1513,(R Z5172 u106 106),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z6703,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z889,(R Z4486 u106 106),(R (R Z7563 u24 24) u88 88),Z889⟩,⟨(R u36 Z1832 36),(R Z5297 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2645,(R Z6103 u82 82),Z2645,Z2645⟩,⟨Z3465,(R (R Z6918 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,Z7007,(R u65 Z28 65)⟩,⟨Z972,Z4540,(R Z7613 u108 108),Z972⟩,⟨(R u102 Z1900 102),(R Z5337 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2732 113),Z6159,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3756,(R Z7179 u82 82),(R Z273 u38 38)⟩,⟨Z1171,(R Z4805 u72 72),(R Z7826 u108 108),Z1171⟩,⟨Z2064,(R Z5491 u106 106),Z2064,Z2064⟩,⟨Z2897,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4034 u72 72),(R (R Z7307 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1394,Z5084,Z1394,Z1394⟩,⟨Z2304,(R Z5688 u106 106),Z2304,Z2304⟩,⟨(R u63 Z3137 63),Z6587,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4318,(R (R Z7511 u24 24) u88 88),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),Z5202,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),Z5970,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z6767,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z7065,(R u65 Z62 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4657 u106 106),Z7682,(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1961 102),Z5370,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2779 u38 38),(R Z6199 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1277,(R Z4827 u72 72),Z1277,Z1277⟩,⟨Z2128,(R (R Z5525 u90 90) u106 106),Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6410,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4160,Z7339,(R (R u76 Z613 76) u108 108)⟩,⟨Z1452,(R Z5109 u90 90),Z1452,Z1452⟩,⟨Z2349,Z5739,Z2349,Z2349⟩,⟨Z3195,Z6624,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),Z4366,(R (R Z7529 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R u36 Z1726 36),(R Z5229 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2542 49),Z6008,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z6818 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z7098,(R u65 Z129 65)⟩,⟨Z1069,Z4712,(R Z7722 u94 94),Z1069⟩,⟨Z1977,Z5414,Z1977,Z1977⟩,⟨(R u102 Z2799 102),Z6287,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R (R Z7233 u82 82) u108 108),(R u1 Z415 1)⟩,⟨Z1298,(R Z4880 u72 72),Z1298,Z1298⟩,⟨Z2148,(R Z5563 u90 90),Z2148,Z2148⟩,⟨Z3018,(R Z6512 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),Z4212,Z7395,(R u79 Z658 79)⟩,⟨Z1501,(R Z5141 u106 106),Z1501,Z1501⟩,⟨(R u102 Z2383 102),Z5828,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3225 u94 94),Z6663,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4422,(R (R Z7551 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1820 36),Z5263,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2597 49),Z6063,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z6867,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3708,Z7135,(R u65 Z225 65)⟩,⟨Z1096,(R Z4769 u72 72),Z7758,Z1096⟩,⟨Z2027,Z5451,Z2027,Z2027⟩,⟨(R u127 Z2850 127),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z477,(R Z3990 u72 72),(R Z7262 u82 82),Z477⟩,⟨Z1349,Z5061,Z1349,Z1349⟩,⟨Z2212,(R Z5601 u106 106),Z2212,Z2212⟩,⟨(R u124 Z3108 124),(R Z6551 u108 108),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z704,Z4272,(R (R Z7491 u24 24) u88 88),Z704⟩,⟨Z1517,(R Z5177 u106 106),Z1517,Z1517⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R Z6720 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z926,Z4498,(R Z7567 u94 94),Z926⟩,⟨(R u36 Z1836 36),Z5303,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2663 36),(R (R Z6115 u24 24) u88 88),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3493,(R Z6935 u94 94),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R (R Z6955 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z949,Z4524,(R Z7578 u94 94),Z949⟩,⟨(R u36 Z1841 36),(R Z5313 u90 90),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u124 Z2688 124),(R Z6128 u94 94),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3721,Z7159,(R u65 Z237 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4780 u72 72),Z7765,(R (R Z1125 u82 82) u88 88)⟩,⟨(R u36 Z2036 36),Z5460,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2871,(R (R Z6364 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z483 u12 12),(R Z4002 u72 72),(R Z7280 u82 82),(R Z483 u12 12)⟩,⟨Z1357,Z5070,Z1357,Z1357⟩,⟨(R Z2237 u108 108),(R Z5635 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3119 124),Z6566,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z718 u94 94),Z4290,(R (R Z7498 u24 24) u88 88),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,Z5865,Z2478,Z2478⟩,⟨(R u127 Z3255 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z980,Z4552,(R (R Z7638 u94 94) u108 108),Z980⟩,⟨Z1923,Z5349,Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6172 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3762,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),(R Z4812 u72 72),(R Z7843 u108 108),(R Z1180 u88 88)⟩,⟨Z2087,Z5503,Z2087,Z2087⟩,⟨(R Z2909 u88 88),(R (R Z6390 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z4122,(R (R Z7313 u24 24) u88 88),(R u79 Z555 79)⟩,⟨(R (R Z1418 u12 12) u60 60),Z5091,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2327,Z5704,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z6600,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4340,(R (R (R (R Z7517 u24 24) u88 88) u94 94) u108 108),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z5210,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),Z5990,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z6794 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R (R Z7086 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1023,(R Z4672 u106 106),(R (R Z7692 u94 94) u108 108),Z1023⟩,⟨(R u102 Z1966 102),(R Z5398 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2788,(R (R Z6215 u82 82) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z360,Z3830,(R (R Z7216 u82 82) u94 94),Z360⟩,⟨(R Z1286 u90 90),(R Z4848 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2137,(R Z5531 u90 90),Z2137,Z2137⟩,⟨Z2965,(R Z6452 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4168,(R Z7349 u94 94),Z618⟩,⟨Z1468,Z5115,Z1468,Z1468⟩,⟨Z2358,Z5747,Z2358,Z2358⟩,⟨Z3200,(R Z6635 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4393 u90 90) u106 106),(R (R Z7535 u24 24) u88 88),(R u15 Z762 15)⟩,⟨(R u36 Z1770 36),(R Z5240 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2547 49),Z6023,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z6835 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3670,Z7108,(R u36 Z148 36)⟩,⟨Z1075,(R Z4753 u72 72),(R Z7728 u94 94),Z1075⟩,⟨Z2006,(R (R Z5424 u90 90) u106 106),Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z6318,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R (R Z7241 u82 82) u94 94),(R u65 Z441 65)⟩,⟨Z1303,(R (R Z4886 u72 72) u106 106),Z1303,Z1303⟩,⟨Z2153,(R (R Z5569 u90 90) u106 106),Z2153,Z2153⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6527 u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z688,Z4238,(R (R (R Z7406 u24 24) u88 88) u108 108),Z688⟩,⟨Z1506,Z5147,Z1506,Z1506⟩,⟨(R u102 Z2394 102),Z5836,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),(R Z6679 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4450,(R (R Z7556 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1825 36),Z5286,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2623 113),(R Z6083 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,Z6898,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R Z6988 u94 94),(R u65 Z21 65)⟩,⟨Z961,Z4530,(R Z7587 u94 94),Z961⟩,⟨Z1886,(R Z5327 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2701 49),Z6139,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z247,Z3739,(R Z7166 u108 108),Z247⟩,⟨Z1129,(R Z4791 u72 72),Z7779,Z1129⟩,⟨Z2040,Z5483,Z2040,Z2040⟩,⟨(R Z2883 u24 24),(R (R Z6370 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4007 u72 72),(R Z7287 u82 82),(R u76 Z496 76)⟩,⟨Z1371,Z5075,Z1371,Z1371⟩,⟨Z2243,Z5657,Z2243,Z2243⟩,⟨(R u124 (R Z3123 u108 108) 124),Z6574,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R Z722 u94 94),Z4298,(R (R Z7502 u24 24) u88 88),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5193,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),(R Z5935 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3259 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7044 u82 82),(R u1 Z39 1)⟩,⟨Z990,Z4634,Z7646,Z990⟩,⟨(R u102 Z1954 102),Z5359,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2755,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z300,Z3769,(R (R (R Z7203 u24 24) u82 82) u88 88),Z300⟩,⟨Z1238,(R (R Z4818 u72 72) u90 90),Z1238,Z1238⟩,⟨Z2105,(R Z5510 u90 90),Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z594 76),Z4132,(R (R Z7317 u24 24) u88 88),(R u76 Z594 76)⟩,⟨(R u124 Z1429 124),Z5099,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2340,Z5729,Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z6607,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4346,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5218,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z5995,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z6799 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R (R Z7090 u24 24) u88 88) u108 108),(R u65 Z115 65)⟩,⟨Z1051,Z4692,(R Z7698 u94 94),Z1051⟩,⟨(R u102 Z1970 102),Z5404,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2792,(R Z6227 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R Z376 u24 24),Z3848,(R (R Z7222 u82 82) u108 108),(R Z376 u24 24)⟩,⟨Z1291,(R Z4854 u72 72),Z1291,Z1291⟩,⟨Z2141,(R Z5537 u90 90),Z2141,Z2141⟩,⟨(R Z2988 u60 60),Z6487,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u15 Z634 15),Z4186,Z7359,(R u15 Z634 15)⟩,⟨Z1491,Z5127,Z1491,Z1491⟩,⟨Z2367,(R Z5818 u106 106),Z2367,Z2367⟩,⟨Z3208,Z6643,Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4408 u90 90),(R (R Z7543 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1809,Z5247,Z1809,Z1809⟩,⟨(R u49 Z2551 49),Z6042,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R Z6843 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3686,(R Z7118 u94 94),(R u76 Z181 76)⟩,⟨Z1083,(R Z4760 u72 72),Z7738,Z1083⟩,⟨Z2013,Z5432,Z2013,Z2013⟩,⟨(R u127 Z2834 127),Z6334,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R Z7248 u82 82),(R u65 Z450 65)⟩,⟨Z1307,(R Z4897 u72 72),Z1307,Z1307⟩,⟨Z2159,(R Z5577 u90 90),Z2159,Z2159⟩,⟨(R u127 Z3057 127),Z6535,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z692,Z4256,(R Z7412 u94 94),Z692⟩,⟨Z1510,Z5168,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z6691,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z886,Z4470,(R (R (R Z7560 u24 24) u88 88) u108 108),Z886⟩,⟨(R u36 Z1829 36),(R Z5293 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2634 113),Z6094,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R (R Z6906 u82 82) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z6999,(R u65 Z25 65)⟩,⟨Z967,Z4535,Z7594,Z967⟩,⟨(R Z1896 u38 38),(R Z5334 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3746,(R Z7176 u82 82),(R Z270 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z4799 u72 72) u90 90),(R Z7788 u108 108),(R Z1154 u24 24)⟩,⟨Z2050,(R Z5488 u106 106),Z2050,Z2050⟩,⟨Z2888,(R (R Z6376 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4024 u72 72) u106 106),(R (R Z7293 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1390,(R Z5081 u106 106),Z1390,Z1390⟩,⟨Z2295,Z5662,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6580,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4310,(R (R Z7508 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),Z5197,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2511 49),(R Z5962 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R Z6760 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R Z7050 u82 82),(R u1 Z43 1)⟩,⟨Z1006,Z4648,Z7672,Z1006⟩,⟨(R u102 Z1958 102),Z5367,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2776 u38 38),(R (R Z6191 u82 82) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3813,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1260,(R (R Z4822 u72 72) u90 90),Z1260,Z1260⟩,⟨Z2121,(R Z5518 u90 90),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6404,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4146,(R Z7332 u94 94),(R u76 Z605 76)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z5104 u90 90),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2345,(R Z5734 u106 106),Z2345,Z2345⟩,⟨Z3177,(R Z6612 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z751 79),Z4355,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5224 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6003,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R (R Z7094 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1058,Z4706,(R (R Z7713 u94 94) u108 108),Z1058⟩,⟨(R u102 Z1974 102),Z5409,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u102 Z2796 102),(R (R Z6240 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z406,Z3866,(R (R Z7227 u82 82) u94 94),Z406⟩,⟨Z1295,(R (R Z4876 u72 72) u106 106),Z1295,Z1295⟩,⟨Z2145,(R (R Z5559 u90 90) u106 106),Z2145,Z2145⟩,⟨(R u124 Z2992 124),(R Z6503 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4202,(R Z7389 u108 108),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),Z5135,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2377,Z5823,Z2377,Z2377⟩,⟨Z3217,(R Z6656 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4418 u90 90),(R (R Z7548 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u100 100),Z5260,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),Z6050,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z6853,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3703,(R Z7127 u94 94),(R u1 Z201 1)⟩,⟨Z1093,(R Z4765 u72 72),(R Z7754 u108 108),Z1093⟩,⟨Z2022,Z5446,Z2022,Z2022⟩,⟨(R u127 Z2846 127),(R (R Z6354 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z465,(R Z3982 u72 72),(R Z7255 u82 82),Z465⟩,⟨Z1314,Z5057,Z1314,Z1314⟩,⟨Z2192,(R Z5583 u90 90),Z2192,Z2192⟩,⟨(R u124 Z3099 124),Z6544,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z696,Z4266,Z7484,Z696⟩,⟨Z1514,(R Z5173 u106 106),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6712,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z917,(R Z4488 u106 106),(R (R Z7564 u24 24) u88 88),Z917⟩,⟨(R u36 Z1833 36),Z5298,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2647,(R Z6104 u82 82),Z2647,Z2647⟩,⟨Z3488,Z6920,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,Z7013,(R u65 Z29 65)⟩,⟨Z973,Z4541,(R Z7626 u108 108),Z973⟩,⟨(R u102 Z1901 102),(R Z5339 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2733 113),Z6162,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z281,Z3758,(R (R Z7183 u82 82) u108 108),Z281⟩,⟨Z1174,(R (R Z4806 u72 72) u106 106),(R Z7833 u108 108),Z1174⟩,⟨(R u102 Z2070 102),(R Z5493 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2899,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2899,Z2899⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4036 u72 72),(R (R Z7308 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1395,Z5085,Z1395,Z1395⟩,⟨Z2316,(R Z5689 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3139 63),Z6591,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4322,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),Z5203,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z6768 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R (R Z7082 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4658 u106 106),Z7684,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1962 102),Z5372,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2781,(R Z6200 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1280,(R (R Z4831 u72 72) u106 106),Z1280,Z1280⟩,⟨(R Z2130 u106 106),(R Z5526 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6411,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4161 u106 106),Z7340,(R (R u76 Z614 76) u108 108)⟩,⟨Z1455,(R Z5110 u90 90),Z1455,Z1455⟩,⟨Z2351,Z5740,Z2351,Z2351⟩,⟨Z3196,Z6628,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z757 79),Z4368,(R (R Z7530 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),(R Z5231 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),(R Z6011 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6825,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,Z7101,(R u65 Z130 65)⟩,⟨Z1070,Z4720,(R (R Z7723 u94 94) u108 108),Z1070⟩,⟨Z1978,Z5416,Z1978,Z1978⟩,⟨Z2801,Z6292,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R Z7234 u82 82),(R u1 Z426 1)⟩,⟨Z1299,(R Z4882 u72 72),Z1299,Z1299⟩,⟨Z2149,(R Z5565 u90 90),Z2149,Z2149⟩,⟨(R u63 Z3031 63),(R (R Z6515 u94 94) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4222,(R (R Z7399 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1502,Z5142,Z1502,Z1502⟩,⟨Z2384,Z5829,Z2384,Z2384⟩,⟨(R Z3226 u94 94),Z6668,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4426,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1821 36),Z5264,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),Z6068,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z6874 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3710,Z7136,(R u65 Z226 65)⟩,⟨(R Z1100 u24 24),(R (R Z4770 u72 72) u90 90),(R Z7759 u108 108),(R Z1100 u24 24)⟩,⟨Z2028,Z5453,Z2028,Z2028⟩,⟨(R u127 Z2852 127),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z478,(R Z3992 u72 72),(R Z7264 u82 82),Z478⟩,⟨Z1350,Z5062,Z1350,Z1350⟩,⟨Z2214,Z5602,Z2214,Z2214⟩,⟨(R u124 Z3110 124),(R Z6552 u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z706,Z4282,(R (R Z7492 u24 24) u88 88),Z706⟩,⟨Z1518,Z5178,Z1518,Z1518⟩,⟨Z2465,Z5856,Z2465,Z2465⟩,⟨(R u127 Z3251 127),Z6721,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z934,Z4500,Z7568,Z934⟩,⟨(R u36 Z1837 36),Z5304,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2666 36),(R (R Z6116 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3495,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R (R Z6956 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z950,(R Z4525 u106 106),(R Z7581 u94 94),Z950⟩,⟨(R u36 Z1843 36),Z5316,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u124 Z2691 124),Z6131,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u65 Z238 65),Z3733,Z7161,(R u65 Z238 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4781 u72 72),Z7766,(R (R Z1126 u88 88) u94 94)⟩,⟨(R u36 Z2037 36),Z5461,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2880,(R (R Z6366 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z484,(R Z4004 u72 72),(R (R Z7283 u82 82) u108 108),Z484⟩,⟨Z1364,Z5072,Z1364,Z1364⟩,⟨(R Z2238 u108 108),Z5639,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6568,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z719,Z4292,(R (R Z7499 u24 24) u88 88),Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5187,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,Z5867,Z2479,Z2479⟩,⟨(R u127 Z3256 127),(R Z6737 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z7040 u82 82),Z35⟩,⟨Z984,(R Z4624 u106 106),(R Z7639 u94 94),Z984⟩,⟨(R u102 Z1951 102),Z5352,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2745 113),(R Z6175 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3763,(R (R Z7191 u82 82) u94 94),(R u102 Z292 102)⟩,⟨Z1181,(R (R Z4813 u72 72) u90 90),(R Z7845 u108 108),Z1181⟩,⟨Z2089,Z5505,Z2089,Z2089⟩,⟨(R Z2910 u88 88),(R (R Z6391 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z556 79),Z4126,(R (R Z7314 u24 24) u88 88),(R u79 Z556 79)⟩,⟨(R u76 Z1426 76),Z5094,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2328,(R Z5725 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z6602,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4342 u106 106),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u79 Z744 79)⟩,⟨Z1659,Z5211,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z5991,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3632,(R (R Z7087 u24 24) u88 88),(R Z87 u82 82)⟩,⟨Z1025,Z4680,(R Z7693 u94 94),Z1025⟩,⟨(R u102 Z1967 102),(R Z5399 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2789 102),(R (R Z6216 u82 82) u108 108),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z366,Z3831,(R Z7217 u82 82),Z366⟩,⟨Z1287,(R Z4851 u72 72),Z1287,Z1287⟩,⟨Z2138,(R Z5534 u90 90),Z2138,Z2138⟩,⟨Z2971,Z6466,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z619 15),Z4170,(R Z7350 u94 94),(R u15 Z619 15)⟩,⟨Z1470,Z5116,Z1470,Z1470⟩,⟨Z2360,Z5749,Z2360,Z2360⟩,⟨Z3201,(R Z6636 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4395 u90 90) u106 106),(R (R Z7536 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R u36 Z1772 36),Z5241,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2548 49),Z6030,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z6836 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3680,Z7111,(R u36 Z160 36)⟩,⟨Z1076,(R (R Z4754 u72 72) u90 90),(R Z7729 u94 94),Z1076⟩,⟨Z2007,(R Z5427 u90 90),Z2007,Z2007⟩,⟨(R u63 Z2815 63),Z6319,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R (R Z7244 u82 82) u94 94),(R u65 Z446 65)⟩,⟨Z1304,(R (R Z4888 u72 72) u106 106),Z1304,Z1304⟩,⟨Z2154,(R (R Z5571 u90 90) u106 106),Z2154,Z2154⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6528 u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z689,Z4242,(R (R Z7407 u24 24) u88 88),Z689⟩,⟨Z1507,(R Z5165 u106 106),Z1507,Z1507⟩,⟨(R Z2397 u106 106),(R Z5838 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3233 63),(R Z6682 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z875,Z4454,(R (R (R Z7557 u24 24) u88 88) u108 108),Z875⟩,⟨(R u36 Z1826 36),Z5288,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2624 113),(R Z6084 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z6901 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z6992,(R u65 Z22 65)⟩,⟨Z964,Z4532,Z7588,Z964⟩,⟨(R Z1892 u38 38),(R Z5328 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),Z6142,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3741,Z7169,Z249⟩,⟨Z1141,(R (R Z4792 u72 72) u106 106),Z7780,Z1141⟩,⟨(R u36 Z2047 36),Z5484,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2884 u24 24),(R (R Z6371 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4008 u72 72),(R Z7289 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨Z1375,Z5076,Z1375,Z1375⟩,⟨(R u36 Z2244 36),Z5658,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3124,Z6575,Z3124,Z3124⟩⟩,⟨⟨(R Z723 u94 94),Z4300,(R (R Z7503 u24 24) u88 88),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5194 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2504,Z5954,Z2504,Z2504⟩,⟨(R u127 Z3260 127),(R Z6752 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7046 u82 82),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),Z4636,(R Z7647 u108 108),(R Z995 u24 24)⟩,⟨(R u102 Z1955 102),Z5360,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2764,(R Z6184 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z302 15),Z3773,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u15 Z302 15)⟩,⟨Z1239,(R (R (R Z4819 u72 72) u90 90) u106 106),Z1239,Z1239⟩,⟨Z2107,(R Z5513 u90 90),Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4134 u90 90),(R (R Z7318 u24 24) u88 88),(R u76 Z599 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5101,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2342,Z5731,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6608,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4350,(R (R Z7522 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5221,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z5996,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z6800 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R (R Z7091 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1052,Z4694,(R (R Z7700 u94 94) u108 108),Z1052⟩,⟨(R u102 Z1971 102),Z5405,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 Z2793 102),(R Z6228 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z377 u24 24),Z3849,(R Z7223 u82 82),(R Z377 u24 24)⟩,⟨Z1292,(R Z4855 u72 72),Z1292,Z1292⟩,⟨Z2142,(R Z5538 u90 90),Z2142,Z2142⟩,⟨(R Z2989 u60 60),(R Z6495 u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z645 79),Z4188,Z7360,(R u79 Z645 79)⟩,⟨Z1493,(R Z5131 u106 106),Z1493,Z1493⟩,⟨(R Z2369 u38 38),(R Z5819 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3209,Z6650,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z787 79),(R Z4410 u90 90),(R (R Z7544 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),Z5252,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),Z6043,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,Z6845,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3688,(R Z7121 u94 94),(R (R Z190 u72 72) u100 100)⟩,⟨Z1084,(R (R Z4761 u72 72) u106 106),(R Z7749 u108 108),Z1084⟩,⟨Z2015,(R Z5436 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6335,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3930,(R Z7251 u82 82),(R u65 Z452 65)⟩,⟨Z1308,(R Z4898 u72 72),Z1308,Z1308⟩,⟨Z2162,(R Z5578 u90 90),Z2162,Z2162⟩,⟨(R u127 Z3061 127),Z6536,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,(R Z4258 u90 90),(R Z7423 u94 94),Z693⟩,⟨Z1511,Z5169,Z1511,Z1511⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6695,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z887,Z4472,(R (R Z7561 u24 24) u88 88),Z887⟩,⟨(R u36 Z1830 36),(R Z5294 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2635 113),Z6095,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z6914 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7004 u108 108),(R u65 Z26 65)⟩,⟨Z969,Z4536,Z7596,Z969⟩,⟨Z1897,(R Z5335 u90 90),Z1897,Z1897⟩,⟨(R u113 Z2727 113),(R Z6151 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3747,(R (R Z7177 u82 82) u94 94),(R Z271 u38 38)⟩,⟨Z1167,(R Z4801 u72 72),Z7812,Z1167⟩,⟨(R u102 Z2058 102),(R Z5489 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2891,(R (R Z6378 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z531 15),(R Z4028 u72 72),(R Z7296 u94 94),(R u15 Z531 15)⟩,⟨Z1392,Z5082,Z1392,Z1392⟩,⟨Z2300,Z5681,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6583 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4312,(R (R Z7509 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),Z5200,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2518 49),(R Z5963 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z6761 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z7054 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1016,(R Z4652 u106 106),(R Z7673 u108 108),Z1016⟩,⟨(R u102 Z1959 102),Z5368,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2777 u38 38),(R (R Z6192 u82 82) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3814,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z4823 u72 72) u90 90),Z1273,Z1273⟩,⟨Z2122,(R Z5520 u90 90),Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R Z6407 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z608 76),Z4148,Z7333,(R u76 Z608 76)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R Z5107 u90 90),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨Z2347,(R Z5735 u106 106),Z2347,Z2347⟩,⟨Z3182,Z6615,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z752 79),Z4356,(R (R Z7527 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5227 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6004,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7096 u94 94),(R u65 Z127 65)⟩,⟨Z1063,Z4708,(R Z7717 u94 94),Z1063⟩,⟨(R u102 Z1975 102),Z5411,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2797,Z6255,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R Z7228 u82 82),(R u1 Z408 1)⟩,⟨Z1296,(R Z4878 u72 72),Z1296,Z1296⟩,⟨Z2146,(R Z5561 u90 90),Z2146,Z2146⟩,⟨(R u124 Z3002 124),(R Z6504 u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4206,Z7392,(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),Z5137,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2378,Z5824,Z2378,Z2378⟩,⟨Z3220,Z6659,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z794 79),(R Z4419 u90 90),(R (R Z7549 u24 24) u88 88),(R u79 Z794 79)⟩,⟨Z1817,(R Z5261 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2573 113),(R Z6059 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,(R Z6864 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3704,Z7131,(R u1 Z213 1)⟩,⟨Z1094,(R Z4767 u72 72),Z7755,Z1094⟩,⟨Z2024,(R Z5447 u106 106),Z2024,Z2024⟩,⟨(R u127 Z2847 127),(R (R Z6355 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z466,(R Z3986 u72 72),(R Z7256 u82 82),Z466⟩,⟨Z1341,Z5058,Z1341,Z1341⟩,⟨Z2209,(R Z5585 u90 90),Z2209,Z2209⟩,⟨(R u124 Z3101 124),Z6547,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z697,Z4268,(R (R Z7489 u24 24) u88 88),Z697⟩,⟨Z1515,(R Z5174 u106 106),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5849 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6713,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z922,Z4494,(R (R Z7565 u24 24) u88 88),Z922⟩,⟨(R u36 Z1834 36),Z5299,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2653 36),Z6110,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3489,Z6929,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3557,(R Z7028 u108 108),(R u65 Z30 65)⟩,⟨Z974,Z4542,Z7629,Z974⟩,⟨(R u102 Z1905 102),Z5340,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2738 113),Z6163,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3759,(R Z7184 u82 82),(R u102 Z282 102)⟩,⟨(R Z1176 u88 88),(R Z4808 u72 72),(R Z7835 u108 108),(R Z1176 u88 88)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5495,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2906,(R (R Z6386 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4038 u72 72),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1396,Z5087,Z1396,Z1396⟩,⟨Z2318,(R Z5690 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6594,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4324,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u15 Z739 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5204,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2527 113),Z5982,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z6774 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R (R Z7083 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1020 u82 82),(R Z4659 u106 106),(R Z7688 u94 94),(R Z1020 u82 82)⟩,⟨(R u102 Z1963 102),(R Z5390 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2782 102),(R Z6203 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R Z4834 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2131 u106 106),(R Z5527 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z6422,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4162 u106 106),(R Z7343 u94 94),(R (R u76 Z615 76) u108 108)⟩,⟨Z1456,(R Z5111 u90 90),Z1456,Z1456⟩,⟨Z2352,Z5742,Z2352,Z2352⟩,⟨Z3197,Z6630,Z3197,Z3197⟩⟩,⟨⟨Z758,(R Z4374 u90 90),(R (R Z7532 u24 24) u88 88),Z758⟩,⟨(R u102 Z1757 102),(R Z5232 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2544 49),(R Z6012 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7102 u108 108),Z139⟩,⟨Z1071,Z4726,(R (R Z7724 u94 94) u108 108),Z1071⟩,⟨Z2001,(R Z5419 u90 90),Z2001,Z2001⟩,⟨Z2806,(R (R Z6294 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R Z7235 u82 82),(R u65 Z434 65)⟩,⟨Z1300,(R (R Z4883 u72 72) u106 106),Z1300,Z1300⟩,⟨Z2150,(R (R Z5566 u90 90) u106 106),Z2150,Z2150⟩,⟨(R u63 Z3036 63),(R (R Z6516 u94 94) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4230,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u79 Z660 79)⟩,⟨Z1503,Z5143,Z1503,Z1503⟩,⟨(R u102 Z2388 102),Z5831,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3227 u94 94),Z6672,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4428,(R (R Z7553 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),Z5265,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2610 49),Z6071,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z6875 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3716,Z7144,(R u65 Z227 65)⟩,⟨Z1112,(R Z4773 u72 72),(R Z7760 u108 108),Z1112⟩,⟨Z2029,Z5456,Z2029,Z2029⟩,⟨Z2855,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z3994 u72 72) u90 90),(R (R Z7273 u82 82) u108 108),(R Z480 u12 12)⟩,⟨Z1351,(R Z5066 u106 106),Z1351,Z1351⟩,⟨Z2229,Z5607,Z2229,Z2229⟩,⟨(R u124 Z3112 124),Z6555,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z708,Z4284,(R (R Z7494 u24 24) u88 88),Z708⟩,⟨Z1519,Z5179,Z1519,Z1519⟩,⟨Z2475,Z5857,Z2475,Z2475⟩,⟨(R u127 Z3252 127),(R Z6726 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z935,Z4502,(R Z7573 u108 108),Z935⟩,⟨(R u36 Z1838 36),Z5307,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u124 Z2678 124),Z6118,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3496,(R (R Z6949 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34783 ok34783)
