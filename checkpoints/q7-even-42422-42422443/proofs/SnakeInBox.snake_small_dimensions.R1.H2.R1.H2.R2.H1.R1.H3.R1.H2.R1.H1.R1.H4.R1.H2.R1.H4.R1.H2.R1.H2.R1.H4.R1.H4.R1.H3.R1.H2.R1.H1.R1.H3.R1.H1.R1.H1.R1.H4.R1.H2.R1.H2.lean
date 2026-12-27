import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s21518 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95667175669776) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 123159932829786) (lf 11342766217) (lf 11342766217)) (node (lf 51133398278219) (lf 120958627840048) (lf 51133398278219) (lf 51133398278219)) (lf 2105591)) (node (node (lf 13624254603) (lf 5637570584) (lf 13624254603) (lf 13624254603)) (node (lf 1387141674136125460) (lf 1062930883168428052) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 942183) (lf 9002920942854914785348) (lf 942183) (lf 942183)) (lf 3162419)) (node (node (lf 12013756563) (lf 92363808997416) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 936859779543466058) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 3178861)) (node (node (lf 121506572181645) (lf 13825065012) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535523123217) (lf 990893082487259148) (lf 44535523123217) (lf 44535523123217)) (lf 206716776947830) (lf 1080971124630487086))) (node (node (node (lf 872488965) (lf 819734302656217104) (lf 872488965) (lf 872488965)) (node (lf 15772115115) (lf 1080987063388209236) (lf 15772115115) (lf 15772115115)) (node (lf 9224371956382669815962) (lf 990906273405468720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034785)) (node (node (lf 10537246853) (lf 16912449560) (lf 10537246853) (lf 10537246853)) (node (lf 136901614297257) (lf 107758515421232) (lf 136901614297257) (lf 136901614297257)) (lf 2023655) (lf 3506497)) (node (node (lf 3691192343) (lf 1080956277062533160) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821735768159698950) (lf 666607514862911496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1153054011731837136) (lf 3375481)) (node (node (lf 10551960966120767406094) (lf 12214403126) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 131955422773392) (lf 1062930883168043028) (lf 131955422773392) (lf 131955422773392)) (lf 8389615707) (lf 138551552344136))) (node (node (node (lf 1543577607) (lf 136349106503696) (lf 1543577607) (lf 1543577607)) (node (lf 26941189349415) (lf 882780300131205128) (lf 26941189349415) (lf 26941189349415)) (node (lf 12839492374438441811996) (lf 990895284463304764) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3293443)) (node (node (lf 9346855575561) (lf 85766739230748) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150620029082) (lf 107764488331332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16644964520) (lf 3342667)) (node (node (lf 3959660571) (lf 95663149350958) (lf 3959660571) (lf 3959660571)) (node (lf 12175328513094792527882) (lf 891813890416492552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727597867093) (lf 3441023)) (node (node (lf 2214797329) (lf 1135009369000935482) (lf 2214797329) (lf 2214797329)) (node (lf 1089990970752647314) (lf 7748515297854340235284) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 68727329235005) (lf 1135024766928781398))) (node (node (node (lf 40133852274697) (lf 1008892084880637976) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 936825694683004940) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827035) (lf 1062963873617641552) (lf 1827035) (lf 1827035)) (lf 3473689)) (node (node (lf 7674566190327676371080) (lf 119857237147676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091037) (lf 909834889686761540) (lf 16980091037) (lf 16980091037)) (lf 1639378441399517284) (lf 3440987)) (node (node (lf 33537050976269) (lf 9150666020136072118318) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912858300615) (lf 9002956938666584981512) (lf 114912858300615) (lf 114912858300615)) (lf 8121147447) (lf 1597464)) (node (node (lf 100617059377319) (lf 119860592590926) (lf 100617059377319) (lf 100617059377319)) (node (lf 12618104422856248573974) (lf 882806693175001126) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445872513900345131228) (lf 6862891436130552741904)))) (node (node (node (node (lf 1106053) (lf 9150368766067990708240) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 131956428636256) (lf 11342766217) (lf 11342766217)) (node (lf 121510733439179) (lf 936852081955274800) (lf 121510733439179) (lf 121510733439179)) (lf 2056431)) (node (node (lf 13624369291) (lf 12482723864) (lf 13624369291) (lf 13624369291)) (node (lf 1387172460931489812) (lf 882796792805621798) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1990887) (lf 9003002007648207601732) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 29139004497941) (lf 102265856147496) (lf 29139004497941) (lf 29139004497941)) (node (lf 11953868501719538221060) (lf 945870277333106768) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8855513644349823500462) (lf 3309933)) (node (node (lf 8117414157133615939732) (lf 16107044916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 62128917192777) (lf 9003001976861882023948) (lf 62128917192777) (lf 62128917192777)) (lf 2040055) (lf 107214598209590))) (node (node (node (lf 4630618117) (lf 102264245534736) (lf 4630618117) (lf 4630618117)) (node (lf 1548459) (lf 105013293342740) (lf 1548459) (lf 1548459)) (node (lf 53332555816989) (lf 1098993765584617520) (lf 53332555816989) (lf 53332555816989)) (lf 1056865)) (node (node (lf 5301739535) (lf 131948912214040) (lf 5301739535) (lf 5301739535)) (node (lf 16644513960) (lf 120952655151152) (lf 16644513960) (lf 16644513960)) (lf 16040911015) (lf 3195205)) (node (node (lf 14429642899) (lf 11677368366) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 7748299118475156291592) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7718199347) (lf 3539321)) (node (node (lf 1564833) (lf 123157516910646) (lf 1564833) (lf 1564833)) (node (lf 50033618231379) (lf 882806691967041556) (lf 50033618231379) (lf 50033618231379)) (lf 16980599019) (lf 14631329882))) (node (node (node (lf 9597689991) (lf 1116971880478834704) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 990866691188293640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103322218653) (lf 936856486981271620) (lf 139103322218653) (lf 139103322218653)) (lf 3293453)) (node (node (lf 44531361882121) (lf 1080949679992504348) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124085) (lf 120958627864668) (lf 4094124085) (lf 4094124085)) (lf 16040960235) (lf 3244369)) (node (node (lf 10537361547) (lf 117659421818926) (lf 10537361547) (lf 10537361547)) (node (lf 129207314768011) (lf 990893082218823688) (lf 129207314768011) (lf 129207314768011)) (lf 112434676557187077582389332) (lf 878297594512916496)) (node (node (lf 6509830161) (lf 14630469704) (lf 6509830161) (lf 6509830161)) (node (lf 51132995624981) (lf 9002902902068126203924) (lf 51132995624981) (lf 51132995624981)) (lf 114852675792889672121417788) (lf 783705503086870544))) (node (node (node (lf 92918464454791) (lf 11274616856) (lf 92918464454791) (lf 92918464454791)) (node (lf 133603213631667) (lf 1098983321835044876) (lf 133603213631667) (lf 133603213631667)) (node (lf 12987084341976450695248) (lf 1062970470687408220) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3440925)) (node (node (lf 936836693155217544) (lf 138548935098396) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1564847) (lf 945863680263340100) (lf 1564847) (lf 1564847)) (lf 16980484331) (lf 3277149)) (node (node (lf 85835946946058649289785356) (lf 102259413696564) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 114912858267791) (lf 6936642381429482881036) (lf 114912858267791) (lf 114912858267791)) (lf 16712130775) (lf 123158389325848)) (node (node (lf 127005875314855) (lf 138552290541646) (lf 127005875314855) (lf 127005875314855)) (node (lf 16577650887) (lf 1098979475289178150) (lf 16577650887) (lf 16577650887)) (lf 9335178535360133824700) (lf 9150287701274697891856)))) (node (node (node (node (lf 1138823) (lf 79169669464080) (lf 1138823) (lf 1138823)) (node (lf 12416524425) (lf 138554572243056) (lf 12416524425) (lf 12416524425)) (node (lf 138003407855819) (lf 891820483057057840) (lf 138003407855819) (lf 138003407855819)) (lf 1958111)) (node (node (lf 1206980094371930122) (lf 138546787188760) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1396180759362289686) (lf 882810541734133802) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1990851) (lf 8117513257211776352326) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 83418980840616371454885892) (lf 113260972589096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1614018) (lf 1062964968028889170) (lf 1614018) (lf 1614018)) (lf 13577380161132323012656) (lf 3457393)) (node (node (lf 270359) (lf 1008919572671742004) (lf 270359) (lf 270359)) (node (lf 12396716473473078771784) (lf 9002776801278559600660) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17249018101) (lf 13087752250))) (node (node (node (lf 1122437) (lf 79170474934288) (lf 1122437) (lf 1122437)) (node (lf 15906349227) (lf 134153237332063) (lf 15906349227) (lf 15906349227)) (node (lf 68725987057749) (lf 846777896961278002) (lf 68725987057749) (lf 68725987057749)) (lf 17249018097)) (node (node (lf 11745239183) (lf 783712100559470620) (lf 11745239183) (lf 11745239183)) (node (lf 11585104750433446281258) (lf 846774592856358962) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 16712081639) (lf 3162439)) (node (node (lf 963870385950048390) (lf 1135002771930906670) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453701) (lf 101164196954120) (lf 44535120453701) (lf 44535120453701)) (lf 16443662515) (lf 3391869)) (node (node (lf 1826971) (lf 8265123229802647207990) (lf 1826971) (lf 1826971)) (node (lf 102158438020456222074355730) (lf 1062950677062189076) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846315707) (lf 16913031292))) (node (node (node (lf 11208351879) (lf 8855446040869469945872) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 747674510333100044) (lf 62125695688745) (lf 62125695688745)) (node (lf 138553297944732) (lf 1098986073566904388) (lf 138553297944732) (lf 138553297944732)) (lf 3457297)) (node (node (lf 82209907429036952849072136) (lf 102265050841116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 68723570860085) (lf 134152767570015) (lf 68723570860085) (lf 68723570860085)) (lf 16040943819) (lf 3227987)) (node (node (lf 14698111123) (lf 136351119769646) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 7305757404690416893960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028083) (lf 963877532305375248)) (node (node (lf 15100813457) (lf 16912449608) (lf 15100813457) (lf 15100813457)) (node (lf 64327672045637) (lf 9002947938064399990804) (lf 64327672045637) (lf 64327672045637)) (lf 139105067049149) (lf 79170474541072))) (node (node (node (lf 92368171745412) (lf 95661001654296) (lf 92368171745412) (lf 92368171745412)) (node (lf 133053390700723) (lf 105015709696020) (lf 133053390700723) (lf 133053390700723)) (node (lf 15101305041) (lf 7674728343549600366652) (lf 15101305041) (lf 15101305041)) (lf 3440927)) (node (node (lf 5570207763) (lf 1116978477548601372) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253529661472) (lf 1098986074036666436) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 7584211023) (lf 3408225)) (node (node (lf 86322065875085) (lf 1135009369000722484) (lf 86322065875085) (lf 86322065875085)) (node (lf 8781650092566125297862) (lf 846753699786522636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781975) (lf 13087506460)) (node (node (lf 1035927981531660455) (lf 16107044948) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16711950551) (lf 101167015542832) (lf 16711950551) (lf 16711950551)) (lf 1056863) (lf 756683907067609104)))) (node (node (node (node (lf 1597579) (lf 1080943082922737680) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 981902372551442516) (lf 12550791339) (lf 12550791339)) (node (lf 9224371956933029675210) (lf 1098986069003108400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067569)) (node (node (lf 9731940491) (lf 14630469656) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925158) (lf 12819300400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 9002947967751213940810) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 10000416900) (lf 123156577386536) (lf 10000416900) (lf 10000416900)) (node (lf 47834058006599) (lf 1099008064269221996) (lf 47834058006599) (lf 47834058006599)) (lf 17248952557) (lf 3277173)) (node (node (lf 778267) (lf 138546787287092) (lf 778267) (lf 778267)) (node (lf 132505178595473) (lf 909808493555744788) (lf 132505178595473) (lf 132505178595473)) (lf 2105593) (lf 13086916680))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (node (lf 1941645) (lf 747672311309844488) (lf 1941645) (lf 1941645)) (node (lf 12839492374438441861204) (lf 891816092660973628) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3162371)) (node (node (lf 11745222791) (lf 783712102706954268) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 990889780932476978) (lf 102816351084699) (lf 102816351084699)) (lf 16644964582) (lf 3162443)) (node (node (lf 1261021641035644936) (lf 9297978763947629002798) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1477224663142154248) (lf 936823494652854280) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16846315699) (lf 3539325)) (node (node (lf 2214830105) (lf 123157785346106) (lf 2214830105) (lf 2214830105)) (node (lf 133605361344659) (lf 7674692292762348781588) (lf 133605361344659) (lf 133605361344659)) (lf 9298289549712696230074) (lf 123158389325908))) (node (node (node (lf 13356032135) (lf 783712100156669976) (lf 13356032135) (lf 13356032135)) (node (lf 3288670225) (lf 882810539720867852) (lf 3288670225) (lf 3288670225)) (node (lf 778331) (lf 1062958376059502662) (lf 778331) (lf 778331)) (lf 3326229)) (node (node (lf 114908697043081) (lf 85767544700956) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 936852082962071612) (lf 8389107741) (lf 8389107741)) (lf 15772246187) (lf 3408215)) (node (node (lf 1286173) (lf 1116988373153251374) (lf 1286173) (lf 1286173)) (node (lf 61028197556295) (lf 8117450172732132589576) (lf 61028197556295) (lf 61028197556295)) (lf 16913441010) (lf 1135014318145765392)) (node (node (lf 1384581) (lf 1008926169741606984) (lf 1384581) (lf 1384581)) (node (lf 12544308438262509879364) (lf 9003074038853966594068) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224522429) (lf 1116971880478343184))) (node (node (node (lf 5033271307) (lf 1116988373152940056) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 909808494965243924) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101206689) (lf 8117459208518689669180) (lf 15101206689) (lf 15101206689)) (lf 3162411)) (node (node (lf 12013707411) (lf 783718698971414568) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 945864779774967878) (lf 614467) (lf 614467)) (lf 16175194343) (lf 3514795)) (node (node (lf 88521223348365) (lf 119852807815220) (lf 88521223348365) (lf 88521223348365)) (node (lf 8781650092016033906830) (lf 846777894411141132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1693423836756623476) (lf 878304193596047406)) (node (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (node (lf 2031830) (lf 108863999754288) (lf 2031830) (lf 2031830)) (lf 974959) (lf 8855193839290336739344))))) (node (node (node (node (node (lf 90119) (lf 783705505637187600) (lf 90119) (lf 90119)) (node (lf 1384615) (lf 131956025983066) (lf 1384615) (lf 1384615)) (node (lf 67626206978123) (lf 129754720993328) (lf 67626206978123) (lf 67626206978123)) (lf 2105583)) (node (node (lf 11476787339) (lf 123151745187864) (lf 11476787339) (lf 11476787339)) (node (lf 1387172460931489842) (lf 1098983322371915796) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 942187) (lf 9002947964452679057476) (lf 942187) (lf 942187)) (lf 3326259)) (node (node (lf 14161240211) (lf 92364614303784) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 945866978798223434) (lf 1728707) (lf 1728707)) (lf 16040911055) (lf 3195245)) (node (node (lf 121508719730837) (lf 688180) (lf 121508719730837) (lf 121508719730837)) (node (lf 62128917192783) (lf 1098979473544347660) (lf 62128917192783) (lf 62128917192783)) (lf 206716776947828) (lf 1135014320159031342))) (node (node (node (lf 1409359877) (lf 8855256889685120040976) (lf 1409359877) (lf 1409359877)) (node (lf 15771984011) (lf 1135039055815114836) (lf 15771984011) (lf 15771984011)) (node (lf 1810525) (lf 1062963868517138480) (lf 1810525) (lf 1810525)) (lf 1056889)) (node (node (lf 702640716170477700) (lf 113255335444504) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416630952) (lf 114355585286192) (lf 12416630952) (lf 12416630952)) (lf 1892551) (lf 3522881)) (node (node (lf 5838675991) (lf 9298167911833444024360) (lf 5838675991) (lf 5838675991)) (node (lf 127008023109831) (lf 828743704423596040) (lf 127008023109831) (lf 127008023109831)) (lf 1990771) (lf 3424633)) (node (node (lf 1319067) (lf 12214501430) (lf 1319067) (lf 1319067)) (node (lf 1080987069898670224) (lf 1098959680723877908) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8389615675) (lf 13826023502))) (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 891787499385962504) (lf 26941189349391) (lf 26941189349391)) (node (lf 139103322218715) (lf 1062952878501363772) (lf 139103322218715) (lf 139103322218715)) (lf 3318163)) (node (node (lf 26939175854093) (lf 10469408796) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224227824150619963546) (lf 108863999959110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742795) (lf 3359055)) (node (node (lf 6107144219) (lf 1116988373153153070) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519691862294538) (lf 909828288926007304) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727597867061) (lf 3506559)) (node (node (lf 270361) (lf 13825065032) (lf 270361) (lf 270361)) (node (lf 8929206034056095482002) (lf 8117450179329202356244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68726792364093) (lf 1008926176385433690))) (node (node (node (lf 40134926016521) (lf 1080949679992307736) (lf 40134926016521) (lf 40134926016521)) (node (lf 30240126951443) (lf 945832893937762316) (lf 30240126951443) (lf 30240126951443)) (node (lf 1827031) (lf 1098992670636671056) (lf 1827031) (lf 1827031)) (lf 3490073)) (node (node (lf 936828446616682632) (lf 123155772080156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138551150198940) (lf 909834883244310596) (lf 138551150198940) (lf 138551150198940)) (lf 1639378441600868452) (lf 3490139)) (node (node (lf 51129237020685) (lf 9298276001523035996206) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405666967755) (lf 9003001974662858768392) (lf 131405666967755) (lf 131405666967755)) (lf 7986667575) (lf 13086916632)) (node (node (lf 96218610196615) (lf 123159127523406) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430134471) (lf 909828290939273254) (lf 14430134471) (lf 14430134471)) (lf 9445872513900345131196) (lf 85771570872336)))) (node (node (node (node (lf 1138821) (lf 9297942718657935556624) (lf 1138821) (lf 1138821)) (node (lf 12416524425) (lf 136354475212896) (lf 12416524425) (lf 12416524425)) (node (lf 138003542139091) (lf 990895278289027120) (lf 138003542139091) (lf 138003542139091)) (lf 2056383)) (node (node (lf 13624500363) (lf 589848) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1098969576328912934) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 7748542346939895201862) (lf 1892547) (lf 1892547)) (lf 3408183)) (node (node (lf 46731190542357) (lf 11274879016) (lf 46731190542357) (lf 46731190542357)) (node (lf 11953940559313576148996) (lf 990906273606893648) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1974385) (lf 3342701)) (node (node (lf 8117414157133615939724) (lf 16643981364) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 53331750363153) (lf 6936723450620822208532) (lf 53331750363153) (lf 53331750363153)) (lf 16712130745) (lf 1008913531129298998))) (node (node (node (lf 4630683653) (lf 9150422809263519252496) (lf 4630683653) (lf 4630683653)) (node (lf 1400973) (lf 107764958093380) (lf 1400973) (lf 1400973)) (node (lf 68725718605909) (lf 1062970465587003440) (lf 68725718605909) (lf 68725718605909)) (lf 17249050873)) (node (node (lf 5301985295) (lf 6420223628153316507676) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 129749620613168) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 3227973)) (node (node (lf 12282159239) (lf 95663149187118) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 8117233999950018412552) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577896691) (lf 3187075)) (node (node (lf 1269911) (lf 131953610063926) (lf 1269911) (lf 1269911)) (node (lf 102158438020456222141603906) (lf 936849887495585812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599003) (lf 15033983072))) (node (node (node (lf 10134560903) (lf 1134986279256752144) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 1062924286098661384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138553499295962) (lf 945863686236028996) (lf 138553499295962) (lf 138553499295962)) (lf 3326221)) (node (node (lf 44533509398541) (lf 1134992876326256668) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094124061) (lf 129755191378028) (lf 4094124061) (lf 4094124061)) (lf 16846266603) (lf 3342673)) (node (node (lf 12550643867) (lf 119858445107246) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173398212802) (lf 1062950676256882696) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 112434676557187077582389300) (lf 107212047810576)) (node (node (lf 794657) (lf 15033172040) (lf 794657) (lf 794657)) (node (lf 64327135158341) (lf 7748542319452104507412) (lf 64327135158341) (lf 64327135158341)) (lf 139105067245805) (lf 79168327057424))) (node (node (node (lf 92918464454789) (lf 92364614205464) (lf 92918464454789) (lf 92918464454789)) (node (lf 133602945163411) (lf 1098955282677751820) (lf 133602945163411) (lf 133602945163411)) (node (lf 12987084341976450695200) (lf 1098999267706437724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 1204243) (lf 927827290783072284) (lf 1204243) (lf 1204243)) (node (lf 175925887369248) (lf 990899676537126980) (lf 175925887369248) (lf 175925887369248)) (lf 16980517101) (lf 3293533)) (node (node (lf 85837127663781805736280084) (lf 12482723892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131405532717255) (lf 9002677717688710758412) (lf 131405532717255) (lf 131405532717255)) (lf 16712130743) (lf 138551552344088)) (node (node (lf 100617059360903) (lf 14362001492) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036119) (lf 101166478655530) (lf 14430036119) (lf 14430036119)) (lf 9445872510601273245884) (lf 9297861653864642740240)))) (node (node (node (node (lf 1204359) (lf 9664102416) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (node (lf 120410684874907) (lf 936856480001851440) (lf 120410684874907) (lf 120410684874907)) (lf 1958079)) (node (node (lf 1206980094170578948) (lf 13825064984) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1396180759362191382) (lf 936842187357421610) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 133056612319426) (lf 8707809067571555745862) (lf 133056612319426) (lf 133056612319426)) (lf 3391803)) (node (node (lf 85771907383428) (lf 11274977320) (lf 85771907383428) (lf 85771907383428)) (node (lf 13222035588) (lf 1098993765584724050) (lf 13222035588) (lf 13222035588)) (lf 16175194349) (lf 3482023)) (node (node (lf 778273) (lf 1080977167783411764) (lf 778273) (lf 778273)) (node (lf 12396644407632502259728) (lf 101165002260500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2040053) (lf 1008913531397734458))) (node (node (node (lf 13221568645) (lf 1134986279256653840) (lf 13221568645) (lf 13221568645)) (node (lf 15906201741) (lf 860264503768612872) (lf 15906201741) (lf 15906201741)) (node (lf 53332555767837) (lf 936849889508851762) (lf 53332555767837) (lf 53332555767837)) (lf 17249018081)) (node (node (lf 13892722831) (lf 6862972507520915324956) (lf 13892722831) (lf 13892722831)) (node (lf 11585104750433446281242) (lf 882810542271004722) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16175128745) (lf 3211591)) (node (node (lf 10330320810210796666888) (lf 100067235512366) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 40136939708425) (lf 846751500763267080) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275) (lf 3416479)) (node (node (lf 1237135) (lf 1135009369000837178) (lf 1237135) (lf 1237135)) (node (lf 133605361377491) (lf 1098979474081218580) (lf 133605361377491) (lf 133605361377491)) (lf 16846250203) (lf 113262784577614))) (node (node (node (lf 13355835527) (lf 9150666003643397701648) (lf 13355835527) (lf 13355835527)) (node (lf 3288719377) (lf 76972189679628) (lf 3288719377) (lf 3288719377)) (node (lf 138553499295900) (lf 936857586492899398) (lf 138553499295900) (lf 138553499295900)) (lf 3490065)) (node (node (lf 79724190736521) (lf 8855274910680699322396) (lf 79724190736521) (lf 79724190736521)) (node (lf 68723570860061) (lf 882810542942093372) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 3277139)) (node (node (lf 12550627467) (lf 138550143057966) (lf 12550627467) (lf 12550627467)) (node (lf 1695823) (lf 7674692286165279014920) (lf 1695823) (lf 1695823)) (lf 138555110105330) (lf 981891930814890000)) (node (node (lf 319523) (lf 117653516222536) (lf 319523) (lf 319523)) (node (lf 51132995510293) (lf 8117513229723985657876) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719085) (lf 981863889643962384))) (node (node (node (lf 92368641532038) (lf 11677319192) (lf 92368641532038) (lf 92368641532038)) (node (lf 133053122240658) (lf 882810540257738772) (lf 133053122240658) (lf 133053122240658)) (node (lf 17248821469) (lf 8117450201319434911804) (lf 17248821469) (lf 17248821469)) (lf 3490079)) (node (node (lf 5570453523) (lf 1134992876326518812) (lf 5570453523) (lf 5570453523)) (node (lf 175930450772000) (lf 1098986069003329604) (lf 175930450772000) (lf 175930450772000)) (lf 7584210991) (lf 3440993)) (node (node (lf 103914386186389) (lf 589876) (lf 103914386186389) (lf 103914386186389)) (node (lf 8191291231262545068174) (lf 882782497342357516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577781943) (lf 107212853379100)) (node (node (lf 1035923583082487942) (lf 16643981396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16644833494) (lf 936846584397054000) (lf 16644833494) (lf 16644833494)) (lf 1007735) (lf 92368640737296)))) (node (node (node (node (lf 1597587) (lf 1134986279256490000) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 1008923970718318676) (lf 11745452171) (lf 11745452171)) (node (lf 8191345281055680184474) (lf 936857579513495600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067553)) (node (node (lf 86321394720901) (lf 15033171992) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925142) (lf 12348809264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 9003002010946742485066) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 85771907383428) (lf 131952670539816) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821735768226848834) (lf 1099008059235991647) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175177937) (lf 3309941)) (node (node (lf 188431) (lf 1080987063388209204) (lf 188431) (lf 188431)) (node (lf 132506252353681) (lf 936830091722620948) (lf 132506252353681) (lf 132506252353681)) (lf 17249018041) (lf 117660831105096))) (node (node (node (lf 1220741) (lf 119856431841296) (lf 1220741) (lf 1220741)) (node (lf 15906349197) (lf 74773166424072) (lf 15906349197) (lf 15906349197)) (node (lf 12839366271999406669852) (lf 909830491170488380) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3187075)) (node (node (lf 13892706439) (lf 8855220867485170778140) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 105015978426428) (lf 138001260109995) (lf 138001260109995)) (lf 136355549855912) (lf 3195211)) (node (node (lf 1261025489527685128) (lf 8855274920576303972398) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1663051) (lf 828760197098258440) (lf 1663051) (lf 1663051)) (lf 16309182643) (lf 3359103)) (node (node (lf 2214830097) (lf 131953878499386) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113218) (lf 8707709960891962720276) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2072701) (lf 138551552344148))) (node (node (node (lf 7305658333200028598407) (lf 85766739034136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703081) (lf 882782499154460684) (lf 7583703081) (lf 7583703081)) (node (lf 778327) (lf 1098987173078532166) (lf 778327) (lf 778327)) (lf 3375385)) (node (node (lf 114909770817677) (lf 113260167282716) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685107357) (lf 945860937725395004) (lf 12685107357) (lf 12685107357)) (lf 1941613) (lf 3424599)) (node (node (lf 15944730714125) (lf 9298140893534214635566) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435743043599) (lf 9002893888271801679880) (lf 43435743043599) (lf 43435743043599)) (lf 16913465589) (lf 107212852920344)) (node (node (lf 1376388) (lf 1117012562409111624) (lf 1376388) (lf 1376388)) (node (lf 1761367) (lf 828755801064947750) (lf 1761367) (lf 1761367)) (lf 139104664527069) (lf 1134986279256260624))) (node (node (node (lf 5033517067) (lf 1135002771930857496) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 936830092729516052) (lf 64325524299827) (lf 64325524299827)) (node (lf 9445746397716005126304) (lf 8117504244514963456060) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195179)) (node (node (lf 14161191059) (lf 95668786282536) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 990900776048754758) (lf 680003) (lf 680003)) (lf 16175194319) (lf 3539297)) (node (node (lf 103914654638229) (lf 123151745351732) (lf 103914654638229) (lf 103914654638229)) (node (lf 1712209) (lf 882806691430170636) (lf 1712209) (lf 1712209)) (lf 1693423836756623476) (lf 13087653934)) (node (node (lf 1333091880732508168) (lf 131955757547606) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16644833494) (lf 111063023042608) (lf 16644833494) (lf 16644833494)) (lf 974943) (lf 783705503489703952))))) (node (node (node (node (node (lf 155659) (lf 8264925050528321617936) (lf 155659) (lf 155659)) (node (lf 101716168335497) (lf 136354072559706) (lf 101716168335497) (lf 101716168335497)) (node (lf 104576584825608357357961242) (lf 134152767569968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105535)) (node (node (lf 13624270987) (lf 131948911951896) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950764785684) (lf 1098959680724262932) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 106994141370981130044981282) (lf 8117513256112264724548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 14161436819) (lf 1134999473396023336) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 990902975072010314) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 3244397)) (node (node (lf 6936696433977169445004) (lf 14362001460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 53331750412305) (lf 7674692288364302270476) (lf 53331750412305) (lf 53331750412305)) (lf 16712130805) (lf 1597492))) (node (node (node (lf 4630585349) (lf 9150404794865009737744) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 9298239996915272777818) (lf 102816082649227) (lf 102816082649227)) (node (lf 53332555817045) (lf 1098992666072973360) (lf 53332555817045) (lf 53332555817045)) (lf 8657969249)) (node (node (lf 1171471) (lf 119852807913496) (lf 1171471) (lf 1171471)) (node (lf 16644513974) (lf 115461539381296) (lf 16644513974) (lf 16644513974)) (lf 1892519) (lf 3547567)) (node (node (lf 5838921751) (lf 819750793317351470) (lf 5838921751) (lf 5838921751)) (node (lf 118211393151111) (lf 6936642379230459625480) (lf 118211393151111) (lf 118211393151111)) (lf 7852679251) (lf 3449251)) (node (node (lf 1319063) (lf 117659958689846) (lf 1319063) (lf 1319063)) (node (lf 131956429430928) (lf 828760197903564820) (lf 131956429430928) (lf 131956429430928)) (lf 8255135803) (lf 1597524))) (node (node (node (lf 4764803079) (lf 981863889644453904) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 909801897895477256) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709890977949) (lf 1098981675520393276) (lf 123709890977949) (lf 123709890977949)) (lf 3326217)) (node (node (lf 26939175854089) (lf 85767544537116) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227823600260169882) (lf 114362028589136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315742763) (lf 3490127)) (node (node (lf 6107389979) (lf 113261375242286) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 936849886690279432) (lf 129207314800843) (lf 129207314800843)) (lf 66528305913909) (lf 3539327)) (node (node (lf 6509830169) (lf 688200) (lf 6509830169) (lf 6509830169)) (node (lf 51132995625029) (lf 9002893894868871446548) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658419772) (lf 1135026965952036954))) (node (node (node (lf 40134926082057) (lf 783718697226534936) (lf 40134926082057) (lf 40134926082057)) (node (lf 92487031301390908245950482) (lf 990868890211549196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827023) (lf 990907379091210322) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 936836693155233932) (lf 131951865233436) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1564859) (lf 936856481008582724) (lf 1564859) (lf 1564859)) (lf 139104396091627) (lf 3178845)) (node (node (lf 51131384569877) (lf 12214255668) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912858300559) (lf 666609713886167052) (lf 114912858300559) (lf 114912858300559)) (lf 16712130803) (lf 117660831105048)) (node (node (lf 127005338443943) (lf 131955220676686) (lf 127005338443943) (lf 127005338443943)) (node (lf 16577650899) (lf 990893084232089638) (lf 16577650899) (lf 16577650899)) (lf 9445872513900345000124) (lf 702640712344371216)))) (node (node (node (node (lf 1204357) (lf 819734300642934800) (lf 1204357) (lf 1204357)) (node (lf 1515689) (lf 138553498501216) (lf 1515689) (lf 1515689)) (node (lf 138003542139083) (lf 1062952873400696880) (lf 138003542139083) (lf 138003542139083)) (lf 2023663)) (node (node (lf 1155085) (lf 5637734424) (lf 1155085) (lf 1155085)) (node (lf 1396146124410372118) (lf 93464864096298) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1990891) (lf 9002920943954426413126) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 46732801155093) (lf 92364614467624) (lf 46732801155093) (lf 46732801155093)) (node (lf 97926681115941660810297348) (lf 1062963868517261392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129722499121) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 16912449588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 62127843385361) (lf 9002758786880050085908) (lf 62127843385361) (lf 62127843385361)) (lf 16712130745) (lf 1135014320695902262))) (node (node (node (lf 9463472261) (lf 9297996761853464100880) (lf 9463472261) (lf 9463472261)) (node (lf 1941675) (lf 115461539487826) (lf 1941675) (lf 1941675)) (node (lf 51133398294557) (lf 1098999263142838320) (lf 51133398294557) (lf 51133398294557)) (lf 17249050865)) (node (node (lf 9731956875) (lf 92369446043676) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 134148203995184) (lf 33539064487979) (lf 33539064487979)) (lf 16577781927) (lf 3260741)) (node (node (lf 14429642887) (lf 1008901980485484590) (lf 14429642887) (lf 14429642887)) (node (lf 1035941177349128326) (lf 9002677715489687502856) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846332147) (lf 3219847)) (node (node (lf 1269903) (lf 136351656640566) (lf 1269903) (lf 1269903)) (node (lf 102157552558725185994768402) (lf 945857086750343188) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980598971) (lf 16107724912))) (node (node (node (lf 11208302727) (lf 9298122862643030704144) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1098953083654496264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123160135155868) (lf 990899682509815876) (lf 123160135155868) (lf 123160135155868)) (lf 3375377)) (node (node (lf 44533509398537) (lf 100066027552796) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107771) (lf 129754720993375) (lf 8389107771) (lf 8389107771)) (lf 15906726091) (lf 3162451)) (node (node (lf 14698127515) (lf 123156980039726) (lf 14698127515) (lf 14698127515)) (node (lf 1053955576127045770) (lf 1098979473275912200) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 112434528969722038816768052) (lf 13087408144)) (node (node (lf 10805813393) (lf 16107044936) (lf 10805813393) (lf 10805813393)) (node (lf 46734814781461) (lf 9002920916466635718676) (lf 46734814781461) (lf 46734814781461)) (lf 139105067245789) (lf 837748699420622864))) (node (node (node (lf 756683911430455428) (lf 1008898681950502936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213598867) (lf 747678908379611156) (lf 133603213598867) (lf 133603213598867)) (node (lf 106390194929471084095471648) (lf 1099008063799459948) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522845)) (node (node (lf 1543675923) (lf 1008892084881096732) (lf 1543675923) (lf 1543675923)) (node (lf 175930450870320) (lf 1062957277017636932) (lf 175930450870320) (lf 175930450870320)) (lf 138554573168874) (lf 3342685)) (node (node (lf 85837127663781805736280076) (lf 102260219002932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113813078204559) (lf 828753600296828940) (lf 113813078204559) (lf 113813078204559)) (lf 16577880279) (lf 878297595318222876)) (node (node (lf 127005875364007) (lf 14630469716) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804116164807) (lf 936842186350526506) (lf 135804116164807) (lf 135804116164807)) (lf 1056891) (lf 6420223621556246741008)))) (node (node (node (node (lf 1597575) (lf 79170474770448) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 981897974504915022) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003407855771) (lf 945863679390810160) (lf 138003407855771) (lf 138003407855771)) (lf 9445859000902036996286)) (node (node (lf 1206980094371930116) (lf 688152) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 101717107859607) (lf 945860936517435434) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852630117) (lf 9002956972751445442630) (lf 7852630117) (lf 7852630117)) (lf 3506491)) (node (node (lf 85771907383428) (lf 117659019165736) (lf 85771907383428) (lf 85771907383428)) (node (lf 13222035588) (lf 1062970465587028060) (lf 13222035588) (lf 13222035588)) (lf 132507192107217) (lf 3506545)) (node (node (lf 221207) (lf 123151745450036) (lf 221207) (lf 221207)) (node (lf 132506252353743) (lf 846758097833033748) (lf 132506252353743) (lf 132506252353743)) (lf 16712114361) (lf 1135014320964337722))) (node (node (node (lf 10000375941) (lf 113259361976336) (lf 10000375941) (lf 10000375941)) (node (lf 1548429) (lf 630578720997998600) (lf 1548429) (lf 1548429)) (node (lf 68725987057693) (lf 1098979476094484530) (lf 68725987057693) (lf 68725987057693)) (lf 17248952545)) (node (node (lf 11745222795) (lf 783712101901647900) (lf 11745222795) (lf 11745222795)) (node (lf 11585104750433446215706) (lf 882803389875388466) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16711999657) (lf 3227975)) (node (node (lf 10330320810210796666888) (lf 819750795330633774) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 44535120453641) (lf 882780298319101960) (lf 44535120453641) (lf 44535120453641)) (lf 16577880243) (lf 3441021)) (node (node (lf 1564815) (lf 12482936890) (lf 1564815) (lf 1564815)) (node (lf 120410953375891) (lf 7231970434992514236436) (lf 120410953375891) (lf 120410953375891)) (lf 16846250171) (lf 1135020368882270286))) (node (node (node (lf 11208417415) (lf 9298239956233342550032) (lf 11208417415) (lf 11208417415)) (node (lf 7583703087) (lf 105015709630476) (lf 7583703087) (lf 7583703087)) (node (lf 1826911) (lf 945864785747656774) (lf 1826911) (lf 1826911)) (lf 3522833)) (node (node (lf 114908697059469) (lf 9297996768450533867548) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074909) (lf 882808887433527356) (lf 4094074909) (lf 4094074909)) (lf 16846250187) (lf 3490133)) (node (node (lf 14698111115) (lf 9150512897748741242926) (lf 14698111115) (lf 14698111115)) (node (lf 44535523139655) (lf 8117414143935113560072) (lf 44535523139655) (lf 44535523139655)) (lf 138555110105330) (lf 1008913528579162128)) (node (node (lf 352291) (lf 119852807913544) (lf 352291) (lf 352291)) (node (lf 64327672045589) (lf 9002956945263654748180) (lf 64327672045589) (lf 64327672045589)) (lf 141304224719069) (lf 1008885487810838544))) (node (node (node (lf 92368641532036) (lf 95663149137944) (lf 92368641532036) (lf 92368641532036)) (node (lf 133053390676114) (lf 882786897200971796) (lf 133053390676114) (lf 133053390676114)) (node (lf 15101304993) (lf 7674737350748855124028) (lf 15101304993) (lf 15101304993)) (lf 3211559)) (node (node (lf 10134659219) (lf 783718697629237288) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 909835982755938374) (lf 565315) (lf 565315)) (lf 7449731119) (lf 3473761)) (node (node (lf 121506572230805) (lf 113254932742196) (lf 121506572230805) (lf 121506572230805)) (node (lf 8781650092566125297806) (lf 936825693676109836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577650871) (lf 1008913529384468508)) (node (node (lf 1035927981128999046) (lf 16912449620) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1835222) (lf 103366441533488) (lf 1835222) (lf 1835222)) (lf 1007727) (lf 756683907872915472)))) (node (node (node (node (lf 873778601320824964) (lf 6863008529720864587792) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15772016811) (lf 1008926169741606996) (lf 15772016811) (lf 15772016811)) (node (lf 9224371956933029675162) (lf 936859778536783920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056893)) (node (node (lf 9731940485) (lf 16107044888) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651826838) (lf 103360468844592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 9003002015344788996178) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 10470203524) (lf 136350717116456) (lf 10470203524) (lf 10470203524)) (node (lf 98530627489893313900199942) (lf 828739306377019400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 141303419347153) (lf 3342709)) (node (node (lf 778263) (lf 1135039055815114804) (lf 778263) (lf 778263)) (node (lf 131956429430990) (lf 945837291111579668) (lf 131956429430990) (lf 131956429430990)) (lf 2039993) (lf 119859854393416))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (node (lf 129754989936780) (lf 105015709597704) (lf 129754989936780) (lf 129754989936780)) (node (lf 105181121531399715726983196) (lf 936852088934760508) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3219847)) (node (node (lf 13892968591) (lf 9150368772665060474908) (lf 13892968591) (lf 13892968591)) (node (lf 7010609527555859234970) (lf 103366441820220) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16108011688) (lf 3244363)) (node (node (lf 1261025489527668744) (lf 9297996778346138517550) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12175328519692063694914) (lf 846777894142705672) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 9224480056519836713138) (lf 3383707)) (node (node (lf 270365) (lf 136351925076026) (lf 270365) (lf 270365)) (node (lf 981902380672499858) (lf 7305793440084505690132) (lf 981902380672499858) (lf 981902380672499858)) (lf 68727329366109) (lf 981902379597906006))) (node (node (node (lf 1122313) (lf 10469212184) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 891789698409218060) (lf 7583703057) (lf 7583703057)) (node (lf 778319) (lf 936859785516154954) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 114909770817673) (lf 10469670940) (lf 114909770817673) (lf 114909770817673)) (node (lf 16980091067) (lf 891820491177246788) (lf 16980091067) (lf 16980091067)) (lf 1639371844329750628) (lf 3490135)) (node (node (lf 51129237069837) (lf 8855446057362144362542) (lf 51129237069837) (lf 51129237069837)) (node (lf 100949364644900102929465358) (lf 7748524298456525225992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023543) (lf 107214061027352)) (node (node (lf 1368103) (lf 13825114190) (lf 1368103) (lf 1368103)) (node (lf 12617996332616565440534) (lf 101166210220070) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 139104664527037) (lf 702640710196887568))) (node (node (node (lf 9597722763) (lf 4832264216) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 945837291984273428) (lf 64324987412501) (lf 64324987412501)) (node (lf 843877) (lf 7748524331441874059332) (lf 843877) (lf 843877)) (lf 3309867)) (node (node (lf 12013723795) (lf 783718699776720936) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 1062958370959122502) (lf 1614019) (lf 1614019)) (lf 16175194287) (lf 3228003)) (node (node (lf 121506840682645) (lf 131948912115764) (lf 121506840682645) (lf 121506840682645)) (node (lf 53331750412361) (lf 891813890684928012) (lf 53331750412361) (lf 53331750412361)) (lf 1693423836756623476) (lf 107214061338670)) (node (node (lf 162730942472200) (lf 136353804124246) (lf 162730942472200) (lf 162730942472200)) (node (lf 2031840) (lf 114361557975088) (lf 2031840) (lf 2031840)) (lf 14093889000144529899614) (lf 6715398548333900709904))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855220860888101011472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 138553095848026) (lf 12416524455) (lf 12416524455)) (node (lf 104576584825608357357895706) (lf 882808885621522480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056439)) (node (node (lf 11476885643) (lf 12214255640) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460461703188) (lf 105015709843494) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1925351) (lf 9002956971651933814852) (lf 1925351) (lf 1925351)) (lf 3424565)) (node (node (lf 1220629) (lf 8264961092519480180776) (lf 1220629) (lf 1220629)) (node (lf 11953940565910847266882) (lf 1062960569982378058) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16040714415) (lf 3260781)) (node (node (lf 8117288054694580748428) (lf 15033172020) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62127843434513) (lf 7748524300655548481548) (lf 62127843434513) (lf 62127843434513)) (lf 16712130805) (lf 13087719478))) (node (node (node (lf 1409392645) (lf 9297978747454954586128) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422538) (lf 105012488036360) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 68725987057755) (lf 990907372917112880) (lf 68725987057755) (lf 68725987057755)) (lf 1056881)) (node (node (lf 3154255887) (lf 123151745450008) (lf 3154255887) (lf 3154255887)) (node (lf 136351858475176) (lf 115455096930352) (lf 136351858475176) (lf 136351858475176)) (lf 16040911047) (lf 3178821)) (node (node (lf 12282159251) (lf 837765192095268910) (lf 12282159251) (lf 12282159251)) (node (lf 127007486173319) (lf 7231790284410349322248) (lf 127007486173319) (lf 127007486173319)) (lf 7852679219) (lf 3506553)) (node (node (lf 1319055) (lf 119858981978166) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 846777894948012052) (lf 1728595) (lf 1728595)) (lf 16980599027) (lf 14362894422))) (node (node (node (lf 4765048839) (lf 1080943082922999824) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 945830694914506760) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 139103053766813) (lf 891820490707484740) (lf 139103053766813) (lf 139103053766813)) (lf 3178765)) (node (node (lf 26939175837705) (lf 1008892084880834588) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548349) (lf 120959098355804) (lf 1548349) (lf 1548349)) (lf 7181262891) (lf 3211601)) (node (node (lf 10537361555) (lf 11677630510) (lf 10537361555) (lf 10537361555)) (node (lf 120410416439435) (lf 945857085945036808) (lf 120410416439435) (lf 120410416439435)) (lf 68727329169461) (lf 878287698908119056)) (node (node (lf 270353) (lf 14362001480) (lf 270353) (lf 270353)) (node (lf 64327672045651) (lf 7748524305053594992660) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672658288700) (lf 702640708586242064))) (node (node (node (lf 79791760605864921497911300) (lf 92362466721816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92487031319405306755432466) (lf 1062926485121916940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843297) (lf 1098993770148298834) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 936836693155233928) (lf 136349911810076) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1564855) (lf 945863686705791044) (lf 1564855) (lf 1564855)) (lf 16175177963) (lf 3244381)) (node (node (lf 51131384569869) (lf 100061195714612) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405666967751) (lf 828743704692031500) (lf 131405666967751) (lf 131405666967751)) (lf 16712130791) (lf 119859854393368)) (node (node (lf 100616656707719) (lf 136353267253326) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430134423) (lf 1062950678270148646) (lf 14430134423) (lf 14430134423)) (lf 9445872513899808129212) (lf 8043483056850111528976)))) (node (node (node (node (lf 1597573) (lf 837748699420852240) (lf 1597573) (lf 1597573)) (node (lf 1384585) (lf 136355548954736) (lf 1384585) (lf 1384585)) (node (lf 138003542139035) (lf 1098981670956531760) (lf 138003542139035) (lf 138003542139035)) (lf 2023615)) (node (node (lf 1206973497100812292) (lf 119852807815192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1396180759362289702) (lf 105015709876266) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1925315) (lf 9002947965552190685254) (lf 1925315) (lf 1925315)) (lf 3522871)) (node (node (lf 46732801187861) (lf 1008898681950765096) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940565910645915652) (lf 990907373118521426) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13577380161132323242032) (lf 3375473)) (node (node (lf 8117414157133615890572) (lf 113255335444532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62128917192721) (lf 765693303735009300) (lf 62128917192721) (lf 62128917192721)) (lf 17249018101) (lf 107214866546746))) (node (node (node (lf 10000343173) (lf 9664266256) (lf 10000343173) (lf 10000343173)) (node (lf 12684976269) (lf 120959097626716) (lf 12684976269) (lf 12684976269)) (node (lf 68725718605853) (lf 1099008059235991600) (lf 68725718605853) (lf 68725718605853)) (lf 17249050849)) (node (node (lf 9731956871) (lf 8855193845887406506012) (lf 9731956871) (lf 9731956871)) (node (lf 11584825526706189451290) (lf 105015709941810) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15503777959) (lf 3342661)) (node (node (lf 14429905047) (lf 1080959575597154350) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575395639430) (lf 828755799051681800) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662547) (lf 3375485)) (node (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 102158438020455122562727954) (lf 990893083024130068) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315739) (lf 16644595832))) (node (node (node (lf 13355786375) (lf 9298140877041540218896) (lf 13355786375) (lf 13355786375)) (node (lf 3288719401) (lf 666609717040283660) (lf 3288719401) (lf 3288719401)) (node (lf 1135030266232520860) (lf 1062957276547874884) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440913)) (node (node (lf 82209907356971112272592904) (lf 819740899725983772) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33539064504349) (lf 134153237889140) (lf 33539064504349) (lf 33539064504349)) (lf 15906726059) (lf 3195219)) (node (node (lf 12550627475) (lf 131953073193006) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173196812426) (lf 7231970428395444469768) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 112434676543674628493180980) (lf 107212048072720)) (node (node (lf 15100813469) (lf 16643981384) (lf 15100813469) (lf 15100813469)) (node (lf 64327135158293) (lf 7748569341049868779540) (lf 64327135158293) (lf 64327135158293)) (lf 139105067180253) (lf 9663873040))) (node (node (node (lf 79174032212100) (lf 1080956277062172696) (lf 79174032212100) (lf 79174032212100)) (node (lf 102266796662930) (lf 81370236190740) (lf 102266796662930) (lf 102266796662930)) (node (lf 12987084341976450596896) (lf 7305793462074738245692) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3359007)) (node (node (lf 3422724115) (lf 1080949679992766492) (lf 3422724115) (lf 3422724115)) (node (lf 175930450870304) (lf 1062957271447494724) (lf 175930450870304) (lf 175930450870304)) (lf 1957999) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 1080966172666970164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 131405532684431) (lf 101164465389580) (lf 131405532684431) (lf 131405532684431)) (lf 16577880247) (lf 107212853280796)) (node (node (lf 127005338427527) (lf 15033172052) (lf 127005338427527) (lf 127005338427527)) (node (lf 9076798001593970114710) (lf 1098979475557613610) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056887) (lf 756683905725431824)))) (node (node (node (node (lf 1204363) (lf 1008885487811067920) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 8265105228598277226574) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003407790235) (lf 990899676335603760) (lf 138003407790235) (lf 138003407790235)) (lf 8658067577)) (node (node (lf 86321394720907) (lf 14362001432) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617327796375) (lf 1098971775352168490) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693637) (lf 9003002008747719229510) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 10470203538) (lf 119858042454056) (lf 10470203538) (lf 10470203538)) (node (lf 1630279) (lf 1098999263142862940) (lf 1630279) (lf 1630279)) (lf 16175194321) (lf 3539313)) (node (node (lf 221199) (lf 131948912214068) (lf 221199) (lf 221199)) (node (lf 123709085573265) (lf 882786895388868628) (lf 123709085573265) (lf 123709085573265)) (lf 16712114361) (lf 1597512))) (node (node (node (lf 1155205) (lf 9664364560) (lf 1155205) (lf 1155205)) (node (lf 1941693) (lf 666607518017028104) (lf 1941693) (lf 1941693)) (node (lf 68725718556701) (lf 882808893406216252) (lf 68725718556701) (lf 68725718556701)) (lf 1157563659344281824)) (node (node (lf 13892706443) (lf 95667980976156) (lf 13892706443) (lf 13892706443)) (node (lf 103916399648939) (lf 936846585403932722) (lf 103916399648939) (lf 103916399648939)) (lf 16712081577) (lf 3424585)) (node (node (lf 1261025489527685140) (lf 8855256906177794457646) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 44535120437257) (lf 891787497708060680) (lf 44535120437257) (lf 44535120437257)) (lf 16846315731) (lf 3506557)) (node (node (lf 8191210140627507527822) (lf 117660227125306) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092909203) (lf 7305757411287486660628) (lf 133605092909203) (lf 133605092909203)) (lf 16846119099) (lf 117660831105108))) (node (node (node (lf 13355901063) (lf 9298275985030361579536) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688721) (lf 101164465774604) (lf 62125695688721) (lf 62125695688721)) (node (lf 794719) (lf 990900782021443654) (lf 794719) (lf 794719)) (lf 3293461)) (node (node (lf 114908697059465) (lf 10469572636) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107765) (lf 891816086688284732) (lf 8389107765) (lf 8389107765)) (lf 16846250155) (lf 3359063)) (node (node (lf 14698373275) (lf 1080959575597416494) (lf 14698373275) (lf 14698373275)) (node (lf 61028331806795) (lf 7748515291257270468616) (lf 61028331806795) (lf 61028331806795)) (lf 16645005554) (lf 1080971122617221136)) (node (node (lf 417827) (lf 123151745450056) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 9003001981259928535060) (lf 64327135043605) (lf 64327135043605)) (lf 141304224653533) (lf 1080943082922508304))) (node (node (node (lf 2885787659) (lf 1080959575597105176) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322962) (lf 891794096455729172) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 17248821457) (lf 7748524327043827548220) (lf 17248821457) (lf 17248821457)) (lf 3424553)) (node (node (lf 10403094675) (lf 6862972514117985091624) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 936857580520210502) (lf 581699) (lf 581699)) (lf 16175194347) (lf 3490145)) (node (node (lf 121506572230797) (lf 5637734452) (lf 121506572230797) (lf 121506572230797)) (node (lf 8781650092566125265038) (lf 990868890009862156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2039929) (lf 107214061076526)) (node (node (lf 1384489) (lf 119861129461846) (lf 1384489) (lf 1384489)) (node (lf 16644833494) (lf 107764488110128) (lf 16644833494) (lf 16644833494)) (lf 1007711) (lf 8264898028930557345808)))) (node (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 1117012562409111636) (lf 12550758539) (lf 12550758539)) (node (lf 9224371956933029609626) (lf 945870276460675120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034801)) (node (node (lf 10537279629) (lf 16643981336) (lf 10537279629) (lf 10537279629)) (node (lf 9076653868811560468630) (lf 107764957872176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1958119) (lf 3473729)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 6936606350433440595976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17248952529) (lf 3252619)) (node (node (lf 778255) (lf 102266795671606) (lf 778255) (lf 778255)) (node (lf 123159329751184) (lf 990873288056373268) (lf 123159329751184) (lf 123159329751184)) (lf 2056315) (lf 123158389325896))) (node (node (node (lf 1613957) (lf 131951059927056) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 882810539452432392) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861148) (lf 945859288189517884) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3285391)) (node (node (lf 1187857) (lf 9297942725255005323292) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 107764958822468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16644882600) (lf 3293515)) (node (node (lf 1269787) (lf 11677532206) (lf 1269787) (lf 1269787)) (node (lf 12175256455500754599946) (lf 882806691161735176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007157) (lf 3408255)) (node (node (lf 6509830173) (lf 138550948364346) (lf 6509830173) (lf 6509830173)) (node (lf 1089988771729391762) (lf 7674728321559367811092) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727329366077) (lf 1008923977362178134))) (node (node (node (lf 22541666230281) (lf 85767544340504) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 909804096918732812) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 945870283305795664) (lf 1843423) (lf 1843423)) (lf 3424537)) (node (node (lf 720655664502898824) (lf 117658213859356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139100906021021) (lf 891820484734795844) (lf 139100906021021) (lf 139100906021021)) (lf 1639378441600868458) (lf 3391835)) (node (node (lf 18143888187405) (lf 9298167915131978907694) (lf 18143888187405) (lf 18143888187405)) (node (lf 100949364644900102929432590) (lf 8117513223126915891208) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121147479) (lf 13086818328)) (node (node (lf 88859811084653856798556166) (lf 117661569302606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12618104422856248672278) (lf 846777896155971622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104664395965) (lf 6715317483540607893520))) (node (node (node (lf 10403029131) (lf 426008) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299797) (lf 990873288258060308) (lf 64325524299797) (lf 64325524299797)) (node (lf 876645) (lf 9002902928456405270596) (lf 876645) (lf 876645)) (lf 3326251)) (node (node (lf 14161207443) (lf 8855220874082240544808) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 1098987168514957382) (lf 1630403) (lf 1630403)) (lf 16040943823) (lf 3260771)) (node (node (lf 121506840682637) (lf 138546787188788) (lf 121506840682637) (lf 121506840682637)) (node (lf 62127843434569) (lf 936849886958714892) (lf 62127843434569) (lf 62127843434569)) (lf 206716307161204) (lf 1008913530592428078)) (node (node (lf 12416524455) (lf 138552827412566) (lf 12416524455) (lf 12416524455)) (node (lf 1794139) (lf 115461069619248) (lf 1794139) (lf 1794139)) (lf 2105595) (lf 783705504831881232))))))
set_option maxRecDepth 524288 in
private def p21518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6e22b846c85ef0bdc18d41df83a6077a133c2f90681075e0eb826686170bd4185430785ea0c1a187c2f5061d0c7617b831c86430bdc19042fb85f60eaa1d8c2fb07610eb617d83ac880f1164203435d88ba0d72351c6a50d451a3e352868e8cab1a9432a41a18df2068236ac6f90da919ae37c866a8d8b1be436246978df21b8a329c6f90ca5198e37c86628c971a5c32546458d2e1912341c6970d05001e37780068dd71bbc37546498dde1922388c7130e211a1e39286868db71c9436d46b78e4a1ada38cc7330e611b7e39986de8d271ccc34946858e661a12339c73d0ce5190639e86408daf1cf436b46c38e7a1b0a348c73d0d211a2639e86888e1b1c3438c46e98e1a1ba2373c71f0dcd1b2638f86c88d7b1c7c35e46c78e5a1b1a31cc72b0c711b3639586cc8bfb1d142fe473b8e7e17f237fc7430bf91bf63a085fc8ce71cec2fe44858dfe1212338c6fd0909068633981a08cdf19c40d046418cde0682003c641000d18e631c8006880b116420243df88b60f7a1eec45b07b90f8622d83e086bf11741af433f85f20cfa1a1c2f906850cf617c833c875f0bec1d7446b88ae11aa234c45708d111be0e58d5484030b94237403385fa00ca08bc461022d01b6100806c9a7f0b9469f44ad860612b2679c62919e533f61808cfc99b30bd466c4d038602340a18fc2f7063d332e1748cca9973111c65c424985d209221bcc46506f11066230841886230bf4188435186020d421a5c30106950dce232837286e311941b8437788ca0dda14cc2e705310a76173829c853f0b9c14f43bb86060eea162c2e505890afe17282be857b0b9415e43c386060f0a1dec30307790cbe17f832e87df118c1f7429b85ce0a6a196c2ff06590ca617f832886570bfc195434d86020d321a7c301069d0f0618183c088431184210441d88c2107220dc4610835107e230841e99570c04655447b88be11ea66dc2e719b500e601c83129ac700f41894d6181ce01440f94d5f8de6197e392865e9abb00ac1864d5b8912155233bc7250ced1b7637c86dc8d1b1c943464d59829606126abc0b9016a0072186c2f50619355622b862908d52dde5cf8c0b02c22dda6a9c1bd059605040b54c85879e3212336c6a50cd935460a285a507521012237c5ad057d0c5622b846e806700cc18a4d4f894a12fa6a6c4f909ee124a6a5c6f30e471c943914d49813e063264ec4a5097532265eb8c89079a32726a3c62d09d6178a6a2cc1917460f346144d438602136424942c185ca0b02036c031009a01b233fc6970cfd12b607d83c0895312b425486149a83086415f426583ae09921dfc30301f60efa69fc5ad058134f618183be9a7700bc0384d39853a04ac0384d3785fe128c1964c8398fe32041aa8c8283e312940f842c385ca0b0a69ac2e50b5a0b0a699c14b031534c630b85430b8d34be0e6809f01c90936174824c9a5b0924695c5050a02124a184c2f5061134a66948b3101922dba694c0cb019a2c72693c03b022534965018a11084e2822691c2e50a5a14c41624d218052347268fc2e50a5a14c415f4d1d892e0c3a01fc03f03b5195e37786568bbf177c2ad46598d2e196265ac4af1969346e087816a9a3302c40724d178c3a0bba68ac2f5092e0c2a689c0c91079344624a85bf09c1343e683862b0c2934160e88d048d0301ec10a40e98e561a02071c0e9034e038a686c03b03b5038605980e09a170094185426b803a32ec135829a9a13118c096801d028e06da333c7330ccd341e2d485a70925341605880e69a0702041a64d0189aa0d2c2d7849299ff16ac22385e684a313cc128851086eb119405e837499fb02041a74cfb888e33e617085e899ef115c0e58cf308da33d635086f78df21bda679c1cb05e533c62d28145056533be23082e50b6e18520c7c53b020a09ca0c6c18d0346063a18fc49d008e0c7a676c4fd0a4133ae31685e099d316f42704ce78c761a9a2a7c5bd07aa153a672c4c309b9338e26284dc99c30c2c27087058d561c7c3824cdf8b7e153a66ec1590229336e2ba812f05351ae635c872b0d4d336624c802b07ae0c3a66bc5190a26185266ac3cf01e20442669c5850b1e1852668c13b0b02333e33186f90e4d333627d8520999713f4126411d8242158414985810d121cf439041178b56107203ac11d001a045a039c075001201ca664c4b9198b1624271c5990c29137e1808cc4852b1294103829500aa07d223fc4e308fe137a663ccc30225331626c808b0699330e07b80f5036d0dd6283837499830ba4283824c84970ba412545eb88ca141c1bc45e98bd217fc2f546d388ca0dd2359c5fd0a221cec39e870e8d631cac35c463b8c761ac233cc72b0cf118fe31f86d28c7b18f43594cbf8c8619f235fc4e10d721cac38046758e5a19d2123c2e9048d190e32186be86270bf41894cbd81f6046a37ac6f50ca31c4c328412d825204b400e4cbb8256049c00e4cb98b56053420e4cb7814e094c0684cb580b207d2659c6910e7a1cba658c0f904e532be034806b003932b60d281ab031532ae0a4814d069d30ce61e8c3304f6318a654c1a7035a062a3c0c3d1078a319a3abc7a907521e9a3a4c7490f02094c3ab4ca399463294653c9cb071e20ba652c38906fe278a651ca09107e0e2c4e6474984aa09743a4480984aa09744044ca1806a046a64fc1cb05dd) (ReplayFast.packedGroup 6 0x44626d8a870c1618141748971046a178c0888aa515b62a5472ac24104fe16fc4984971841a2952088c4db0c1618142f18111041a2aea088c3d700560b9413f85bf19be25c438d82cb02212c6672a8b191595395611c8a551633083471e4a6994d2126424a8a5904722bb2534c2e505ce39ec24b8e5514d208e458c4e6b805a39aa74ec00d002e028a74dc30f0e0a1372153c59d054d3a6617282e71ca9337e1e7852519bd39ee12f8e7a9d2f0b941738e048a9b0f2c2a64e95898a1be2748c401068528ce519802500422962519ca3f005228ca384ce910e113a4e0268e069d23192473c4e8f8a4212e2543ce8b150d3a362c984b89cef01dc03c8a911cee2b82745c2e705d2080c0f84e898b263962743c0250c8a1abc1854e85890e13b2741cccf026d3a062ed85529cff0b9c1514e7d8012004c08c4e7b85ca0b9c5788e55156539e603b808e9cef0b941748e7589b2022c11341118cae0442739c4c704cd39c64008255107d39be243834c9cdb133467e4e6b80de39a600880a29ccf19240494e6587c6013c1974e6380f6131c1a14e6188e20fd272fc00b044d397617282e704ef041429d82769cb713342764e5988e20ff2387c70f0a21395e1cc80e6925f094c4974e558a6209c271fc2cb12e12a1e71f820d150d394e03b80929ca3060403a4e4f802e0462726c5930ab5392e2ce82a49c9306046504e4787c60efa722c4a3065d390e293854c9c8314bc2564e3f85ce0a8c5434e3d85ca0b9c137800d03b51d0e1cc87429c77168c339496985ae0b344b44e398d121a6271bc489065a0ede1db83ee8a6b14e429a4e358ac209841474df3803a355c6f94e338c6a07441cd847a9c63092c126821d03ca124a717c4f3071a095c2884e2d82ae16dc20e4ce18c363382715c0ad015e00726b7cd6f05e536ce31481c907160c52149c563024a0a4a0b6c14105a605b239cc2d30e7105b60b68db28d1f0c54714868f0df538a609085610525389e2d184f10ce5389609783ee99d316846744e238abe15f207fc10301fe06da710c02f0229387e09081231349369e0e28da69c3b070c70dc2d71a2d38660a582c29c2f16c42da84929b9f01846e74e158a0e02f41bb4651824a1942709c17b19853846349869a9a6b0b7c69a44078b4a101a69fc14b1a7d1a5629885568cd3050c2168d1a82db1a540b641eb817207ac12640c5828206ec06281690186031c337865f0265031633486650cbe190406281329c1338240a8826e9bff141c6ff4e0f80c204ea704c18f1c1209c2706c2331a3917262d085c89c1704dc15986930cb936366c6816e9c1314e420e4e07805e01ba678c26119e117f609285fc9c0b03e41374ce188d633842e345fd88b6158c13082910d1e17f2674c61b19d1380e6ab824c9c030c0c180841a832f13bc0cb4dff817a0932328c56305210576328815d019d37f62a3810f17ad35066a0816884d709ac2494dfb835a1b4a34ac66b0d291ce60a085a30e7205b26fcc65f0cdd37de0f9829c9beb19b42e34df38436092a6f8c1e10492091c30681b3053937be10c8d1d817a34726f6c08f1bd7192c3574007800e19f26f4c4fd0496379e1198cec9bcb073c6d74de3998604626f0c5b504420b0a6efc02f0e8a00726eec1ad01cd376e32f869d05e5376627585209baf0534222818a9bab03e408c4dd38cd61a826c0c62f1b01342631684eb19d905263048d8e828f051c0a48cae8137026c6844db1828236c26e8c147029200726d8c2d31b61373e090813a8cab018c32a4d35829634d26afc3151abe04f2300c6010c0e179a6e6c4e11b97192c3854dc981f604626e3c2031a9d37161018d0c9b8715b430a45358a6a18526dbc14b1b6d370601480929b7f135c1134dbd8432363c0d68d349b770504165816c9b7310d430d831a9b6f08646dacd8f0c120b0a6d9c1411b63168c15a4daf8c6a11ea6d6c1cb0c520c526d5c7190d3536a60f0829d0366332a6bbc06101a1065e05281971aed369e18a8d5f0275193e32f864e9b4b02740714da385de34e409d4da199760a726cfc5b70841367608581369b37027404c801c9b33114c20f4d97863236562b1812507c109b62d8826c9b2702bc073426d829e09b41624d918162363e10c824a9b1b19a432f81368e731724336c66d0e71362e0e880b301cd36260a285a50569101e0a284069b0f02c46974d85809a07ca674cce90635360e25281f29b03073c224847a9aff053420f4d7d895e0cba39bc6970e6d35ee0ab85b7083d35e6085816a9aef0ad4109824a9aeb06f46b84d6b9ad635ce35086f7062935c631382f09adf194c3504d6d8162092a6b5c62905e135a60588d2c9acf33d418d4d658e22144264fc629193d355635187169aa300c40ed4d418cce197269cc6630d410ce618c83389a5b13f41254d1d8a0e092a685c4a3097d195606886550a21340631f86ac880b16842024ce98b92338638c86f0996f1a8437b846e8e8b012402581b68cab195438b474389f60dda3a0c0a901a11cfe1e58b968e7b02d4123473389fa0922398c69105651cb6082853b04e91cae04680e284d70b9c135472585ea338238fc2e71a711c4e1748d2c8a9f12542a746f9892a33a2377c4591aa11b8e1748d408d4b0bd468e468185ea342a236c4c70d010eae1808d00842f075410b421583aa08521a0c1c7196d)) (q (ReplayFast.packedGroup 6 0x36760dc8d9c9f670df44f246f188661bc27d8c2d50cd13ebe3068dd719b604bc7828f8907dd3eb63518e1c9c73127c25e45158c12180c28a8e389f5706f416a82ee9f53050c3204fa7891212342844fa582120b547a8c1b91ea20bba7d1c12f07f13df60e186230c12180c0908f9f1dea14fc7be4fa18216070c16c84371a2e3d4634e86a10cbe19ac7a84f9f824215847bd4f9d82120a227cdc1211f1507ce14d8299025607ca7ccc1b301cd29a670e854314d1352e0e28f751a961884048466d886e19b268dc141059e346a7cbc10b1ef51bc60dc846b0de61bc432f86671ea33d4409b4f959c76168c169872f0b8d38ae71581b69f27318c2388c6a9f232ebc2388baa8a07127c25c44ff8a0613fa7c7c6170a8215f27becf7d0bc53e2e0e18f8a9f1b04342a28f7a9f17042416a8eda9f130c0c29d84928bdf00b403845838a5e155a2bfc5830bde15fa7c3c54513193d1e21081ab07dd257e4af896312623d1c49c4f83821a042c458466d8b8e19b40b549599f0625647c2c54713153e0e2a1854112553e062d182b09eff25444948f471265361630d8da69ac336146b04f7d8cbe0b1c34e82ee9aff111c6bf4f7b9d0615f27bcc4fb073d25164a6838512893dde067864f1b9d22e6084810d11713dd631083149e3704bc14f43df88ce3c6a092c12507bd3dce7ba8f7311913dd6084810b132d3dce08688ee9ee304343f24d4182823502467c8ed1e8e233a7b7c1cd08c93db621a82d908dd3dae0d5829e9ed304847884d67883e10640a88d3c993f18a46b38c9e8d1f18840e2868e9a8306e46a081369ecf110c20f4f6583360d7a6fccdf9026d3d8e30e8da29db3070c08482d51db204e27b0c101036d3d7e2b0812119a13d762e185bf18d53d6e24e83209eb3055c0a783c0999f04ec667857c9eaf04bc14e4f55802601ba0efc49d03bd3d4e0de82d91a2d3d0e06f8f4301c506460848132827b108c2f34139827a064409c4f51832a05aa7a7c14f195d3d363118da38386368a7a5c15705893d2602c81f29c53188c0e18e28865f015c1f5832e9e8f07142b081210c420c54379865f0d1a1c8c788813704fa15f27a2c10d0a8a0a227a1c1d107393d061fa83c107dd3cfe30b85430af93cf631081c506293cee28383a09c7311c42f04e299c5238e41774ec19d820bba79cc1c31e5d3cde18c83e09e6b04dc0ca81689e67072c1bd8f2e9e63072c7974cf58366037a237c46f19ea327a797c6291ae6327a6c6c109037236321e1c0ff07853cb61b184de812b165c1fe40918ac21602000c09500020242743c0251d0d3cae0278d369d0f3a1c0334f298162091a793c54318893c960d181ad01bd3c8e1b18d029e43013c1964ee381de3b8a78fc6730e4215f2776c38d1dd938c66958e309abf07146af4725892e1c922a4c4950a91195e24a865699d3109c6744dcf8382373a6fec4371bf933560138cd49e2b00a41874db785b636da77ec2091e29375e0958efc876f15b41db4db9839e375a0dfc1bf1b71348617a8d2088db0754236474381661d0a65cc46119713c760d181ad01c93c6e488838512313c6603b84c50429060e204834e823700ec0c1811a9e2f00bc08c4d3b809e34ea78ac5931a9d3c4e24f84a10c293c462b082909e1f053420e4f0d8c1a182429e8d4c9e17122c25c4f0980ae0caa783c1ab034a061a71bc013025238da108c21100e53c16253832c9e07014c0db4f019e0220f41c089e29e030e2c1be88349dff3bfc1c58389107d3bfe41e838d14113bf60f3829c9df7073405781b69df3083c6a84ef78a6a09d2232c465016606da77ac1c3026d1d963b284929de706f40e381c30f8d1b4637386d09de30ea42168bd29ddf13640458447069d3bb62788d6489ff13fc2494cf78c5233da775c6030c121782774c1d1073603926ddc1bd1b753b9e3108e229dcb11bc12d86fb0d4633ca771c52704c93b8616381849d7714c42aa4e9188023aec7484edf83aa09042364eb7878a3ada76ec63b063d3b6e09b8ed99a720bba049c167012515262de85489daf005c08d411381f2044a6f5c30f1bd6024a65bc1cb0c5232dc1794ed581f209d2729ce531bd61a9237ec7230df9117e22f846307e93b4e07c803b02313b4624683c29d9f0b141714ecd8a6209d22e2c7190b893b2e17085e69d93359417942ed8c4e0bb26b2cd650d3d36ae0e586290b42109c16b8e1b1b56171a763c0f91a4d3b1607d83bc9d87157c31182f31d831a7439185809d7f16dc0ab82c29d7b130c74dc4971d3535f602c8d7c83bf011c0ef4e9180f23a4275dc483075d335613f816119a93ae62d584189d6f10044f64eb5899a0d32759c4d9069d3ac6238839c9d5f031c756c079011d3aae1fe8ea70c621852754c14d08413a9e1fe856907e93a96063808e99bf16f421c426780f2130c133465784fe337c0b0871b0cae3352751c3db07e93a862bb83f89c4b15d47124e9f80220d3235fc07909861afc1334e7b9a020c3a534ca690af9177e2cb85de9cbb14bc72ac5930aad2c661f1837683af00140eb4adb898a1382552c5970aad2a562cb855a94d31a8c39449718c460bca088ce991c7a04441068ace822338f474b8111041a29c2088c2e505ce09bc138848d05d2005c11380eb1c7a2c6426d8e9914d23974543860b0c0a044452c8a91046a178c5698e55153d) (q (ReplayFast.packedGroup 6 0x1f2c77982d51fae1f4434e8545021e1f5a144c7df18c209ac14381c31026209414487e11fae1a743f287230aff15142bf4289838613ac3f582c70212182430186231fae3e9434e84230d0e178429f82888fd701d410687ea8fbf3184135828709d60b747f0849100ea09a410f87cf1082204c3f587e50fbe04347be47eb82120b545d3426b84d6094c3f5887284d731843f587c70fb60b6477987d90f96386c34e869b0e461c6479f85f31a6210dc3e8421f850e13e427b807d0c1a08f413481d9043e09aa134c28709f213dc03e823d03b2087c13484928fd71fac63087e310ae094c45f8943116120165bf80c716891fae402881b0fd6094c7d086171282018476c892a903720143f582530c4624c47df8fab10171a74350865f0cd63b64063895c8fd72014630880b0fd63e840dc8d170d3a1a1c40a85431f39202e63087eb100a06e414384f909ee1d6440d86231fae04247e6869d0d422134343866b0926156c4b0884b050a3ec412f8f0d109d20164118c6110911f5e3438288850f01f463086130c2221443eb87c910f2202c1708287100a073c224818d1952330c6bc4287838224e449788bd05c2070449c8f750de61a1c304814b0582097c12e88470a8a0434143413980c204e26bcc1d9023121466bc8c610f921f5c43c892f0c46094c45d8ed9018e21426bcc25d10f1206621b8d788ffb20643fe47e185aa0b243f04f9192c61f3a43dc25310f5388e0e186231fae210c34e88130e46150c71188389ee32104421881305ae387434e86871e8a20da797c4eb1d95363612989288eff1d54129877e925b094c4964c5d80c211c4595416f821205ba4b1c25310e5256601b80a292ab3e9c2ab480b9016215412e880b98c21f243eb880b0ff6250e2a1857f1f5a1ca2428c62310a124ee12e88468e431c8479f484784a6255a401c84704aa200a416c1c904a63cbc4168e1b059224f2416c927059a24c2407c1cb1ae6072c797882d10360b34407493590520b34421482d9e5e386c164882c917b09741298f2f059224ea43ccc611ce1214612e825310a222ea40cc25d1031215e12988bc904b3184420482384a62542404ce9d194101f6281820d00fa208c1fc47e9820a0f023e6c4430bc104f65a6833318a101f642b85030a260ff4765807d0a2e08343048603038e094c09e82350456178c7f08d1f0a7e15fc39486a31fae234c494413d89f6214c4c588bd12aa250c084838100ea2eaa03ec8570a06144c1fe8ecb011a318430486031de604f4311823503b208ac2f185e71fc2347c29f84230afe21e405187270cc611d403e811f0fd21f2c16487cc8fd3204c09b8f8b1ee104f630486030fb2262c41288090fd2048416e82d5027a363242bc20d0a06145c1fe8f9112b213ec27b85130a16094c10789351bca00e468184230ab6060442b8c5d019a24a45a6827f1645256627d82530ab625544a1896312b20e046314f9198c2210410682350ab6210c793881298bb31746248f9307ae3e427bbc25312893d6e780882e808f011c7ad4f35805a01ba411c49f09ee13ec7d747fd8ffa208a6a0c0611eed25862a185451095202640487d8926b094c42b8fbf1f811fae3f582d705b21f723f5c7eb05aa206a42bc1c70c46094c49a48498fb21fa442b8fa1109124de0d1847a8ebb094c3ae481984a624da3fec2550ff91fee40c87fa925f0974497481984aa20624aec1b902123cd249cc38f10ab094c4a7480b9016095442a487992723f5c2b086a1103a3f6c3ef485182123e2c0ca816890570b6449c4809904a262c3f4882b024204241678d40900b201412e8808900b2014428485384a621e2404c25312b91f5e3eb880904a625823ebc80910a51f263eb825d04aa1f223ebc7d704a621da402c25510093f962b089389eff3dfc4a64269854a18347e78cbb04d23f2a734c0091cd131861078c609e8f18243068f469fc7318c5d5827f18793f7e304860305c23f7a765c6090c0611247654f4f82a63d3a7f0c6090c063f7e2ab85e29fbb189c17742058536081414f4087810e3f3a7edc66b1b753f660808cae9faf188c1774fd591d20b34468428d82420a327e9c25512a13b0605983729273188c760493585de1a7439180910afe24d42a0893880b702bc02d4ed59d8e0b6c76a4fd184aa25327e7c4d3044d3f260e6809f01bd129e253832899eb069467a41e7802200240f38cbb00b530d613c8c34986331145d3827d1861318663085029c57227412a887284d7375c1354c619f92145c7cc8c61013202741fe81d101ce06b471583f891ab0b2416a82d711a93e660d28f9898c3145c27d84f900a6039c0e883fc98bb31845a28c4918ba2eac0118ebc9f9b048c7c54fcb854a07fc14f4fc981c60e6c1fe4fc7939a095449f416f85aa3eac6e9816e9f8b09544944fc3892e3a1a793c2d71e4d05a60de82d51f56374c0b44fc191620b6449848d385aa0b2445948c991a62324165896e91a70b5416488d29f7f0b5416b88be9f7b13441a64f6581660e72715c60d1c5501f6309861100fe01f40db43df87be1fca029c05306590f862af83191eca0f827ddc55f1f29220e430810f110537760d18ddc9f7313446814e2b87de0c0c27d86130c2218346a6812d1c6e38aa7dbcef901c53ea67d4865a9e1b0ecc7864fb58246157c7c64e839d0616024c0c37f1301) (ReplayFast.packedGroup 6 0x32475ec3930d961b1c32586a91a2a2c6c1168e79152d3aee0668aac9d670cdc746cd6315e5099629482648687130c1a14c9f8396327a1c2cf5b13960e144e14e738aa213fa6a1c2e70ad6185232ac4e70925118e12c86270ca90dd60458eb2865b13f429084a300a634741ba84cf01160d3c23184fd05d2350c29a8d790a6615b42d7853c80b301641964e378962124a711ce2313de0e2c1c488370e8627c2711c37b112227c41c68837125602cc3018376912318d427d847b034e0dda433c7ef00c2219a257c87d00be2042196c4af065920ce419805f1121383e03280630f95379e24384be9b9f14d41384dcd8a823e12299c5370a6618526d5c56d0c2a14dc1f74d9993ea260c2a189f280a734dc251805300b2332a659c6170b4636c465985c69b1b222c417805f121535fe2ce8d0a9af314b429586149ae7081c6a74d718c6233b23fccd690c6a0e6c6f387f88acb159c2b284929adf0bcc0cd869d0cbe352a6b5c1c71bb6373a6b2c22d1be103460e38d6f01a1355612e87d49a9707047074d399a721f526a2c90904b626ea69fc62b0bc124ee2fc8510800311fc6e5800091ff0ee421047f981623ba232ac4f3014e19523f6c7ed11fe094c3fc48039276200a62dcf13097126ce4b489b2827b04f462d492f9802300c2de8c048ff724bc3fd47ed84ba09543f644a79afa093428384a6809b00746ab804d049934c60e382f093670b244d94d19978e32441e98c7c9a2f122425c4cff8912014a45ac8b5182e30b41eb8b9e99c30f4c60a4ca5885615046444c67982e309c1e68b9e98c313541a54c1184b613c41bf851084d31a7434c868d0d2209a41484ba98c461dfe0e5877e973318242ff852096ff12c46834b618966341a457c4a3097922ae4558255115d2d6e24f8e8c966f058c0b38b948caf009c32b4b358b563d9a534c5130a05258e2b68e3692c316ac6bf495f8aea3d5a4a2c4af1e9124e62688f22876f04a41db493585be34fa32ac38d0ca924c61b38f04925b096c12a88fa860f1c1418347038d8e1c0a495c1d108f52496006801300e124860fd86770d3923f645682cb1211234e4698ca51f65234e6528a08917f093c4a748bd9a720baa45cc30f0dcf10e4355c6e70d551f863f088d6903b3b74353473f903a1cfc6a248b5916a2e8c1e88b96916b0f541e98c1890f7093c12d895690f3145c071486f83a20e5c07048618162037a287c50f0fa9134e269823c90af21bc12a886490a7042c7a8450f9aaa143a428c065027521360e18ec28fa71f4c4e6484b80f639ca424c8fd04aa2482423c0251d7920b65d48bb307962eb2413c82707ae0f34633482798a20f3c6254825904a2c9c59483cb1659209641283d7079a2d82412cb5b079e2d5a411c3ef07ed207640e8d4490432e645cf8b971d6e2e7240ec3cf07ae3052406c80d1826207459a480d901a20741988b36901b203459c481d866a0cdc608481b9c4a0fea407cf991bba039c23280528fd30b2c7f2453b8a761fa2047c4c500ee3734047480d8666306a405cbf717f20ccc59847eb8c4e35946ba47e191ca0dfc46d47df885227b23edc10b11311f664f8843311c91f5e5e983cb17851f5631382f28fa70e0c4e1473f8e7e2e723bfcd7319e51dde0e586291ad5143e313850e8ebb35546b8474b8396070c0de88608c23189c6d1422f845e11c468c45c5873a361a27cc0fb0a790a260a88d98850f0b8467f4283969a031c5c1408789a20d8c1a540838c2618442698227010e020c0db426b9e2209a60ca82b2843f15042188ce080fb087c4b1807c843f087c143826b00fa094c7978953125224fc70e869d0cbe04e4086894680fb31843e78c610e9a09ac10f828700fa13e427b8825038609a42498c6103b2188c79784fb0c1a204c70d82d70a8629a434e869b1c4617cc2b086870e3238dc698811908463c1c1418f4504be20847e58cda84d3087c143826b1e5e3184421421f8b8a258c2e2874b0b8a0a1c10f84fb04a62514275882304d20a222e2cc610f9e3184143821f09d6210431181c309b6210c1348813126a386c2a18a690d3617cc2e2426984d6182416d822d1c31087e135828709f601f463086090c1a087c1708d47047a3f7c0ec85311a7e021c7e78017023206140d28fcb05363e441348253128a3dfa134cf5b108220f479c8d4b101a0b2440e421f98c23e44134821f0e97094c4a6421f84d20a1c27d8f7704d2208c10f828983823dd437d86a3105909a610f828709f631844208f5b107a188c407421f84d60a1c27d84f909ee3184304814b05b6386416084df1f123aec754821f051221ec429875d0fae09a479342898fb61f4c3ea87d90f96150c6d5421f850e13ec3a58f770e96208c144826b05b6052c30482c11d763184129821f1e4e0b5c1348f390efd087e13582db12be1e0c10f428984d60b6c144474b850e13ec6308f5b18c209ac30482db02960b04420825f107a07147ba86f30d1a3da479c874b05ae1d6410f88268e9709ac16d8c610e96087c4064289925a1ddc10f8d4b04a62492135c28912c60a2413587df1b1a1f840e082530c4622d446988b905de34e409c47e185121f7c6c681c10c460b544058fd68eef094c3bb47df90460a22135c28904d60a1c27582dd1fc2124410f88231b1a094c49988b91ef91f5e12988708513318414487c70fb2)))) (q (q (ReplayFast.packedGroup 6 0x19c2a3830908b62612364c3090d911c0e317882a8d93116422d89f686130fc400f806706f60c2431786c90e0620ae221893716691c0e22e845908aa1ea44f083710da60fa419181b51a0e1852364c45d08b2140c53484fb1dd61c0c4f0430986120fc403385b38b66373450945e186e21b4c1f18323035a0cb421045b38a823e1a1dacf4706e10cb62d785b309250c2618483f106f6138c221844513e617ec0c989f510562372184c3f10769007e00f89fd06120fc41888067076a27a42f08845065a273a2f0c89f0a8a21fa196c37b08ba064c0ce85f1108a279c4ea81370cbe1a74179832d108202cc0e885e10412039a196c37b071a094c5078951112218d419645e1816638cc660856d9fa6283a1dac45d13ba27144f988951c460c8c50a84b900c238cc41b430986220c044fe8457003e019c1bd83090bc215b422e845713c61164500834713fa007c180806708aa0dec1f183b508260ecc4f784ff13d20f441bb8a7f145e29940d380b31a26377c52445e188ba115c4f18459140217841f183b5076627bc36489e907a200d453f45e188ae15b64f783cb07a22c3a184c37b00ce0c0400f89fd08ba115c4f1845914020d142b68aeb046e2bbc2de8a0d0b5617843168309141115b65158aeb08ae15b422e89e308b2280422a8ad50b8228342d585e90bca335c3018a09145a296c0b388e31e1e32a458c4a2d88ba115c4f18233154234747e849fd88ae116c4fe89f8944f116c4f549fd943e007c180845908aa116c1bd8ea113ee27f44e383450c66162423d892b035220e41c689fb09f638dc2d78614943f117422d89de93d30f5c1ea8aea93ab130425f84a3112121162fd8193033a17c474144e388b2138c50f88a513aa285402e80611b1621124e9c0b306ed11d61f18a76872712641c9401f803e116422d86d108ea27da368c45b08ae27e223ac01f00ce110c22d89eb13fe151c4c2401f88b2115422b837b0da2007c4f48a2706960d3c0058085062628ac516837708ea274a516c45908aa115c301860909f6316c514c3f11401289e00f86d1144d27b628184b909460dda4f4c01f0da227b44f48a2781120d3a50ac5fb032606742f88cd093db007c22c845708eb11d450049e9803e1b441a589e907c60dec4f681b50c260dda4f6c9e907ce1b4422a81b7010a060a4f4c01f0da2019c22c834b13d20f2c4f649e988b2115451689d315f20cc44e449d387d60db40db44e388ba116450a401f8da2102420684e314ba0d1c526847307e21114180806708aa274c2b689e9003e00bc5138c5b09f61852513c499145a289c19b839293d315b4096811507de03e425189e893a70c04033845513a60f5c66c89c50d4e0cc42b686cd072228b457c836b0c29274e22a8a2913a6316a526ca5d068e019c36884e3081a1024180845514620f5c1e58a7d145a2a140c0803508a629ac3168a4c950b0c0422b856d145a11541bd8a63150a13ec5538615019618b441e8453016634ba542c457145a115453589cb005e0cdc5234a5d8e06019a4f4c53d0925138e20684090da20c04033845513d20c445158ae9079e29d4271847307e2111462d8a5d069a274e27d89d294bb002c76b44e380ce1c0c52e8067081227a41888ae9079e29d4515840d0da20c0422a8457068e15b4535802f1482272c19a8adf06d6138c1fe4a6b860215b409683ef09460dac27184b894bb103403383110e0628ac22a84fb1d5527a64f48a308adb12842b64a4d89f611544e9cf1313a515b62b684929463115c4f749e9881a1b44180806708aa11cc1f883111456316c789870309f6274e6e184928da3019c36883450e07117422b89e308860fc44ee89e90a82279a368c45908ae280426884cd090e0dec23983f11d1d1b2e22c845714010e1678083848d9313fc1b88377010202ec00e46c7899a124a35ac029067e1ae4185464594c6191452e8a3509123992354c20714d610e219fc45d08b20cfa322ca63149e391c52e443988b2115c66f439387960c34680839188b2116c29282fa806300c4037433d88b2116c29283c7067a1b4417d433d88b2115c2de83c708710c7e040801c8613143455042f788b2116c1e585250d4a340417d406780ce2b42103c45d08b2130c19e40678e062a1417b8a4d00463af422e8457061207dc1038aad15160334021839300ce1914365430985ee293475e845d08ae0c2435a86c91d760e4a184cebd08b616746b984bf1516128c18f8afe85ef0bdc0198af285ef1c0c5428ebd1d862c4c015845d08ae28c458b83d306121a9c354863b0d8e0e44285845b05ee2bfc1f189d294631c0c5428ebd1d862c4c518845d08ae2c6c35486c70722142c68a42f788ba116c17b831d063e126c0228a8b097a08245264d1588b2115422d84571392272c4e3840b08e60fc462d433f80f20cfa58dc703150a3af47618b13005628c468a8b1b08b2115422d84571392272c4e3840b08e60fc41f28cd718b53b0e01583cd061234041d64ebd86222bcc19b8331149a2bfc0278eb3841e3a3601880709a77058c21d43ad88b2116c07883ac952f0cfc535c6b10dc91c0e7468d3b1d6629ac556845d08ae08ac11c8a9716361314286849709ba1c0c1c84d3b866e0cc469d8a4c9d673acc5268ebd066234ee57f820f1a753af655680cb0052117422b8ebc9d6700a422e84571d66) (q (ReplayFast.packedGroup 6 0x35624bcc8ad1eda247a4a8c0b30732039249dc04f1d190df61be899a926f1324265861491eb094c47d47ef8fde094c47a488584ba1fca431cf7310c6043c44244cf8992133c6b6492d84b6096441f48f78aa2124a45fcdff09bd215642a883e9167082c6a8444f8512113a416c48d1059201e12d824f100d200612c824f1001201e12c8806842f02cc056834c83af0ab40eb8216916302c4126488f8aea3c6a437c4090a75211611085b5058920b610e8712904f078412647e9891a15623b0c2411e31024e03c80928e63146c276472787a23c52390c4091c811c2e24484be8ddf01d445a42b184260ac236fc61f0d3a1a7c391871112761602168c5f3056509ae168826a8db3096467946d5904e20b22d9c5b31b311b2629d8e248cfb0aa414e467b8ec2007233ac1c31bb5099607982648caf09544d54649896a124a321c92d117e246a31cc4870971150e16b854305090ffe17381271ec209de2b5829a83bf0e546f240ef950e0b941748a9f01de2a4436a81df14b204445598ef9147e07e411a8ad3055a195c47b41df953e2a1c1ff80ef15221b645768a9f0daa3c6433d8675150e077c56e827715c21b6430986390d920d84795463981de2a4436c8aed153e1b5478c867d0c9239dc0468a3f14663a9213bc0ef15221b645768a9f0daa3c6433e86430c92023413383531e5628fc5198eae81df03bc1148ad281df03bc1158a590db22bb413b8ab30c72343432bc20d157d18e61638a59035206bc1748a73030a09e437743ff83f23be451f40ef953e094c17482e51cea2b8436c8aed04562964261822915a609dc55983ff146603bc7568af10c961c2c688427785ca0b9c13b8e991d2e2b9c578865714e50ffe1ff86391a1a082c55f463985d20b9473a8ae10db22bb41158a5909862a7c53980271d5a192c385825509b90ffe36c8aed092a2bc474c8ab31df203be17482e51cea2b8436c8aed0456296473b82f9150e074c51f8a3300863ab432386b10c720d0c07980ef07fe2b9c7208a728db31b641638a9f035206bc174822d04722a4436a8a590dbe2acc74c8e9715e229cc0c2827f0ddf058445846df94b20b1c17281a9035e0ba41568abf041a3434539818502c222ca36cc23715a51b56543824115211b26251820f097a12fc31885208d8f164c25f466599863c5a331cb3716ca05945b845e191ba27d421a89ee8ae3075403b863889c737b4340445581e20f3c1d7c525075d09ae13085610b461c84344869104d50f6621586ee876b1b7c36c436f9f5204da18fc1cd013e062a108c4a30651007e18f836f003e0dec1088d810ab5084618f8211003e14fc2fd845d032606742f888db112627747cb89e6863f0dbc108845d08b60fc44ef415582aa0ed2016c02d063d0dbe22e845713c608461b78211003e16441fe436f8422007c319862f0ab50d16084899484230d141088a30868b0dbc108834507e20dec271434587e20f641a2801e87b308441bd892b106e0dbc1f88211138a007c29f85fb032606742f8889513e60184667436f8422289a1b6c52d0a5e3c3a1b5c4531c590c8e0ab85b705810846108801f0b260fe2108c4590646084436583f11409084619186cb06220db41bd836b034e11ec2118577064602cc0da81b3003e14fc2fd85f10af21c9c36a836f0cc60f641988a4304222b0a1ecc53f08aa0f641d383ef0612181c29585710bc2333462d4663866e0cd456f436f8bf611640c9819d0be21b1c447436d86d6069c1bd847b0aee06d400f845506de0fa46bc86150b9a154a1a2c4430ab50c8e332837b06d60c8c1b68371068a0c042b881b508aa007c6bc849286db181c1f6836c864706d40d9845506f6185433182ff06460cb2331c3ef08220dc21b5c6c90cc6007c39883e307d20dac2c98457003e282c2ad845719de26e422a81930b5632e430a88e305ce1fa44d4436b8d920ff433186090d921cc41f1836b06f624dc75482ff003e39cc2294731803e0dec1bb85930e611f9e21b8df510311b2633183f106f61b24221847b0346045c1f1873106ed1b261f8855b003d198e1bd86630da613ec36583f10a05198e364837b0e620ddc19186628e6313ec281466386f60ddc1f487310cc61b2400f84550fce185426a830109251f9e0d4847b09723a04666473187fa1b2622c84571451198e00f87310b26198c22c8a048cc717c40ce819308b217ec00f853f0cc63dec44c466388ae17c40ce819308b217ec364848d07fa2264083810b003e14fc2fd8459032606742f8837b0afa1c9c331813b1a96017419b88450fce33f44374845839e11ec1888cfd19562b042ef81848e630dec369866589f61992364c9d907e2223c4ed86c79f1a25e2332cb5b003d178618086c6876b054400e436d835a0db421040e1839a0382033cdd305dd007e22b801f00ce1164500430986e20dcc30681b307dd007e422801f00ce0ed42f0830306121b422f0c45b08ae0dec1b883e313f10ed64228067003e0dec36883b505fe178400f86091d520dec42280670da20ed41f482ff126e224430484230d92019c2fb81990326115c47189b909fe14f44c3825f1a360b3c3988664926f106420d86091bf522460ab8d9e908b117422b806713c520ae22e845713c51b260338a3086130ecc27f4067803e116c18486c91056019c4f5482b86f61c0c22d89fe80cf) (ReplayFast.packedGroup 6 0x54007801b003219ec3d282ff06020c0c3b88115028606e40858bcb06b62f1a049c09106ae0bfc18083031b020c241aa409186ae02446c08093081e0d563d187710f4a006c00a8019001e19ec08a810b06a90246222809101270f643d240918f2e024418c87a681230d4c1ab8a1514ba1ebc17f83010606322c2388c910f4a11cc21684030122024a1abc7b106ae1e94215847286af11a421b84910aa60d5c3d287af0a820fcc1da84610af20d6430b845d05fe0c0c2e3872f144e19ca2bcc2ff192e11c464743f38f4a1ebc2a0861707e6028c18083030f2628a444887c30b42171c39a87231f1d11a616b8784886f168423943f385fe0c0c21b8e2508ce0fca21bc7af06ae1e9421b843108d21bcc39187870ac23e3a21bc4370f4a0d5c05187af06020c0c3ca88910f8a109423486f30e4615f221bc7af086e1e92239c0a306020c0c3c888910f5111861fe84458f46103e5168f0a87b3103c3ab43578f4a103c1ec8445003e0dec24885530f5e0bfc18083030f621ea430b85410b4211841d487a71c4a0c243c387a30ac20d5c78f446185fe0c0c2308c9487b3028c180830307b21ebc21b837b0922154c17e82ff06020c0c6418c870f520ea43d183090f4d111624885530f5e0bf41808445086e3202222c4910aa60c0422282ff191a11861988796888b1ebc21bc5410f61103e051830106060f664488790876b0c0464c84711935087e40d827283771a542f240a38f5e06ec30b82ff0606087c05181cf0f4a1ea42a083b51c4a1e9c2af83d90dc21c8c2bc40a381461dc210fc7af03761e9410f87aa876b1ebc0dd878704d61e1210fc5a30396087a092c125076a0f62051c15909221acc2a987af00360bf40078303014611440dd87a90f4a045465241bb8d661ec2051c6b30146168c3d840a387fa1acc3d782ff06020c0c21b80a30aba181c3068421083206b421181bb06f211c478e840f0d661ebc3d887a50f461eb430b854108ba28c47ca443786020c0c2ff84730831028e35987af05fe0c0418180a31c0210842118609037628bc16587b10f4a1e8c30b854108ba32cc2e382130e3235b43bd84f50dfa1cec7128a9e881f023451787f90a42136c31181bd1b761ce4335878d0f6a1e0c22e84f50dfd06ee0a086b30f5e006c00a8019001e1ec43d2874d0c2e0b4c2a081bb0fce19ea051c15909221acc2a987af002a006417e800f06061b74051840f0f621e943a684370a8211147038c88881f0bfc18181ab07de06bc230840e8dbb0bfc18181ab07de06bc23086dd081f108c207861509de1bf635987af0f621e943d386170a82116c7dd46dd87fa38cc78546b38d6628541fe46b38f5e0ff43d484590b4a214c359809115861e9421683e18f2e1d343d281590036005400c800f00de19ec08a810b18b902461bd82ff06060e6c3d687970c3e28c455986dd0d8a0f843d38e250f0e158437e809095871acc1a9885307fa024e3d2877108920e8417080928d67214c1bd87a90b4a11641fe87af05fe0c0c55f87a3140a28b43bd87ad0e9a13cc12b861f144e1aca55fc3970f45214e3d483fd1b021ebc311801b002a006400787a50ee219ec21682cb10a52ace30f82ff060628c437f8a278abe158451387a6824b0ea40924a9f8ac21e1a548cbd107962efa1aac2ff06020c0c5e58bcf06aa2f1a517c2ff060228ba545c1cd013e2182542c00f03b51d1e0dc81c10e8d1e3617f83030abe1e32539c0b1104d29ae109825f1f0128a617f83030abe158451440cf8c9a033a52ec45b08b21ef252cc635073614822bec62105fe0c0c2be8ee70f1b15843c64a2f81660de238ec61d01a11a0e31382550a21029e05480a7145d153600d80150032003c33d41b183621852132c4990a4e0994341871d0a9929362b5829893ef052c15e43b188b611641d848d593ee2352521c20303e928fe24b8680946313cc2788a2f8ef628143d147c1892e137438286808f1b1e3471287c093ab073400d800f013e04644ea4a2d85fe0c0427d839506e128ae1cb8ec086b70d6c6fc4a15888628523c7c30106061e3c448879c94531e2c71287be944f38943c344698c4211a250ac30106063ae23adc7730eb61dba222cb8916c6031c61641cf888a073a502c50705fe0c0405e83788eb71d6c00a82fd001e1d1c037806108fe18045ac83cd165518061e483c5164d11fe17e830316522d7c1e98b5683bf0bf417f83030f521e8c3d383a906323462049c00f003238cc049808d1bca0dec0ef801b002a0bfc181874d0f461e5c05481c708fe1e9c712867b1a821e1a23fc1cf0f52124417e82ff06060ea418c8c9118fa0f4472a8c94839f0534700409383be073c7198015195a06346dc8d331c0e024c3d487b10f2e1e4421582cd05fa0bfc6398c7906662d52049c50b05fe0c0418185bb09d618043d487a30f2e0fbc3d383a9063231dc6488b871926322c5ae802108fe372c04947b383960b34674477d85fe0c0405380a90ef91e2617f83030242048c3c445eb817a17aa3c4c7891c4a1eda3bec7b30bd61df2396cecd0e5a040408b49fd8a6e0eea4bcc979123117be02785ee93ef0b647ea48d59faa235471f421f859a087a48dce111ea516462c88636910b221448d49eb8c2a10444ed49e98bae173c30a49e786c23ad24edc533078123e612988f891eb23d43f949d585b6))) (q (ReplayFast.packedGroup 6 0x1b862ce82a88dbb070c44d46019086109c41d442f8c022834500842f11c5180630088e9084e2382300c429086a281a212c42508661f7a212c8e1084a2372067c1c1019d15e62bc85210966180236bc62d1bb11b4e0e186231ebd1b0e0918eda8d6713cc02d43b98b5e0ee4787405780ae3c0a2cfc59f030d1a6e736834f09aa179a341c0bb003919ee1068d0c8ce716ac2f140cf8152048c0308301019d199e170818c807b00f46e4400f801e23da331c00f1c051986007882c8c93003c324402d801e00b2196c00f065905560078154809b003c026409b801e026a32ec00f1ba119560078b608c4b003c5bf4565801e159230dc00f1b41185e0078e368c03003c32a45ff801e3d3a0a3c00f028d079e00781e689ff003c27f45fd801e37ca2fcc00f1c61171e0078d2a8b43003c70b459f801e377a2bec00f1b3515e60078d4c8ac7003c389454d801e343a249c00f1a0d12460078cba825b003c096448f801e32ba00ec00f0039122e0078492840b1a7434c868d0d22081223fc5970aa906c60d781b086131874184401b80d2006a239c4f30d0511ae16e8dbc88c7071c23144698c463f32230c4fd104d111624c8726886f071c6aa415182a223fa20cc01f14f5103e00f8aa28807007c57243f7803e2c2a1f9c01f156d0f8600f8a9287b3007c53043b5803e2c321d1c01f16010dbe00f8b0886bf007c57b435b801e355a1acc1b9103105be0e1816e86af06f47d8435581661b4a1a0c01f15b1039605480e4861b223c1fc4309859a34c2092c56302490bae333869b05d50b462d585e4840b0b4414840e58c46034203fc00f01660b9c0978575040a11947ec807f01c90c0e1708d4886030c6436186d706be17e479b42ff821604344614115822a36ca17ec8bf1e510b7e2838fbc840302cc72b41df87a60f3463241cf834e06b4050818683770b5c474416b801e16c42da8e3682bb13140a1c0250e49029e3318b76814b201c3f6409181220b5c16a88f28123266416c88c480e324b4442405b8c4e3b2200dc1e300b5003e00787848033070c69c8ef4802b1264186400f8036005400c800f0cf61e5c038835501220054007815d014a050c0dd806f0c4e3b6405387b90f121dcc319892b1b46112416b87ba814f0294007801b00e2046405340a5801e006c038879702320d5417f830106fe0e340528ec10f45029604882fd060602943a7415d8f2e01c41aa838906b2050e04882fd0b3a08041998c48814f043404882fd06062f3c5d58597152102962c9835a80e302441a083f108e20294038815d068211c40528091002a003c0378071014e006c08c83f103be1e92038c3550122005400780710c4e0fc4248801b06020c0c44884191c0209d4303859f0356081451887a70f2217f43c340a58682024423883f1014a073c0ae836f02850576007801b0232024417e83030f361d7c3cc879d021a0ea45d68bc117a6165c1e88bd48287003c00d811902861e9417e810d02ba05ac030875107521d4a0b5c6011655057617e82ff060611fc5e383331781050e0488491091e122c3b187650ece0ea42ce816a814b003c048801b023211c41f88491091e122c18183a305be050c05287630eca043c7788767142a15646fe876a814b02441f8837b0e8e042418487b70f121d3c22d813700c202943308b2b02ba37e2184c10901220fc41ab8a15076a1ef41848750876b0c0c77887a886af124417e83030ab220946fe83568287024416f800f003604641f883030f361d7c3cc81230e8e042477881370f3a1e3c32e8a1502860b3c33388190f410e8e238879706df1e94053800f0122006c08c83f109220bf418181df142a15641adc59d0da90d061a0879f06aa024400d800f05fe0c0c75187bf1c4a15a43c5876902320fbc09081ab034a06cc1ad836f0eaa189c12e8d6a86df0d547e486271f161dd21adc76906aa0054007805d00de03643138ed91b463b843ba435986aa18946d38d5f021a1e221a0c37b06aa142c1ac83a3140a0d021acc37b06aa142c10f8f3104aa0b54164839d140a1db44ea877886ab0d543d6435780c21d621aaca85096e02421a0c749043d06ee04882fd05fe167459f81bb1681087e314877e84030bf417f8c47066e314a0ddc331168905ae17e82ff060631546258333168d050e0a281410f3a1dbc0e783f4822b1bd41a040a785fe0c0451540a38ad60a72049c61b08d5024604880930ee102460518791003615340078159022a029c0e287af0c42024417e82ff06020c0c44887a5089a042c2198bd317860fdc1e58e251f3e1e1a053c0910f550296052877c81270d5c0518791126a0244248801b05fe0c0c10f40918036005400c800f0cf6024c17f8303012238941ab80a30f5e1e443d284730f0e16b40dd84590ac204843b881b9021610b40a181371bf2196c32e86890cce0a440b5825f058e080416081ab07de183451787a3015608643bd409385fe0c0c0488e2506ae024c22487a508e61e1c3a687470ee2116409080a702160dba049c797002a003c037809306ae028c00d82fd0f221e943a681bb00c2045416f860102162caa184c42d00c22caa16fc01b001e04543ad409381220bfc1818e2506ae028c00d80150032003c3c887a508e61e1c33d8121012606ec3b88309085a2afc1f041bb8b5a18bc16f8449037624d2184c47308b2) (q (ReplayFast.packedGroup 6 0x138e3138c1082a700a472940b5816a054a0a8c5af02a112a60ee84a887bf0094271439b898a1f021ccc1c31db50c1e02985c48403014c7a1415787be2462098c80111e90456262830681bb0e2c08a40d384b21492057c5b31809014e77c8053073602bc36b849f0c2638cc221831108921fe40e880d3096e01f43b588d7138a2724175897281a7014c1cd8818815f014c719839b015e12c42c480d301ba1dec0718735013e0cb422840dd8af2034e02980af096e2964069875510f1034e0298a590c260e6c0e880af096e080406e859d0ff212c46b0858907e238cc019892509ee027c04e80d308a21c7c0988157046a23541cc40af80a60e6c05787b7015e15e611c84f780a63ba40248eb2815f014c719839b03a218d452c8b9909ee3be443c80e7042e027c057861f0afa1f9c2bc461f80a6296424f84be87f715f467a405387f6014c2b5861f0f56027404c859d0fd91eae02987ab02563acc67a47ab87f6014c30f87aa904b360c00481da9037145c28f81b08fdb124414d43fb8c3e1fb402982a907f5187e40d805307fa15ac31887ed05ce145c0b5861f03b5206e3f6881983b63be46d2478d87921e3464347af8c62144c3d741f38a26146425281f2902b129414e480f8c463e923dac7b51e623d3444d48078ade0a723f6c4b707f91f7e130814104091f2e6268c5706662d223a1c2291d9d09ae135889e80a70ff425b875507fa3be443c879b0e861d54029439997ea0e643e54101820206da3aac09d03b5112e5438a9903f228f21cccc37187a0cc461c405380a60ff20e7c4d71cbd014e77c80e3073221e43cd851f19ea073c02987ed0c2e1d541fa41cf83e23be425888790f361d5c19687df100e3f240ed8d0d0896073a403c45312f210943ffcb49180207e45f247ed843a35a2323c0f30c8d1f9e0a884508fcb042c4c147df854a12dc15147dd8456347c2ac45958c4a16546a3478b99121e2c642852c8faf03fc3af47cb9216093c49f47c78caa0d5a06ecd371e56364a06bc0dd01ae06da3a1c6250ead17be16c8f30840325443a185ef04011f160908f628f871d3c2ab473b824604ec180865a8e131c246714307892e0c1c26e44a9950e12a2098c73b026110962128a0113de10b447147bf8aca05aa3dec00f0bc51eee01a861483e70b9c245856f0a6a07ca1f5c05707d606da3dcc62d0bc51ede11c80e284d72284444826b110d1ed644f8a0b1b0a284a3d8c21f13951ebe29a86168f5b15bc14d47ab8b3a09da1e7c825066e209419a8c7f177a0f3c63e47a98ade0a7a30fc00d0ea50fb61f683568b03187c2c047a79f06216408788708b43168416242f985f20d5a3d2c5b10b6a192204dcc4f16960ccc62c4097812e026a3d1c5b71e951e863a785548f3f336c6be479d8a6634f23cdc1a9036a037a3cccf7310c622a22ecc1cd030d17462e885d88f2f036c06a81b680a301440fa404d802201323cac05706551e4e798890e8f2318ac3a6478f89fa0ba4318856506ad1e361e9852c8f1714b41eb8c888f13132c2d8848a809b0024026468f9316259c34789948f0f14cc3a2c0ff1a7917662ec83568ae715cc1e983d518a115ce62683d718d515be2b9856f091505ee26a835682e71d140bd8173026116362c6859b06ad1dce3b9878716a20cc45a74787866a0cdc63747859bfe0e7a1fdccdb07f51e0e32a85e68eff2cf461b833318711df658e8b7b06662df23bdc1a9036a039a3bccb850196031c5a947758c56178a026c013009905fe0d681a7031105de0bf8177036d150642088370a82210a098c131036d1dce63a8b53066631c23b8c5650a991dbe2e9874e87d70fac195476d8b7a170c60746bd8d7a1db43e5810f0f8d1db6085810d0fb91af63e8881502121f9235bc4f10fd519c6051829d094212e20e9c59d098238cc1fd400597f22f7460181d3093a30140028c008c8f39e42b886468a4b1ffc12787f0890b14d4139437d8d6e12141bf837c890b1adc4c983891321105620a81b08803248417943c3865a107a17cc32d078505ae172816b06ad00165fd8bff092a130c17c84010a4a19c424286bd0c7e001235bc97d12ea0e0c4bd466f8d6e19ba3b5c80f10191cde1c48dac8e1f0e2c10f46f189460cba2e4c37f06021c3a202c10d0c520b5437842258b921cdc2024153844a054c6da476986ae015c4984343804a0d0a3b3c4991ab9154e13e8ee282e305c40db452d8a5a154c5ea83d11781154e1e283c7178914b63eb8bd6832306f40c8452b8aa6117c295852d0a2e147c1ab445f9a2e154a02bc45f00ad167e22f859e8ecb117c6e7476388be24da3b0c45f13d51d7e22f89da8eb7117c4f4475988be378a3abc45f1989199622f866487ff117c1ff475588be36aa3a9c45f1ded1d4622f8c5a8a67117c299474f88be35e23a6c45f1a851d2622f8efa8e8f117c789453588be14d23a2c45f1c2503fe22f80fe8e77117c3a244a988be12a22a6c45f0a991ce622f8cd28e6b117c66b472f88be332230ac45f198d0d5e22f8614836f117c0db4067837a0b2c0338d5285d706f416a82eb06ad0f0e22f853307851c9e24484bc8e3312242ab41d585420fea003c07703aa010c00387608e27164c34a46ff8d621b3474846fd894a290a37ac4a509790ebe7688350868703242714005868600141d746f3919e23c2361c1c30d85) (ReplayFast.packedGroup 6 0x1b5c11c880511ed026e05180010a26146c31a8053015e12c4061880501361b5c27385650f7e1ebc1ab8a4d07e20cb4067c843106e20a440f8839024a20ea061c239000102be00085130a36014c25f8d0b015e201436b80c31ab6150409e40c3900a20ba057c0011a16014c1198733026202bc598409b900a112c3f94001800212dc05183f109621b1c31a80530a16026c1bd83950a2e11c410881150186112c46988f10ffe1d5c1968c6111f223cc49a8781098623fc49240c3819e242c48a87f310d2244440580c30382018439d4115811a08ac39980530a16033c09888d30ffe30141e88114819f242c48a87f310d2033c48840af9016363204dc001096e35c42dc40018002028c290839b0a2e18d4029809b045211c4057823b0b6623dc5a68b83018e3012057c55b0f8616ec0778a3314aa2a6451e8acb151e125c063808e8137000405185210736145c31a805308e21e0c057855b0b660a0c47b4001814614841cd80530a161c2c6f383f908e2257c129848b09461f2c04d877d101604c43998ccb043208a4654877f0002096447e439b8c6a014c676839b119d14860518635046a08ac32385210a2e11c439980af0f06156c2d98c6b17d231b45f78c450b8609044a940af95321f0c2f480ae8a4307dc3998521173201f44878bf71662300c5f5887b004a13142dd87248c8f08ac399805307f212fc09883db094620722dcc053119d0e6e02988050a4233b4417807d121d094e4458d8d139e1b4c4d0423b8caa33aa0e7c3e50ec1055e4178253127d0456405884709be045206ecf5d18da170463440d3857616e2051c3fd01a60b9c52680a30ad6049c06e81570a2e144c482415787fa034c1738a4d0ad6028c09380dd0a2e144c2c98631096e073c41940dd8c6205ac3a940d387fa12dc02980d305d203bc225859315322b3c43287ef04f638f455740d387fa12dc06e823b01a608c4399892c81a708ec1fe84b701ba0b1c029850b0c8e13ec27e851701a60e6c0ab882d168a01843fb464787fa12dc2c4823b01ba0b1c2c984b10c62014c28585210eae15341bd832d0e121fdc3c9882d00c21c7a11dc3fd01ba18c42c487650a36144c3b18617046208ec323476587fa12dc2c98c0501ba142c5fb82351a1a08a45c983d7120d1c2647882351a1a076c1148925001a23ec3af86d48737234c47882351a1a08a424b8805124a1f543848922839f2fdc601850b04520e6a06ec3fd039e1d943c280dd045a1cca06ec4b700a603740694785845a1ccc40047658a26146c2588bf5121e16242a6816b10ed073e1fe84b70c62014c2c48765120a145c0b583570f0a23d40ed81cf0479241625b80531ae204c23b2c4b70b12164c258863100a6300c5fa8b31180a16fc419851702d615343b2887717e209ec70789049067300c6028bf50b7e2cc4029890f17fa2e6466687b91066055a432c44b05d22a6451e80d3066e21943fb493597ee30145ff83cb108d24c66078c0d0b7a302a496c05302610e6e487839a919f04c4467492b80a61fca400c0531001243e5fb890f1661249658e81f916d91fde79887f691f7234c47d8923965e07e45ed439b96620e6c5f548f79ee21f3a423cbf71662300c4238bfa90f723dc43b8e1910f623da467cbf71662233c5fe490f866e2ff2483cbf718062dbc47d8bea903b2fdc5988bdd1806202c5fc881d147d23fe0148e9a91f700a42628e9a86171c1418547f184f609fc5d2464797ee2a645988bdd17fa2dbc5f582f50a6614d401280431a522ffc3238bf081a7034c3f8486580c2219247cc533077504566018bf7022a2faa47bcc3d17be2cf45fa8c371886010c0668fc28fe323e43f8486584a6219247ac03703b523ce5fd8be303f22d0a478cb4b17ce07e460148d397ee2cfc0fc8be081bb24643f988fb10d2018406e48cf866e36322dcc4d70b7112ae02c84aa917f040413948bb80a60e7a20ac415036d02ee1bb80bb1b052016694880517f922ae3a3848a8957257c1948f0909560a7214cc56f05311f56012802b16451d3e0e187d48b1f163c2c2854d0e9e15621b8c4ff06e1221616482d7137d21ee4e8887985b2235a43bc969136625fa438c76309d921b64fa82d71305215e087810d10b906ee0dd88c305b226323d5c65f032106ee16a81ba89ef06ac27b478d8af2042c3bd415582aa108220ec32d0839093e42b825b049e21da080c0fd02011e2e3d5852d8f1614b41ea878c8faf2e5c1e28b9c882b10543eb485982f60d3a429cb93180a09f45f8484982a62faa416cf3110d9209e44689770212236240cc5591f4e1d3a0bdc4d102f51fe61c489c487573ef41d547ed89fe274a1dec409077916be2d7802b00522d923f3c109173d1d5646987548fa725cc4c089888f8b1fa4276437381f63882041c37306e238540d381b301050e3e4c48813071e261a3e0c3611cde3c821d5c3ab06ad15e62bc825b1155111e223818c8003170c0b38000897b121c25e47ab9226096c4f8477b90f6212229ec3770c1a182429e84fe8ed7303c5ca83d7180d1d563e989ca8e6b122425d471f9e62241c49187c510d9187e6028b9307ae2fda309c25b141106a60d481848b8b13fc1bb424d8b8e09322d7cb73004e2e5a2bcc8ab049e22ea292c56f0c3511b62368cbf1cc513de0d2818482d718c40b54343866e0d0a067c381019d))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc21083a509d2029425c8a691a2e128425284a3035e083c1168d35078230cc13a80fd100e09c21e0c7fb101a25ca0d7c2e105d217e43ad8ca8814b06bc11c817f0eca06bc17088cf013e05fc1e08447014a1bd41244447835e0b842f4818119f6027c188817f031216ec25e83a5084233f424243c1845606be686817f03b600340d788af078106be1708447035306bc0d4444782fe234c2c282e1031a17342ea85db06ae1d1c269800e87830b841e0862b088e181c306860f0ace1f742f1444785c213dc223817f03121c9c7a043c185c213dc223817f031212ec39a84a10782208a050c0a1062505fe0bf839f86220c9a0bfc31102fe3be4224417f80a606240bf839f1a122092224c2e100021654385855702fe13ac170805303120e7c143cb990f7105fe22482e106220c9c0bf88f509a905fe170844909f605fc18886d70cba13ac3168287097e379c25183791dde33f411e465d89d618b425b86250b2a1dd44a88d511d1600022f3c837071627ba0bfc4fb09d618b414382e10bce199c249869b094605fc1bc44499ac63434193c20d12690c960298d4f060701cc000418b80c21fca0c4c1890fde062c317844905c2199c3c188f48313062c22486671b020c0c3f7818b08f218bc2248865050e0b8476580a10312179c34d81ad0cba16a41bc8327064a003c1fc48658fde112467c4849936a0b244c143039b020e840c5844906051fbe1708449031608e40c646ab8d560c3a341c68310ca1fba3d0cc0316de21245fb418b831608e43d082e10c5e112438cc5e90bce1c64249418b9b020b8422484791cfa062a3d0c5930f41062e01d818a8f431124170862f0bd2179427485a70edf192468646958b2e1a52272c62d0b961394289876f115519561ab86550f41259e0c78e2d1c11257e61d8c3f18823adc61b464d84ba0e3432648bb8b3a353a1cec8bb073910de12e86df086d21460ee88b08ebb096c179474182462142326c1c100c2188c6b780d0860302a43a083010c99039e77c80e681eb060407a46dd84aa1d7423941cb83961b724a8c5170e721f0a4a2c0531ef124de3b884b88daf13ec36b49358406083c000493388e222ec758452b8b2614aa1c3c9cd105e0e1c4e14925813e01d2242cc13183a30945cd8c2309861212491c1d101660e5c073490f93e209544a3490d91ca0e2447146578cae24ca483c25512a52416313839891ff11c445a48fb80a63f1a47bc3e70e891db62e0876d185d23ce61585bf1859034e29a80d306ad085e0bd821691e3164c2e448d38e6a155a467c6030c12178a2e4cd170aad105e1b18089082e06c2055c0ab0b911c160d781ad0e0922fe4728255116d1b263648cda911b014c260470581fe1c1243dcc4d03be2eba407c08906991d962c984c0882f105c1a747058e8a3e9c3ce44e18b56359a1d7c101075d0ae615c8764890b1254270870519b10ebe45f8fa70909040e08183ae8827014c40780e2875f022420983ae901f3d9406f444182c61102237c1bb08de261c4718a0b101e226a2b1c1e11bfd12162b1848490cb0f441e28c2890ab34b40288248906720cc73848478792312a419c25d10a920c622b845b08ba285a20dc41b069920b6275873c903b348c1714119806a0462401cbf117ea09e45c94801913a09743e746018c0220f23ffcc9f130d1fde2d98c448fdf309c1e58c2c8fbb13a43b845c5810a1712016ce69005908ce26c82328b9313c42e447d5846a1f72003c021000d1a6e040869a8f7b18ac3de47cb8f7e059c0b28b66831719740c547bf974e31040b18b78857f2fdc5b78beb1662301415f8bfc85a318bc22182d08f2f07844af479583c2091a3c9c98d059a25aa3c4c78905851e161e588028f0300ec30a477f97ea301413d8bf083d307a414e477d93120974409477997ea301413f8b928ecb040413747639086097450843bf9d8a05341df45fd83c617f23b0c00d1ea91d4e10d848e8ccb20bc12e89cc882b0f9c1f2841485bf37fc16f4647816e0dda2b1c2e504dd129e10d835a85bf191c16f41858cca0612016ce9d005911962328794817b129c05c80bd065509b62b1826d06b51cf62ce80af841a1302051c0af0145020e73a80828c7318e4276473b8b96174c3a8471f87ae304a1dbc563076e0d6e1ad82468e1314dc4a242bb8a660aea369c1d110c11a0e60a8c19078e305a323c4df0e7917ae68e83750bd516e663383c919c105f60be89728b37079412287708acb09744cd4541806a328408980f7057903d6650880901ea03dc3cb4539929a095450443bf877e3b1424483c28a6f347402c856319fe091a290c09111aa094c29644f98b3618da26ecec71a4e03d414f44d5835a069c0c2444b8492158c123860d0c120d6c07c84f8857f126415f440b88160d5a05bc0b70d05108677f8ca7139905f616a88d682eb05f40ba81b68837002c727440b895214221f6c4a10eb50aee256840b07da0aea1cdce05196214e470c432989220a7a185c5ab13f90afe03b8342857714cc1df428385ae0b244e0405f911a243402f883084a73afc29d82bf057a14dc7ac423b829a106a119c08b0576089a09ec4d51a05049618584dc822b0cb421040c997ea2cf40638b788187124c2f140af8ef2032c0668b1e81472dc460480c91665026e194832b090e3a7a000c001013612dc289851b00a6) (q (ReplayFast.packedGroup 6 0x69c267815685cb0b94165c05305950b9618881a706620b920d3cb9502ae199427e81a681970c44165851b019501be0ec806e834f2e544178157047208b45b48249018e0ba2065c337059618d40298b95177236bc19881a7105e055c0658de916d10cde1658053172a0cdc5dc8331070a20bc06581571c1a2da219bc51b05950cc65da833706622c941cf893b176d0ba60368b2485cf3be459242e5976a2e5441980710cca0cdc1988b2504122edc6ff8f2a85971cf45d342c381de0b2a15ec109174d0ab605882190f290a9e10c824b0c1202d2131c21904d909060e08d391a95052610c82bd035a052205ac219016a0b0c0a781d9003a06d60f1835a835310bc0dd8c7a826325141d241118cea3bd2077c31101de0e0c262822b06860ba454381dd036a04c41cf883281df03bc120811105ce2b2c1728239035103be07782e7157509061c182ad05d20d0c15388328223084c07784db02220ab411e411185ce136c10980ef1532098c046811115762a1c12082e505d229c455782790b09098e11e80ef81de2a1c0ee826307060b9c11a8343046e08a41ef8327060513161738a8e87bf0b9c17487fb0f9229545388a8f15960434084815287072a64173c20d1cfd098e131867b1531098e15683431d2e03bc17a82e705d208dc33d8d0d1df208a419387fd0ff629545658a87155e2a3c1318a3c86873be43cd426384c6001a181c053060506a616381a90979057e0fb815e83f3027c2c585d883af0834370415f9b1a018c03287ce82b707e47e141318262332c0384125841a12fa076c5bf092a131456d87010cf203a429381d681830c445da404187063cf2010c077092e0d0c17a84c502be056c0108725024a1a041ef86190d4e030433c8f1909e6144438a81a101da01042b842cb81b20b2a226c5c508a611341fe8ea70c56174433945c588a617542e68ea706ad03d615680f48b2b070c3ae4217836a085a0bcc62f0b29024e218809282e305e415681708a430b1c290459b85d2166a0e7c1cf0f39049624b8124812f073404b45c1873e342a007c00f1a7d16562d587cc8b17051c79243b39bae00720abc8fb02ad07161d983f481270714049456780a60e121a5c34f0b8a0d2a2a0c7cb0f7e2e040b08bae849b02c41264509905a142427589cd0c4e029446b81bd0a82096c7e3890b1aca2684445812105de1a7432f8d9d1389150611b8bf48a1302940be442793a2109c4e444c989921422286c0b10bf1142e0e182d5117a0642249c6270c3a2842066c50d01990eae1b0893286a7124c397418383061cf45d941838a822f645d1818316d63be459680c706222f1424b835317660eac743800307bd0eae199831317910d4e18883270ace2e8a0c1c0390a822f640c18bcd09862e8c77c8b2d0a162f14012849719ca08ac3808125172219e4358833310962f2476f835300b22e320c1c0810a822f6477c8b2d0a162a0c01c8bc5064e08ac0c18bd10a3e165425183610e1212fc1d5858b0001165601c854117b22f1477c8b2d0a1608ac5c884c5092e00945e48333024915065d1854103ee159e77c8b2d03f22e3445d8bb28a83150411c8b6a8a830e7c77c8b2d1746031c4954183892e060c0128125098a08ac5c84183866e3be45964087899a10240c18087002e1d7c2eb851d1cb50fb653484b907da3a12250c8850f250b2e79a8e6b0092012c0bb429b8ec23c5a04ac09500ea062454a405183660a6c02840dd92621db447940a18cf6202416580dd014a1e4c3ea80a08597029406e80a10faa221206ec0dd046a2fd2050c0dd046a2fd401a8dd5045608d405089f70a81028611a80dd0efe08e4050896d059a0b2c4cc88c5030217a2050c0dd006a128446a81810142372434144a1847208d425085e881bb159c06e8809014a1d8a06ec0dd0b76393206ec239046a20240c080dc8acf0e7c47a44a18302159a156ce510b2a08ac0468d6302221284543860b05ca1814174867b046a179454c8acf15762a3c55785c104820ab449e45958cf62b1a2c2c2ad124d0a9e1cf8a8703ba0b9c77c8d63054e0002250c22b046a128411c82350c0a164c2ad8719014a159e74e8e4881bb03746228c410b7a310a122c21b048a18340ec861a8a9b0ca414f809d19e9052e17281a3035a052c3c0454b805237aa272c4e50e750e6e0a5839b0579135e10682a881a7135c197854d065a034c3d644f7807e3be4224414982921b8a269c0650386189c490875c897b12f446882c9118512f616582d512d512ee1eb87668943014c03a809f014a1f1411e448584061bd2224c4c11a9e0002223c31100010f0610681da862708346bf40cd819a20fa027c04f006109c602989f082ff00ec6e440fd8fe230d45d940a585c2029407e817f04e209d631584b5018509c60c483fc82ff164c0bf85c881fb02940bf82e1031213a407e85db0ba6172c13883a5084220b413a8ac50ea109d62a8864884e3027c77c8ca91f9103f60c480fd039a027c0d7cef9082503f605281d9031205fc1708421074a13a40528313105a08e407e84b5035e30cc7c48203041e08b415f8c491fc6318c62f844b0f0906be07e82e1014a13a42dd817f03120e942108313047215dc324852302b2080c11681af048e112c26a41af8ff6304c6128b7517da12642a5802900ee399c38d40fd84720b84189882d0312) (ReplayFast.packedGroup 6 0x3ac77980b5058e200441f8151103e20a43ef8fdc819b097c3d140b5900201f406780c9019a03ac08480b5009a04cc0dd846b097904ce7038036816b01c403e860d016a07640f240b58c12200406680eb0212033c038807d04ba0b544d58abd0242031405a89ba819b20040528763019e070470d869d0cbe09740e580c90266033401b4133814a0174083802f026637540b6811f024206520f2c1e11be2086c30d41cb814a033c064807100fa128410c8db71be20e6c05c8f3509a9033e06782d705aa210c05287e2819f20040a880cf00ba184441f415180e201f40908123103e1e5c41c40cf900220fc313807d002203ac16a8fab057a1a6434880cf1a3a19946b183a10a6e1dca067c07100fa084c10c821d10520504157825f04c2207c0f0829881930044075880105aa033c15e88090191033e114801101d60b54400825d021201c403e8d1d1be227944d5845d024203144dd82dd00ea033a0a2c5ad0169033e400801101d60424038807d0376033c01b82e303b208a413640eb91ca09743f140cf80e201f40f0801109262004067881f1f361f8a067cb2310020184332401180e201f454580a503621d8c0e5800703ca1df406781450a8e0042067c07d151606c440080cd821a0512008c07d1646060c3e2855b176203345d580ef1e76163a003c07d00e202940ec8263094219840d884ed062200442ad85b302da2d346368be918a208d411482f517060d6c5f780eb000d00460388311002201f405281d904c612843308dff03622a2c3248d370cca0e843b98235045237c4124835b076e0b7c0a88805019d004603e8071014a076413184a1151606c43be866103960044009852504de0d6c1148c310b2605b20e5c1b100fa02945458071039637fc0ec8263094207ac1148e7d062234dc33283a10ee507ae03e8e4d0895072e101807083630e7c03841a784d621fa0b6c55b0fed005e00b84a6828b27c412e883681a70e341bf8834815317f4331407180e215dc15484f680e301f415a816d00e213f431884b103621fcc48581c7039615ac3a680d302d60cb44888909122e11740548381028a21a403081a707e22454091866f0671069e15a816d00e206c448587f300fa072c0698911070212c431884fd0e9a0cb448b856b02d624240d3839d123235c426d87b28397069c0d8861d02da1fcc0e382b500e212c403e84fd10aa084c10e82190f1e242419682cd122e36240dfc6910d320bba0d8c1a7056a05b403884b100fa13f412c861d03622154109821d04321e3c414832d059a20ec6c486910d320bbc0e187ce83630ad42ce816d04b201c415a807d09fa15ac0b58829096218c43a6832d107605140d382cd03d6034c69b861d0d9203bc41a882f10720c6441d863100fa13f441b88f908560ea464882251266136c6b840d381de12c431884fd0e9a0cb42b58d1d0bd6167406941a782da0b944218259123d05b677c807d0362069c0d8842300a60c6c04682e505ce3be403e80b11f92090c24981cb05d206fc19b8d6d1b1e084c0b68d448363014c17282e71df201f40588fc90486124c19882e9037e0cdc03e81b106350cde2838754837f06f419b81be866303bc18d8ef900fa02c40298fc9056a07441f880390e4e164c3a287bb0f150c6e172805305ce3be403e80b11f92090c2498fb70da60dec0e582e906620c6c19bc6fb0d460b64177433185d2090c21a82e68487090c45642e98c262462173ca1104b6247a172c2e500a638e407782e5056a01f46b688b1043a12943b842e5856a01f403884fd096218943c78791043a215215ac91d111a0964420424384b623920d8c22b1ad9069e2388d04832b09dc4d5409382b201d409e85b3012504f60ac813d112a215c43f413d82121f92049c55b030501f6049813d0ada188c0d881c300fa0b944878fb5034d01f609e807d121d052608482d51f163b64798819500ba0dec395816880fb06c40e18093027a15b4311807d029215840908f8d034d01f615a813d00fa029445f4149827a195a03ec0ef056a04f40a4809300fa15d41738433085a14e431783570b56090a15ac2b5027a241c50842e7812604f42b681b10c463e940d3407f80fe248a172c9fb04aa252215ac093027a15b40d88943034d090e5018255129506c609e8e2a834f3f144c4413d873e052209bc0ef0c5a1f1a049c093096e0522049c093014a20cc09e8255113a04dc4fd812308b6024c0e1898911ca042416a807505963e2c77a82dd0bda196c4dd86910282190412182b4826f024c09e8255113a26244f880a511ca10141f88538812704f412a889d1312284470e86a10dee04dc4fd83f10a72024c4f84137827a09544c4889d1422387434e865f0386048c09b810d13e1056e0778818827b24a40a484b710e6070c4a7862702ae056c17786a10dee1cdc29c8627128e0434361813c82b70b5c16a8953014a22da0a4c92d0c8504f61f88948819703bc49c836101360e7409e83eb07d211dc0d8409b86c2026a063c14911a903062978aa481772494050404389f6385405d403781820b9c01b8333176e0c4c5d34037972a032c5dd803716d2031c0218b8b040622ec5d34037806e0f045d340438086056a065cef9164a03bc06582e51772146c0d383ed06222ed41998bb7126616242cc83670eb621c20d3c2e51772146c28484ed172a))) (q (ReplayFast.packedGroup 6 0x104018807100fa04e4075813f04323ca40f08093119904fe038807d11a226f44cf8f5303c2223c34e825f0d0e25ac084854281d704e406b80b5018a00c40298041092601c403e80eb03860bbc466869903c2223c3488a6b1e5103ae09c80d7016a031407580308273010407bc13f131903ae0a0807100fa3d4c35086990cd61a441ac8db104263ca40f089a281af02d4018804100e201f442e88871142078479482130432222448d8db0816b031401880530082124c03e80b510ba22840de887f1f56035c34e86a111121a1c335821910fe04f444a85470cd20a140668898816b0484062803100a60104249807d00e2070c177869d0d321a3434880eb01ee084c05a8f8b12d636c44c64137827a01d416540f780fa01c401880530082124c0e180c505de1a7434680eb1ada140407b82e309da08f207bc03100a6010424981c3018a0bbc34e868d00fa3ca403881e301d6027404c857d01ee01f468e8d6d0a02340c04680530926070c177869d0d1a3ca40ee82930c1202c405a82e3026e074406d8289089e06a4217816f06f904de0778615036e00dc0968109130903de01880530082124c0e180c505de1a74346807d00e203ac07b82e3006e04f405a40eb84323644794860903ba078c146825f058a17fc0a7857d1e490316018807100fa0b1c05c84bc8083010403e8071006205cc25e85bb00a602d4062898910fe06f4313812105de1a7432f813d1de9019e211813d00cd02d625e805300fa217447288d11186070c0908fdd04c21a7434c868d0d220a3414881dd0be60ac4794404180fa01c40188173097a014c05a856303c202a479488b105fa084c116860d01d6217447288e711a2236c0e18fdd0d421a6437b86910082362447188e1166a05e4221872d1ed503ae018807d00e202d40f08f29042602a40b984bd0b76014c062898912d606f47ee81410d321a44157825f061902d603e8071006205cc4cf88cd110e04e44b24031836203ac01885bb018a1df2018c1b1006204dc05a80eb03761df42498801021204841cc4137836220040d880eb107e00c440f81bb0efa04240908904806306c4075803100e201f4400877d037604240f08661026e15bc17184dd006d04fe06288e8826f07fc0ec8262819f03bc2c640c580e201f409f80c505ba0512062c169027e033c062807100fa12f44de8829037a188c7eb825d0d3a26ec39184fd026e15742bd8545136905a609f80cf018a01c403e8173097a26f40de8fd70d3a1c8c2bf89b4827f033c062807100fa06ec4df8a13043205a43b18f29027e07844d7416980fa0864038873303ba07844d78e291141033e0628071019e05b40dd89bf027e12dc3b1413f80fa08640de80531b223ca45088493114218240ee8fdd0212048434e865f0d1a0644146805d04be0b1409f8f25011a05a20b6c07100fa12dc0a3816d02e70b7405c416d937622243138f9a82a31544286414780e212dc099c73d0061033e054807100fa267c4d782dd096e02e405a881e818b031406781330152221c09cc133015201c425b80b5103e26ac3138141021205a4046815082670b3c0a081470372042409989ad0c463f5c0b4869d011a197c0b6881f027226820b6c62302a301f476c814900ba1b4c4d44133821206e4167814100e201f40f0813307f2223c12f816d1fae054434e416d821201f4507825d0c4e21040b48ed90292023402e86d3141505463438280828f06f4167814100e201f4443889f03c23f5c34c86910266200479488b10426086c30682af04be153403583288267078433084fd0ade04da067c0cf037a04cc06b8261059e050403e823f028e054442085611e223f5c71a826903361a8434c81dd0bea169436286911bfe20ec1578835042611b41ae873304920dec65182df0e05035e02980d682a30504167814704c201f411f80bf02a21a8434c82050d8a1a440cd82af19e20acc109846d0be617d468e828f03ba1ccc124824705be06b412e8a0313ca2cd4651835c82a30b3c0998fd7113d051e130868b0d121a4c34c82b30bda0bba099c261059e050409940cf84c20b3c0a08071019e12dc01880d7026706e4084812102660a442f98e0a82670984167868b0d0a0a0206bc261059e050403e889d037a3f7434e86990d1a1a4415782b3042617cc79481dd051d033e1458e4a818b0b3c0a082ab05c6033c50980a9135e09844508109024200dc1028e051f56124c0298ab1018a210a054c07100fa0a842b58da9015200c2067c577012502e605882a6815337c40f082451161001e077807d006202c403880071f92361c183806b028e035c28380a902520fd2003c0ef017201f40388031000e07340588fc91b0e027c0348147030a0e5c1f88173019324cc0fc400780e2073403e80b11be207841ff8753000d02e6077807d006202c403880b90312124c7e48d871b6e0174035814701ae047c0648df104361242064c1890942368c0d340b9806203bc03e80b100e202947e48d871b6e01740a380d706f6047c25087b4806300c43be40b584ba26aa018c0b9016a00c416e849305b603ac400825d02a23e2a05cc0b500620b7424982db01d604cc400883f135603247d5812100ba1eac34e403180e202e41048030817304cc00880c9019d00c603e816d048e02e4018416d845202d2099c07d016a01c41148df0819f) (q (ReplayFast.packedGroup 6 0xa417b81e7030a081405b81790052125418786ad0dd210e4353863b0136040c1008afb039e05de77c8a48813700a424a830f0d5a1ba421c809b08ae05dc5824179862207f208ec5f1008e04720bbc47113dd02de0c28205092a01dc22e831102f205dc05b81f903d611c41ce845908ae0d8c5068a01197203ba0fcc45d040207ae35f8ae2816f05e40bb8185040a125422e802905ee0f5c0f38201016e1afc53c41e7800e2a9a023c45d08b6011a05bc1771cc20f9c05b803b197902de07d847102ea0e7401d80b682ef05dc0f5417982ee07ac0c2854708e2115c4c34177830a0f441e383d502ee2ba46b18a7c82ef08140c285bd02ee0c4403b845b08ae2b7c53a83e31d8a27e40bc89fe82ef16f422e845908ae0c4453a80fb03ce10fc372863b0d6205dc1338ae282ef03ec0bb81f883cf00ec66e4177808a117422d8321093a2a2424285170a3e05da03cc07908ba11640f3420580ee08141888aee83cf2a5c0f34205830a126403b820515fa082c58883e302062c1c04d83d11cc22c52081c3e306c20cac418810308f2015a105c077040a2bf40c284990796026c1c88b070c7e0eac35684451629081603b820506660822102c0770052061424c86b507262c1c5888205162a1114353863b039e082677c8a4a840b116422b847108122762100c45908ae10242388a0083fb001c55041f99e2e29020f5c0071551079e22c84571a7507960038a5283c70f641d1840309320f5c04d417b800e29ba0b3c45908ae11141e886e681370cfc35c8f1480ef001c03b408787c6026a03bc239030a078c116823714a6103c5468a9d06222a8403b83d107ae0f2c5548a6f154e11c4499803b01f6021c1d28131016e14740bd837880ef126403b840f02ce2aa4238851b0749078e029873d1535059e0b3854a82730f441eb8a7e8113001c207408593ce0d84042808902720e720e7c45d08b60114199831c830b001c556413580c20134327813482e70ffc0f3857c82ab05cc2ad4149850625b41668998801f08fc00740eb89de0dda035c0571a6d005e029801701d6003c43a89570ef61d3c34e867700d62502007c0b91df203ac02981550a0e248c6ff8d1d03ba061444a800f1442275c058c25b09a5003e0588ef91f92225410e822d03ba363c02981cf084610942d581e3029218ac254800e829318a434781490de5078e3c883fc839f33dc64f825b1191061668e837b04563eda0aacef901d605541bd8d05002105560588201011a3f24138825b02aa220442f88a305aa1ada0aac6270b2a1a74350869f0cbe19ac3888155030a25dc271898e830b0b544ae40b99df203ac02980b9124627c444a86270b2a1a7c38889dd09c627120aac8d909c623aa05cc0b11df23f2403a80eb08a6178405c825b02aa2e7c0b7c8a7068a23b205cc053115223bc5118a21132e17bc30e816f06f602e20aac5e11dca03ae00b8912817302347db406b80ca07f2034c0691041005e4a38017058e02e44244017928e005c0f181e10df9005e0758947030a005c05882471bfe08ac100401780ea02c41238219045a22c428286090cc2005c00782e3059601a609e88dc802f005c247806b00d202c4123822d1162141430486611bfe073c0e884df01520554228822f0f79073e6ff8017091e02c41fa89630bf106164a380b1048e027c54581cd0b1608a40c240eb928e014c0588d170bf100be075802f006a037a057c053015d05ce469862d02e504e623c813881df03bc226408781de021a0e5c0ef1edd06fe0778352837b03bc27241b981de19520dbc0ef126d06c6077852a835303bc15c41a781de0eba0d0c0ef11ed065e0778464832b03bc20a418581de06120c8c0ef081505ee07782ba82eb03bc0ba417781de073a0b9c0ef0f8505b6077817682d303bc438414f81de163a0a3c0ef10b104060778100812f03bc04b414581de1d120a0c0ef02f504fe07787ae827303bc1f5413381de0be2084c0ef0ed1015e077805681ff03bc2cf40f781de1ce2075c0ef0eb1035e0778750819b03bc29940c581de1d2205ac0ef0e8d02a607780fe812703bc30a407d81de0d5a038c0ef036d01be0778786809b07046bb40418b8e35b2018c0ef0ead00462b38754800f03bc03e800700e200440f084610366198427e809309661ea424585350c6a0ff2008c07d000e13f4018804100220134029806f00e1010604982a4800f01f40388031000e010409940178016005a049c03100e201f40498041028d024e0188071096e001a020c0b104163f22018c041016a00c405488cd135e3d4c06b80b5006202a446681b9008226bc062807d0d3a1a84343866b0126267c10c89650212268c2a38669050a03344d340938cd6010405a8031015226bc46680d7018a05041ac89a28063035c05a80c50062014c020849300fa024c07581390372050407b89af135a387c4d285a31ea6116c2af86a10d32068471d8691032d03de06b803100a6010406280b5012603ac09c81b9092606fc018807d00e20784794821301d6014c02080c5016a035c04981391b6203da09cc49300e201f447288e9119a239c46f81c30ac63f5c22d855f11b6389c34c40eb816a00c4038807d01d6234415688cc81d7024c06b803100e201f407581e11e5208644de89b708d225aa075c09301ae02d44d689a508d22592049c0d7016a) (ReplayFast.packedGroup 6 0x13602e804b02f2020453f83c514fa017400f8089002a06c42c9806d037a01e4026408180ba007c0448179002a11641e983cd161e06c403681890fb62382036c52f08ee06c42c98b350b56138406b83e510350176036801e809b012c0bc81e514f22a0424b86b4803f02dc00f845711c6012c0f280071552058c537401f9056012c00f84590326067c2f88457016e063478382c71402001c0a681cb113620f417886a10ca601344e5404b802a01742978559010e012c4b0807480bb041c0258081010e115c4f7805d016f0224046ce890029017644884571372005429f85f70332064c2f88eb90476283402e88e2810f116422b8a010103020422c89c908b6021c4e340818096041c044801508ba116c03c808d072e02044ef408d8112041c03c804b002a116c0468081112d0236044810700f2001c00f8193033a067c09a845b1072021e0258015010301d44b083f10ab501e6003801f08ba11640c9819d033e278444c8397026a20ea025c04b011201e40038397020e005400f8193033a067c22d80750312156c1f889c7112e04d441c407980ea005402581890fd2106a03bc18900e9012e22e845713c61b44044801508b2115c1b18361009601dc7208e25136101de3688107002a14fc2fd8193033a17c422b89a91c4a104407b8a0b1ef6226a025c08906c600540258e410822041c00a853f032617c422b80f700ed012e04483610da2041c00a853f032617c422b86cb00960fbc2b4807794163e7c44d404b8096022400a81ab022e06c2025c08908e2022403b83630096041c00a853f08b2064c2f884571402226c4d4840d1f3e03dc505407781120e74036c47101110176169866c8097005439080890096287c1d58e2480970054044872106c23894730404995022c5403c8b06807b0f241d6402f8a5203cc1d8402d899a06f4398402588b2115c1e9802b092e22e200ac311007a06140468015004a00b452d8aeb07aa028453a402d804a0054046803d030a0f4409c80a114c900960168015011a00bc01280ed01420234017802d004a0614024805d02361b34025839100ee061403680e9000e2aaa036c08900ee2c54587809b010e2c1202ec02f005a00940c284990d4e0c3a025c077030a2bec0748afc809301dc0c28a7f01d22a02017c015011a00f403b818508b2115c52d8aef15d616f43548ae3010200bc3728048805f00f452d818500ee2bbc0468aeb0d522b8c04085bd002a116422b802f009310f40ac8958805f1bac38d81850d9a0e44574863b011201dc577808d15d61aa4571802d005e021c56f402f88ba116c0228321093612042a48577024a2b02016c015011a022401e8077030a116422b802f14b62bbc5758a410b7a01243548ae301021f040168adf02b210f4372863b008e01b45444049805e29040468aeb007a296c00a818507aa0f1c53a804915d100be00a808d030a00bc02e83d1079604e45248b0f0093381c1b9804b009205c202ec08d02ee01dc0c2805d005603a4104405d802a00bc050817a805f061400a808d007a01dc5338a65146a0f4419e843901da1b94015863b00da29440238644802b0054017803d1df228d2017c0ef0111005604680b7002a022401e8a5b14ea035406d802e802b00f40c2805d002a0f441e5813914ca2c3c01a8dc8802b0094044818501da026c06d80d501d22c140658afb0666073c673801481d31264074405d80ee2a0403b8089007a299c01a80d500ba03ec5888fc9197903ee0c28077162a0f4401284991cf60e4205bc0b7011a03ec56080af8b3a02ba08dc333039e339c25d40fb804606140838139093201dc22c830f0d4e18ec36681cf08aa03ec57e8b11159a0f8c10681d281f7061424c830f0d5a1ba4044809b08722c3c582810315f502de083808d0112061405b8139005603b4077c0d9000e28ea076c185093200f403b8a6714ca03a63558438816f022401e8a5b01b22902046c1fd011a022407a808d011203ec08d80ef075602dc51b833314ed02de04480e908e201dc0c283d7016e03b41998a4b05ee291a076c089075601dc0c28afd05ee03b2077c08d023603a407d808908e20614077811d148a29e419983d715ea059c17b8b0282cf116c22b83e314350476074845b08ae081c04d82f713f21aec1eb863d146e29f40e7847481df046c04480fb126611c403b8a4b06662bf41b4836709460cbc0b680ee82370b0c04440fb811211c422b89ca81db02242388077030a29dc57c8afd07ae02dc04d8af481d300940158a36811b00f452d808d149e00f403b8a67005606141eb809b14be022423880b705ee298a05bc45908ae102450e409b840e1ae4352408d807a19ec52b403d8136061403b83b5016e0dbc04683f70b7a059c20180e9007a1062074c5bd08ae0f5422086e90e0e3a541f080e904fe08a41a040e987aa16f422b84410dd21c1c375871b0a9e120c37c408d8136061403b83b501da07ac05b836f092a023422c845b060a33641eb81e30d4e1ab4204886f0c7603a43868a1907e60f8c13e85531c860d7c08e88a481db026c0c28077076a02dc1b78495011a117422c841901f6046c01d83410b7e1afc1d1840910de0ef41f983e304f603b41f084df0c8e385427d88cf12b6103c7db8a2504ae213a08dc0fb023502de05b81eb8622100a05bc02905ed026e0c2820502f2)))) (q (q (ReplayFast.packedGroup 6 0x307c078804518420f2405a8311017330845ba8c13046e308c352815300321a9c5f680a50dfe155460e836d06e902d6022810700d901160608c1f0b2e1a542ef855b17e630240528279118a0f341888c1280432dd4083802102c230842ef8c088057307c6128bfd01e23be459c8c1300560bd4106831311ea203460d8b750976011435386af0ae219645f68cd504523022025c4a30095023645a84ad0d05012602488268063175c2e7808d0b9e02d423880b9006102d677c80cb0a2613bc26d80a50f6e01d4779805d0f3202d428740cb8b9e00c205cc025026102de5fa8165180102ae43d81df108d015610180ab193a0154252839f1f4607d2055c0ab00aa0a540d981a5094a1214029839f0c6201cc6c181f509fa0a2c097829700de0c44026804b014215dc5a68b3b167e09945a340ab840602aa05ac6bd04ba1e62055cd0d094a01540fa82971b060a540d980b5015613f43b240b581fa30c4114824b1a5a38e2055c4a5029e0552010c02116e902866c6815f031621a204dc0a51339023e018808d816a012a01ec5990b1200f2044c59d073e0aa2043ce0f10cd02161c68a0e8107049c1fd404b809612fa040c007097a302a03fce15010501b60c6801880bb001c5c940498092017442d40698a82006642e801900d2237c003884c80d3006446b806911c6001c5d4870f121a014c3f140698032188c03488cd0aea04bc46b8577000e21740e182f30d3a19dc03f80530fc6018404088ad00da07ea040c39f00ff001c00c885d0c46070c17988d700d22334472864d0dbe1f8c1bd87e103a201fc00c88d711ca217403488cd0aea04bc2bb8007115a134c036c1dd0cf901a642e88d7003201a447280070ac2160439486a30e9d01a600c862300a61f8c0038d6a80330064003821f00d20064233890d11ad01a602987e30032001c38788d68033239c471801910ba014c3f188d700c2070400383f111be048c034806d11b60e7c2ce8311060635f402140798c4a00c2036c381060101a602987e3000e0dec1ca830111b5006647388e311ca0064313885d0b2a1a7432f81c311ae1d04034401991ce238c42e88e50386189c00388ad00da235c00c82a10e9e233434e869f0242197c36d871107e2237c6ca8d9702760c5c19a88db0a220e5c05980ea803301a403c825f10ba23940e18007010223343a780190d3a016c34684ef09e60a4c42888b68103235c42e812307b607443138633000e09dc52681b3024e07846be88b70156236c1cb8ec108f60ef42c9853c80f32394040885d0386001c3a7869f0e2201e446683f111be0064003805b08e613bc53988b68033217447281c3000e1d3c34e865f0246235c09d8019020e1b6c19a83dd11ba0c442c983a70da901e642e800700f21d3a040c85d000e0a843a788cd00f31a74346865100d101b647188e711ca1f8c46b885d000e0fc446f8123048101a61f888de80bb042c087887c8093042c08688c0808f06ec5fa402580a6140c002839d1df20d9c2ce8311000a0dec003880b0f61001618880050472011c2388eeb000e11c4002809d01aa027c0238397004a08fc0e8809311fe02e2012c00700a602747dc809f03a218247d3850307e2024c0a28d670049001602381d1072e127c30486030c1a3be40298f2501be21840848217099238e47d3850307e208342388485000e0f0c1dd86830009011e0298b5a807b01f41968146806b0e2c2134033800e202a017c20f006622cc2c98324805b08643fd40298b5e2e845c78b65172e125c0474025803e01a2010c1631735000e0018020803f16e43eb8c66802b179c4e2400380060054251804c80070054014800306be00e42c98adf003e2bf411a802d15ae29dc0128e5915f500962e18024805b000c01a80a101b6035404f8092805300a402e81e68053000c01c8029005a00bc53a402d805a00a41d686cf0c7a011c54480150b26371a016c029005e00b41e48aeb011a100a017c0290806000c024802f0d9e18f40238a8900da00f4520406d802a117422d80450642126c026c6c70b26012e1cf84b88093041c55a80f900060464016c003007229d2014c029078a0f34024802f0d9e18f401640498006012401a804b01ea060408983f2809700543898ab88093005420c8e8914fd00a600a845908b600a417d85231ca900b677c802c807b0364749402d808e073c51c8dc5146d00a6367863d008e073c18280151df228e42c984a51a9e0c9c25c401f80da0052001c089003e11c40248029011207940bc801508b2115c03c80030096058c21d86e50dd21b34356803d1a4201342c9802c809b00a40448afd02062c42025c01f011211dc014804b002a29dc1b085930946084425c84bf07d2145c0dc400383ca05e4014804b011200540018593005a2a04690804d0d4d000e0f2817908ba116422d845702c610ec37286ed0dd218ec32586ad1e2a11f419080031b8101e677c804b14fe0124014808902f2079400a8a491592030458783ad0d9e18fc31e86ad039e348457d8085162901260bc804907a60f34587805d9cba0052026c63b039e011c51b8efd14d9012600a804b02f229fc1e28e5d14f900a602e804b011207940bc801508b2115c0148b0514f2058c1e9843b0dd21ab4690806d160d00a602e804b011207940bc8029002a013404d804900db164c28d81bd08bd) (q (ReplayFast.packedGroup 6 0x203a02dc07500ba0136055816e802700940eb83111df2014c00984e9036e128c01985088027014c74280531cb63be411c80131e4a08dc11680050f12020201ec00507f900d617f8028804f272c05886b303ba37fc4a6401b839a00142094013839a00140d7400f839a3f2404f81ad030d00160028ef91e4a07441cb806b0622003c0eb8032801f0dec0078157127e0e5c4e184f50052070c029805b1399003e00281d11df22182002c007001e001406a81d100a61c9c188847107e200bc0a2868300c5003e02984c1000b083423b84710622027404c809f01aa07441cb80530126001402e800f015215f41fc8015006a04b41f1857300362552007c31108e2027c06a81d10126013400a4005813e03540e8809308e200142be81010152003c11a8311013e08e42f48151016d003e06a81d1000a15f4054809f012611c41888091009a003a002c3f1013e03540e8809308ee11c4188809900a6004c11a8005005e12d42c4803d045606fc0998521022a257a009c0131df20e5c0e880d501ba0fc404f809308ee11c402981ab004e025403782350622027c05bc05300ba023402680bf04aa02dc40188c48123027c06a81d1012611c41888053046a0174046804d017e09540488bf4812b02f400d4027834e009c04a40dd895605ca06cc14b0581029e3bc80a701ba232a068c31100c902ae441810b021a231a049c03b01250136055805c805f23c4044804d094a00bc22340cb8e7e0052046c0750f320172032c52d002901860468014802f16a42d38648802b271403289f1002e20dc1c68627000e00a40308015003203444c1819b0a15005600a818913ea005c41b806513e2001c0394017802a005c03289f106fe277477c8922802f005c43680150312006416a8982802f00a40e1801700ca1b744f84065873e018a00ac00713de087c00a8cb680c7244c4e2806300ca00a2031c0631df2001c2ce8b3080c7244c00389f30982014c41b80cb0042271403180d913de0e5407289dc81b3014c41b862103920c5437d86a30db1032e260837b000e0c4477c80cb1389017e02f80d900ca018c3e840d98fea018443540d79a2e012c1b840d380a61e34127408188a60f0c2178080819315144e740bf8f4e251a04bc2d7059a25ba021c39f0085025600481b4804f06b4013408783e607c2037c1a30e09015e0a08416806b06540374027834606a200ac015006a119c008837b004e053404389d306aa0d1c0e6805708460fd40e580b30252025c04a408788ce108c01a8015004e05343048f0f038a021a04ac1cd01fe0382043c1cd002202cc0d081ca804f005402980190fb210cc3fc401588ce021c00a8433004d021e043838b13a210c44e24087908610c441b403588ce0254043803500a6180204ac0c900a602fc1c480951405032605f838b012a20ea05fc9c9012b10a4013408788ce109c1c48d2480e70e34030871d03360902033c087095e2402014c067000e00a444d80950eed019e014889b00e6035c44e4029911601cc44e80291142019c3e7838d038e02fc439887f05ae1b7205fc0bf00e6019c003889d0f9e0e3401083a1005222842b18def1a3a221c4448213059a0c2434c86911f02098443f40bf80e6019c003889d0f9e0e3401083a1038e00a4450861910d2028423188731bfe0774200406783a2019c059839701cd019e01488a100e62274003889309e20dfc033801905b21faa033c029112a224c033800700e622741bf80210192358c01d8dc912663934341406780e6227401488a110d2019c00384e30e2e1a8c176409580522284033c2d710fd00a60148067055201ea033c067014a20b403c406780ce01ee0528079803201d406940678b2e00a4039889d0c4e01e417082dd0032222403d80671dd501ee00382a310fe18ac3a685ab01b101e6014887f10d201cc44e888b0c56189c00387750bd2233c33985ad0846226444482c905da1a8434c869f0d2e1a4438884071b12138c19d807b1096131c44986c10cfe085423182510f9e0dec1aa402980f2227c01487cf111601cc44e838d086d01e6039889d000e029400c887f05aa35d401487cf0c4e222c776889300f221cc68e80951bfd01e634f87110c4e38ba014c007014a006443f82d5062202fc2dd807900ea04f411a8229046e00a206cc89905d6225206bc389111501e609b801880e7014c44587cf000e01cc387889a80e7035c1cf8053014201cc44588690f9e071c003859d062200040ee807911421874200407987e216740008d7d0962013403c85151019035e1cf80530f9e071c003889f12e21a7433b886900e602840fd81dd073e0c44154800081a704f402e406d800e029c03640cb8b822032060c3a5004102e63cf8a4c816b300c5988bf717f6130c0a14095843a166a022c4b5029d00fe0038b3080570e1c06989e5070220fa013c0a50031008e003802197fa083401180211736009c61283110e3d008601080c117f9009e5fe859d00963be459c803f11ea2034071805e804300845cd80238cf62ff2010c021062200aa010cbfd0046307c04a8b9b079a304c01c80208047008c0fb8bfd012a2e6c47a80218042009a011c023008a2e6a011cc1f1df22ce401180f1016a164c18885570a622fcc13c8bfd181208d42ef8021017102d65fe820d1205011604a8bfc804f2dd401385970182) (ReplayFast.packedGroup 6 0xb600e802c804b00742494011803a0042010c01d006d002600e8008802700744c440039df2075c3bc82350452004c01084db007e01745fb8b6f17d6000c01240218042075c42940219df2075c405801d090a1bc4338818f0195004e01881d7046e1de2007c02f001d001600e8004801f003c18880a5000e08ac11a80bb002a1dac39f82530941003e00a8007045608d405d80390ed61cfc12984bc8003001c000800f006a012c01d83c11ac600bc010880d01763b4c3bf8d29002500d605d823d005e001c00e803b03b600841e08ed3006a1dfc3e9803700fe0fc473e8e44806b3b4c3d280d8801f08a401d802f078202ec6b1800e8003007400c802f046e000401584e9002e0b4468b804b0696035a018c1d718050076044839f1df200d401f400d803a011c2a2808500190076064897280371a0c00a4017803600bc3158275002e00c42f2401b86220134003802f007a11c400e801a807b3be405286ef03ae00f4598401b809a029403a8007005e11c4010801b0b3a1de200dcef900ea25cc021801500362c82026c007005e00643ba8625000900462b280108093050402b403183ae00c2015c01900560132023c00b071a2622015c6330091000602380010055006e431838d003501360008638809300042c48168808f008c00080088033000400c4045812e026c4644019800e00160028018808700140334041800a0a6a016c005005900f6002805e805700140154037800a0e3a01ac0050141006e00286bc802700144084011800a205a006c0051081002e002881280130e84002c0af00163be401b80090022006c0028599005e003400984b50f6e030c01a401380a61c9c4578012806f002400580110166014c00289ec806b0034003804680373be4002809f01c100261888007001a074477c8005006a0fc4004809f1f3237740cb880d02fa006a01ac04b001a001c77c8005001208e404f822b101a2fd443c806a804f00d400a40258c3e1e8200ec001050d006e03a8049006d006621080c0802700143f6400d9df2001411a80e280133be4004400180260dec006805303ae13ac2738311073e144c28c802f011e3be430380010892010c04384a5047204fc30b816b002201440668d2d04620064063814910ee01546f28175079d00660518773105d004e28d8022801b014c0eb800d00b20c440278000801b3be41cf800c801f001c15f400d89f6075c28c808f0096132c09f80b9196a111a005c005004500260718005800a162401e40059df2009c00d8009004a00142294009804e0024003800b00ea006401281bb0052001c002837b001e35ec02d400b9df23c9467a80250622001402981cd1516072c0c3817f002a1a0c2c8815a801300340138ef91e4a33d40028009039a3f240e58187018a02b41a8803b003a0ee43b783fc8013009c022848900120dd40058041009a259c0098e75049a07bc37e40139df23c940128012809b3be40138cf510290106012848908fd002e004837501160114244800d1df2009c7928cf5004a002c2868063044e259c009400b80120dd40458045001a009400280530016392c26b804103da089c2db804c80833be4022800901160dd400584d71c9612240138cf5049a0a7c1198f2d019d002e244800d1df2009c79280250016259c252824d044e004e2db87430645002e0068ef9004e33d4012801300a61eb414e8ec703da089c15b80a70a8215e2004c0450912009c009823d004a0b8c03087a312ce01040068ef919ea1224012800500a6018c0ed800900160d3427f8cef09f2360c14e4063841a07a2030c045001a0094002834f0016076c21784b5004a00142374045801a004c0138ef91e4a009424580450a5e10741ba881d0479011600680270089013627c80cf06c60642022c07500263be47928025000a011411e82e3009a1682022c48b1df23c94012822900c22354022406180ea009400285b1058201367c4836b00c5011603a8044801b009c012800500a6003402684f90281013624684871df23c94012831107861fa4030400f804a3be4007804c80b710bc3f387fe801b3be40138f25004a001402d8de105b600346bd8007085e3002006c00d004e016c0ec8ef91e4a211403283491c5a259c08283b280cb009c246805b0b6a3be479288451bc23b54012800500a6050431b84d101ee018e188853b00c9016e24684870026009c77c8f25004a0c4402d823d05c607340c3855902fe1074030c00700c1016e246800d0a1a3be40138f25004a001411184d91b7e107c00384a104520c7c2178c0a801b343401380251df2003c0ed800d009b0b8c036400d801a002424684871df2009c7928cf5044221140208df704e5009e11a802701aa027c06d8093008b00141bd8037000e0112013c09f03760096012804d05520a9400280270aea0752013c025009a0aa40ff8025009a0a9401386951df2018c14f404d804e165c012c0250079011610f804c804b009400280a5004e0dec2a88075008a171c02e80d3043e016a022c0270b0e02943158025000a0dec029807d0b5a016c046821f1e62096c47e4025804e00f40128044804f009c009837b00f60b1c2f4842300dd01ee799802680df001c67b406b800e2fdc5988c0302ba2faa013c07b041a0014052874b06f6014c003802914122464013839c80c704ac041405780ae))) (q (ReplayFast.packedGroup 3 0x11dc23c810706c60d940478607009201c408f811080133be40048000802311c40208000801f0efc65e400b8016003c006898c801725cc005801304ba01cc014400f8016003c12e8004801f00840088019043e3cc41638031005a003a008c011000900360068471002a007400b862f0e31007600a818900ee075c11c8068801f003c11e4015803a0c442ee8189000e1bbc00a401d8622007c0c48075003a062403a80070046005200ec007003a0052011c00d062223fa00fc07707e200bc69f830b01a100360c48075004e00341fc859d00f100360178183002a0fc40068022803b160c00f400d803a0032018c01d0089) (q (ReplayFast.packedGroup 1 0x400880048003000400c800d00550006002803b03ae00bc6b180090002004c1f8800f0035004e77c804b125e00cc05a4001801a3be400080250052) (ReplayFast.packedGroup 0 0x40058007005e0c440014001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21518 : (runProg 6 (evenMask 217) (s21518,get4 s21518 0) p21518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s21518 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4804 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z999 82),(R (R Z5807 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2300,(R (R Z7508 u28 28) u88 88),Z2300,Z2300⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1309 u18 18) u28 28),Z6163,(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u49 Z2515 49),Z7747,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3553⟩,⟨⟨(R u65 Z449 65),(R (R Z5225 u90 90) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6603,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2847 127),Z3810⟩,⟨⟨Z715,(R (R (R Z5551 u38 38) u90 90) u102 102),Z715,Z715⟩,⟨Z2037,(R Z6978 u28 28),Z2037,Z2037⟩,(R (R (R Z3096 u28 28) u44 44) u52 52),Z4360⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4831 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1058 86),(R Z5847 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2347,(R Z7548 u88 88),Z2347,Z2347⟩,(R u63 Z3270 63)⟩,⟨⟨(R u86 Z290 86),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1429,(R Z6363 u88 88),Z1429,Z1429⟩,(R u116 (R u113 Z2622 113) 116),Z3618⟩,⟨⟨(R u15 Z518 15),(R Z5295 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1791,(R Z6734 u88 88),Z1791,Z1791⟩,(R Z2909 u88 88),Z3858⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z5608 u38 38) u100 100) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7093 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u63 Z3127 63),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4874 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1130,Z5991,Z1130,Z1130⟩,⟨(R Z2374 u38 38),(R Z7639 u28 28),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3325⟩,⟨⟨Z354,(R (R Z5105 u90 90) u100 100),Z354,Z354⟩,⟨Z1496,(R Z6455 u28 28),Z1496,Z1496⟩,(R u116 (R (R Z2699 u100 100) u114 114) 116),Z3670⟩,⟨⟨(R u15 Z621 15),(R (R Z5466 u100 100) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1894 u38 38),(R Z6820 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2977,Z3883⟩,⟨⟨(R u15 Z763 15),(R Z5692 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2134 u106 106),Z7131,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3196,Z4692⟩⟩,⟨⟨⟨Z159,(R Z4917 u76 76),Z159,Z159⟩,⟨Z1236,Z6075,Z1236,Z1236⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7671 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3436⟩,⟨⟨Z401,(R (R Z5160 u38 38) u102 102),Z401,Z401⟩,⟨(R u86 Z1546 86),Z6538,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R Z2778 u22 22) u38 38),Z3737⟩,⟨⟨Z688,Z5506,Z688,Z688⟩,⟨Z2004,Z6873,Z2004,Z2004⟩,(R u63 Z3025 63),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨Z948,(R (R Z5791 u38 38) u102 102),Z948,Z948⟩,⟨(R Z2214 u44 44),(R Z7333 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3224,Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1006 116),(R (R Z5811 u38 38) u102 102),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2326,(R Z7515 u88 88),Z2326,Z2326⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1314 u18 18) u28 28),Z6255,(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u113 Z2531 113),Z7765,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572⟩,⟨⟨Z471,(R (R Z5249 u38 38) u102 102),Z471,Z471⟩,⟨(R Z1734 u38 38),Z6631,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2855,Z3816⟩,⟨⟨Z720,(R (R (R Z5556 u38 38) u90 90) u102 102),Z720,Z720⟩,⟨Z2047,Z7033,Z2047,Z2047⟩,(R u116 (R u108 Z3105 108) 116),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4840 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5883,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2352,(R Z7556 u88 88),Z2352,Z2352⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5039 u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6387 u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2633 113),Z3633⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),Z6742,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2932 49),Z3864⟩,⟨⟨(R u79 Z745 79),(R (R Z5621 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2084,(R Z7108 u28 28),Z2084,Z2084⟩,(R u127 Z3152 127),(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4887 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),Z6015,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2390,(R Z7645 u28 28),Z2390,Z2390⟩,Z3378⟩,⟨⟨Z366,(R Z5112 u90 90),Z366,Z366⟩,⟨(R u32 Z1501 32),(R Z6479 u28 28),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u113 Z2727 113),Z3691⟩,⟨⟨(R u79 Z646 79),(R (R Z5475 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1917,(R Z6825 u28 28),Z1917,Z1917⟩,Z2986,Z3992⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2143,Z7144,Z2143,Z2143⟩,Z3201,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z173,(R (R (R Z4928 u38 38) u76 76) u102 102),Z173,Z173⟩,⟨Z1274,Z6098,Z1274,Z1274⟩,⟨(R Z2475 u44 44),(R Z7683 u28 28),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3454⟩,⟨⟨(R Z405 u88 88),(R (R Z5164 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6547,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u86 Z2788 86),Z3746⟩,⟨⟨Z692,(R (R Z5522 u90 90) u100 100),Z692,Z692⟩,⟨Z2010,Z6890,Z2010,Z2010⟩,(R u127 Z3050 127),(R Z4108 u76 76)⟩,⟨⟨Z952,(R (R Z5795 u38 38) u102 102),Z952,Z952⟩,⟨(R u108 Z2223 108),(R Z7342 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3228,Z4766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4816 u90 90) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1016 116),(R (R Z5815 u38 38) u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2338,(R Z7522 u88 88),Z2338,Z2338⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5020 u76 76) u100 100),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6310,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2537 113),Z7783,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3589⟩,⟨⟨Z484,(R (R Z5277 u38 38) u102 102),Z484,Z484⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),Z6667,(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,(R Z2884 u52 52),Z3829⟩,⟨⟨(R u15 Z727 15),(R Z5562 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2051 u38 38),Z7081,(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u108 Z3109 108),(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4861 u100 100) u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u86 Z1111 86),Z5951,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2360,(R Z7567 u28 28),Z2360,Z2360⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z334 79),(R Z5088 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1469 u31 31),Z6407,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u116 Z2678 116),Z3642⟩,⟨⟨(R Z562 u76 76),(R Z5430 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1819,(R (R Z6794 u28 28) u88 88),Z1819,Z1819⟩,(R u113 Z2947 113),Z3874⟩,⟨⟨(R u79 Z750 79),Z5643,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2109,(R Z7116 u28 28),Z2109,Z2109⟩,(R u127 Z3163 127),(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4898,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1189,Z6039,Z1189,Z1189⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7651 u28 28),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3395⟩,⟨⟨Z378,(R (R Z5129 u38 38) u102 102),Z378,Z378⟩,⟨Z1507,(R Z6491 u28 28),Z1507,Z1507⟩,(R u113 Z2738 113),Z3701⟩,⟨⟨(R u79 Z657 79),(R (R Z5479 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,Z6830,Z1923,Z1923⟩,Z2992,Z4028⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2153,Z7157,Z2153,Z2153⟩,Z3213,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4952 u76 76) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6122 u28 28),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 Z2491 108),Z7690,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3463⟩,⟨⟨(R u1 Z415 1),(R Z5176 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6566,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u63 Z2814 63),Z3759⟩,⟨⟨Z702,(R Z5531 u90 90),Z702,Z702⟩,⟨Z2024,(R Z6948 u88 88),Z2024,Z2024⟩,(R u127 Z3061 127),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R Z965 u81 81),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 Z2274 108),(R (R Z7489 u28 28) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3235 63),(R Z4774 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4823 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1051 86),(R Z5838 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2342,(R Z7530 u88 88),Z2342,Z2342⟩,(R u63 Z3266 63)⟩,⟨⟨(R u86 Z276 86),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1389,(R (R Z6354 u28 28) u88 88),Z1389,Z1389⟩,⟨(R u49 Z2549 49),Z7802,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3614⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5281 u38 38) u102 102),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1770,Z6710,Z1770,Z1770⟩,(R u116 Z2896 116),Z3847⟩,⟨⟨(R u15 Z734 15),(R (R Z5571 u90 90) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2066,(R Z7087 u88 88),Z2066,Z2066⟩,(R u116 (R u108 Z3114 108) 116),(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4870 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5967,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2369 u38 38),(R Z7634 u28 28),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3317⟩,⟨⟨(R u79 Z343 79),(R Z5095 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,Z6435,Z1490,Z1490⟩,(R u116 (R (R Z2694 u100 100) u114 114) 116),Z3661⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5442,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6799 u88 88),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u113 Z2956 113),Z3879⟩,⟨⟨(R u15 Z759 15),(R (R Z5676 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2128,Z7121,Z2128,Z2128⟩,Z3175,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4906 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1199 32),Z6062,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7658 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3420⟩,⟨⟨Z392,(R (R Z5150 u100 100) u106 106),Z392,Z392⟩,⟨(R u32 Z1516 32),Z6507,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2745 113),Z3718⟩,⟨⟨Z671,(R Z5492 u106 106),Z671,Z671⟩,⟨Z1989,Z6844,Z1989,Z1989⟩,(R (R (R Z3016 u90 90) u106 106) u114 114),Z4048⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5779 u100 100),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R Z2157 u44 44),Z7172,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3219,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4964 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,Z6139,Z1294,Z1294⟩,⟨(R u108 Z2498 108),Z7701,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3517⟩,⟨⟨(R u65 Z440 65),(R Z5212 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6579,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2837 127),Z3763⟩,⟨⟨Z708,(R (R Z5546 u90 90) u100 100),Z708,Z708⟩,⟨Z2029,(R Z6971 u28 28),Z2029,Z2029⟩,(R (R Z3092 u44 44) u52 52),Z4324⟩,⟨⟨Z976,(R (R Z5803 u38 38) u102 102),Z976,Z976⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R (R Z7503 u28 28) u88 88),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,(R u63 Z3241 63),Z4781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4806 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 (R u82 Z1000 82) 116),(R (R Z5808 u38 38) u102 102),(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨Z2303,(R (R Z7510 u28 28) u88 88),Z2303,Z2303⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z4975 u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1310 u18 18) u28 28),Z6166,(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R u49 Z2518 49),Z7753,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3561⟩,⟨⟨(R u65 Z450 65),(R (R Z5228 u90 90) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6607,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2849 127),Z3811⟩,⟨⟨Z716,(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),Z716,Z716⟩,⟨Z2038,(R Z6981 u28 28),Z2038,Z2038⟩,(R (R (R Z3097 u28 28) u44 44) u52 52),Z4368⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1059 86),(R Z5851 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2348,(R Z7550 u88 88),Z2348,Z2348⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z295 u102 102),(R (R Z5029 u76 76) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6375 u88 88),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u116 (R u113 Z2623 113) 116),Z3619⟩,⟨⟨(R u15 Z519 15),Z5309,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1808,(R Z6736 u28 28),Z1808,Z1808⟩,Z2912,Z3860⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2081 u100 100),(R Z7094 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u63 Z3128 63),(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4875 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z5995,Z1132,Z1132⟩,⟨Z2377,(R Z7641 u28 28),Z2377,Z2377⟩,Z3326⟩,⟨⟨Z356,(R (R (R Z5106 u38 38) u90 90) u102 102),Z356,Z356⟩,⟨Z1497,(R Z6459 u28 28),Z1497,Z1497⟩,(R u49 Z2706 49),Z3680⟩,⟨⟨(R u15 Z622 15),(R Z5471 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1896 u38 38),(R Z6821 u28 28),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2978,Z3885⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2135,Z7133,Z2135,Z2135⟩,Z3197,Z4696⟩⟩,⟨⟨⟨Z160,(R Z4918 u76 76),Z160,Z160⟩,⟨Z1238,Z6079,Z1238,Z1238⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7672 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3437⟩,⟨⟨(R Z402 u88 88),(R (R Z5161 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6539,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R (R Z2779 u22 22) u38 38),Z3739⟩,⟨⟨Z689,Z5508,Z689,Z689⟩,⟨Z2006,Z6880,Z2006,Z2006⟩,(R u63 Z3037 63),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z949,(R (R Z5792 u38 38) u102 102),Z949,Z949⟩,⟨(R u108 Z2217 108),(R Z7335 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3225,(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4812,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1010 82),(R (R Z5812 u38 38) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2327,(R Z7518 u88 88),Z2327,Z2327⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z6291,Z1341,Z1341⟩,⟨(R u113 Z2532 113),Z7770,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3574⟩,⟨⟨Z472,(R (R (R Z5268 u38 38) u100 100) u102 102),Z472,Z472⟩,⟨(R Z1735 u38 38),Z6639,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2859,Z3817⟩,⟨⟨Z721,(R (R (R Z5557 u38 38) u90 90) u102 102),Z721,Z721⟩,⟨Z2048,Z7057,Z2048,Z2048⟩,(R u116 Z3106 116),Z4456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5915,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2354,(R Z7562 u88 88),Z2354,Z2354⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z320 15),Z5058,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R Z6395 u88 88),Z1447,Z1447⟩,(R u113 Z2634 113),Z3635⟩,⟨⟨(R u79 Z555 79),(R (R Z5424 u90 90) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),Z6744,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2940 113),Z3866⟩,⟨⟨(R u79 Z747 79),(R (R Z5622 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2104,(R Z7111 u28 28),Z2104,Z2104⟩,(R u127 Z3153 127),(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4888 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),Z6023,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7646 u28 28),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3380⟩,⟨⟨Z369,(R Z5114 u90 90),Z369,Z369⟩,⟨(R u32 Z1503 32),(R Z6486 u28 28),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2731 113),Z3696⟩,⟨⟨(R u79 Z647 79),(R (R Z5476 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1918 u102 102),(R Z6827 u28 28),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2987,(R Z3996 u90 90)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2144,Z7146,Z2144,Z2144⟩,Z3208,(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨Z179,(R (R Z4930 u76 76) u106 106),Z179,Z179⟩,⟨Z1277,Z6099,Z1277,Z1277⟩,⟨(R Z2477 u44 44),(R Z7684 u28 28),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3456⟩,⟨⟨Z406,(R Z5165 u106 106),Z406,Z406⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z6555,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,(R u86 Z2794 86),Z3747⟩,⟨⟨Z694,(R (R (R Z5523 u38 38) u90 90) u102 102),Z694,Z694⟩,⟨Z2015,Z6900,Z2015,Z2015⟩,(R u127 Z3051 127),(R Z4120 u76 76)⟩,⟨⟨Z960,(R (R (R Z5796 u38 38) u102 102) u106 106),Z960,Z960⟩,⟨(R u108 Z2224 108),(R (R Z7399 u28 28) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3229,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5816 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2339,(R Z7524 u88 88),Z2339,Z2339⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6323,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7785,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3591⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5278 u38 38) u102 102) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6671,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R u116 Z2886 116),Z3830⟩,⟨⟨(R u15 Z730 15),(R Z5563 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2052 u38 38),(R (R Z7083 u28 28) u88 88),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u116 (R u108 Z3111 108) 116),Z4500⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4867 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1112 86),Z5954,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2361,(R Z7571 u28 28),Z2361,Z2361⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z335 79),Z5090,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1470 u31 31),Z6410,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u116 Z2680 116),Z3644⟩,⟨⟨(R Z586 u28 28),(R (R Z5434 u38 38) u102 102),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1822,(R Z6795 u88 88),Z1822,Z1822⟩,(R u113 Z2952 113),Z3875⟩,⟨⟨(R u79 Z751 79),(R Z5671 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2121,(R Z7117 u28 28),Z2121,Z2121⟩,(R u127 Z3164 127),(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4901,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1190 32),(R Z6047 u88 88),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7653 u28 28),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3397⟩,⟨⟨Z380,Z5135,Z380,Z380⟩,⟨Z1510,Z6494,Z1510,Z1510⟩,(R u113 Z2739 113),Z3703⟩,⟨⟨(R u79 Z658 79),(R (R Z5480 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1977,Z6832,Z1977,Z1977⟩,(R (R Z3012 u106 106) u114 114),Z4032⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5768 u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2154,Z7159,Z2154,Z2154⟩,Z3214,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6130,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 Z2492 108),Z7693,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3465⟩,⟨⟨(R u1 Z426 1),(R Z5177 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z6567,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,(R u63 Z2815 63),Z3760⟩,⟨⟨Z703,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z703,Z703⟩,⟨Z2025,(R Z6949 u88 88),Z2025,Z2025⟩,(R u127 Z3062 127),(R Z4164 u106 106)⟩,⟨⟨(R Z966 u81 81),(R (R (R Z5800 u38 38) u102 102) u106 106),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z7494 u88 88),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,(R u63 Z3237 63),(R (R Z4775 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4825 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1052 86),(R Z5839 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2343,(R Z7532 u88 88),Z2343,Z2343⟩,(R u63 Z3267 63)⟩,⟨⟨Z284,(R (R (R Z5025 u38 38) u76 76) u102 102),Z284,Z284⟩,⟨Z1390,(R (R Z6355 u28 28) u88 88),Z1390,Z1390⟩,⟨Z2594,Z7814,Z2594,Z2594⟩,Z3615⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5282 u38 38) u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1786,Z6711,Z1786,Z1786⟩,(R u116 Z2897 116),Z3848⟩,⟨⟨(R u15 Z735 15),(R Z5581 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2076,(R Z7088 u88 88),Z2076,Z2076⟩,(R u108 Z3116 108),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4871 u38 38) u102 102),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 Z1122 86),(R Z5975 u88 88),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2370 u38 38),(R Z7635 u28 28),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3318⟩,⟨⟨(R u79 Z344 79),Z5099,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R Z6450 u28 28),Z1491,Z1491⟩,(R u116 (R Z2695 u114 114) 116),Z3663⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5451,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1871,(R Z6806 u28 28),Z1871,Z1871⟩,(R u113 Z2958 113),Z3880⟩,⟨⟨(R u15 Z760 15),(R (R Z5677 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2130 u106 106),Z7126,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3177,(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z4911 u76 76) u100 100),Z139,Z139⟩,⟨(R u32 Z1200 32),Z6063,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7659 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3432⟩,⟨⟨Z394,(R (R Z5157 u38 38) u102 102),Z394,Z394⟩,⟨(R u86 Z1534 86),Z6510,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2753,Z3719⟩,⟨⟨Z676,Z5502,Z676,Z676⟩,⟨Z1990,Z6847,Z1990,Z1990⟩,(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z4052 u76 76)⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5781 u100 100),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z2189,(R Z7295 u28 28),Z2189,Z2189⟩,Z3220,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4965 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,Z6143,Z1295,Z1295⟩,⟨Z2504,Z7714,Z2504,Z2504⟩,Z3519⟩,⟨⟨(R u65 Z441 65),(R (R Z5213 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6587,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2840 127),Z3764⟩,⟨⟨Z709,(R (R Z5547 u90 90) u100 100),Z709,Z709⟩,⟨Z2030,(R Z6972 u28 28),Z2030,Z2030⟩,(R (R Z3093 u28 28) u52 52),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5804 u38 38) u102 102),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7504 u28 28) u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u63 Z3242 63),(R Z4799 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R (R Z5809 u38 38) u102 102),Z1004,Z1004⟩,⟨Z2318,(R (R Z7511 u28 28) u88 88),Z2318,Z2318⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4976 u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1311 u28 28),Z6167,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u49 Z2524 49),Z7755,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩,⟨⟨(R u65 Z452 65),(R Z5234 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,Z6615,Z1712,Z1712⟩,(R u127 Z2850 127),Z3813⟩,⟨⟨Z718,(R (R (R Z5553 u38 38) u90 90) u102 102),Z718,Z718⟩,⟨Z2039,Z6985,Z2039,Z2039⟩,(R u116 Z3099 116),(R (R (R Z4388 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4836,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z5867,Z1063,Z1063⟩,⟨Z2349,(R Z7551 u88 88),Z2349,Z2349⟩,(R u63 Z3272 63)⟩,⟨⟨Z300,(R (R Z5037 u76 76) u106 106),Z300,Z300⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6378 u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u116 (R u113 Z2624 113) 116),Z3620⟩,⟨⟨(R u15 Z531 15),(R Z5418 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1809,Z6737,Z1809,Z1809⟩,(R u49 Z2920 49),Z3861⟩,⟨⟨(R u79 Z743 79),(R (R Z5619 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7095 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u63 Z3140 63),(R (R (R Z4596 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4884 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,Z5999,Z1168,Z1168⟩,⟨Z2378,(R Z7642 u28 28),Z2378,Z2378⟩,Z3359⟩,⟨⟨Z359,(R (R Z5108 u90 90) u106 106),Z359,Z359⟩,⟨Z1499,(R Z6466 u28 28),Z1499,Z1499⟩,(R u49 Z2707 49),Z3686⟩,⟨⟨(R u15 Z634 15),(R (R Z5473 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,(R Z6822 u28 28),Z1911,Z1911⟩,Z2981,Z3886⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2141,Z7136,Z2141,Z2141⟩,Z3199,Z4708⟩⟩,⟨⟨⟨Z161,(R Z4922 u76 76),Z161,Z161⟩,⟨Z1259,Z6087,Z1259,Z1259⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7674 u28 28),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3451⟩,⟨⟨(R Z403 u88 88),(R (R Z5162 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6543,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2781,Z3742⟩,⟨⟨Z690,(R (R (R Z5512 u38 38) u90 90) u102 102),Z690,Z690⟩,⟨Z2007,(R Z6887 u88 88),Z2007,Z2007⟩,(R u127 Z3045 127),(R Z4100 u76 76)⟩,⟨⟨Z950,(R (R Z5793 u38 38) u102 102),Z950,Z950⟩,⟨(R u108 Z2218 108),(R Z7339 u28 28),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3226,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4813 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u82 Z1011 82) 116),(R (R Z5813 u38 38) u102 102),(R u116 (R u82 Z1011 82) 116),(R u116 (R u82 Z1011 82) 116)⟩,⟨Z2329,(R Z7520 u88 88),Z2329,Z2329⟩,(R u127 Z3257 127)⟩,⟨⟨Z247,(R (R (R Z5014 u76 76) u100 100) u106 106),Z247,Z247⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6295 u88 88),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2534 113),Z7775,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575⟩,⟨⟨Z475,(R (R Z5270 u100 100) u106 106),Z475,Z475⟩,⟨Z1736,Z6647,Z1736,Z1736⟩,Z2875,Z3823⟩,⟨⟨Z722,(R (R (R Z5558 u38 38) u90 90) u102 102),Z722,Z722⟩,⟨Z2049,Z7067,Z2049,Z2049⟩,(R u108 Z3107 108),Z4468⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5931,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2355,(R Z7563 u88 88),Z2355,Z2355⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5064 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,(R Z6399 u88 88),Z1452,Z1452⟩,(R u113 Z2635 113),Z3637⟩,⟨⟨(R u79 Z556 79),(R Z5427 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1814 u100 100),Z6747,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2943 113),Z3868⟩,⟨⟨(R u79 Z748 79),(R (R Z5623 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2105,(R Z7112 u28 28),Z2105,Z2105⟩,(R u127 Z3154 127),(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4893,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),Z6027,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7648 u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3392⟩,⟨⟨Z372,(R (R Z5118 u38 38) u102 102),Z372,Z372⟩,⟨(R u32 Z1504 32),(R Z6487 u28 28),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2732 113),Z3697⟩,⟨⟨(R u79 Z648 79),(R (R Z5477 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1920 u102 102),(R Z6828 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2989,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2145,Z7151,Z2145,Z2145⟩,Z3209,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4933 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1280,Z6107,Z1280,Z1280⟩,⟨Z2478,(R Z7687 u28 28),Z2478,Z2478⟩,Z3458⟩,⟨⟨(R u1 Z408 1),(R Z5174 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),Z6562,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,(R (R Z2800 u102 102) u114 114),Z3749⟩,⟨⟨Z695,(R (R Z5525 u90 90) u106 106),Z695,Z695⟩,⟨Z2016,(R Z6920 u28 28),Z2016,Z2016⟩,(R u127 Z3056 127),Z4132⟩,⟨⟨Z961,(R (R (R Z5797 u38 38) u102 102) u106 106),Z961,Z961⟩,⟨Z2229,(R Z7404 u88 88),Z2229,Z2229⟩,(R u63 Z3232 63),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4819 u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R Z5818 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2340,(R Z7525 u88 88),Z2340,Z2340⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1375,Z6326,Z1375,Z1375⟩,⟨(R u49 Z2546 49),Z7786,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3595⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5279 u38 38) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6695,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,Z2888,Z3831⟩,⟨⟨(R u15 Z731 15),(R (R Z5568 u90 90) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2064,(R Z7084 u88 88),Z2064,Z2064⟩,(R u116 Z3112 116),Z4512⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4868 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5955,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2364,(R Z7577 u28 28),Z2364,Z2364⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z340 79),(R Z5092 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1471 u31 31),Z6411,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u116 Z2682 116),Z3645⟩,⟨⟨(R Z587 u44 44),(R Z5436 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1825,(R Z6796 u88 88),Z1825,Z1825⟩,(R u113 Z2953 113),Z3876⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2122,Z7118,Z2122,Z2122⟩,(R u127 Z3165 127),Z4648⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4902,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1191 32),(R Z6054 u28 28),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2401,(R Z7654 u28 28),Z2401,Z2401⟩,Z3399⟩,⟨⟨Z383,Z5137,Z383,Z383⟩,⟨(R u32 Z1512 32),Z6495,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u113 Z2743 113),Z3713⟩,⟨⟨(R u79 Z659 79),Z5486,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1978,Z6835,Z1978,Z1978⟩,(R (R Z3013 u90 90) u114 114),Z4036⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5769 u100 100) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2155,Z7162,Z2155,Z2155⟩,Z3215,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4959 u76 76) u106 106),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6131,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 Z2493 108),Z7698,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3500⟩,⟨⟨(R u65 Z434 65),(R Z5208 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6571,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2826 63),Z3761⟩,⟨⟨Z704,(R (R Z5543 u90 90) u100 100),Z704,Z704⟩,⟨Z2027,(R Z6952 u88 88),Z2027,Z2027⟩,(R u127 Z3063 127),Z4176⟩,⟨⟨(R Z967 u81 81),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R (R Z7501 u28 28) u88 88),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,(R u63 Z3238 63),(R Z4777 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4826,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 Z1053 86),(R Z5843 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2344,(R Z7539 u88 88),Z2344,Z2344⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u86 Z285 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1392,(R Z6359 u88 88),Z1392,Z1392⟩,⟨(R u49 Z2610 49),Z7839,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z5283 u38 38) u102 102),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1787,(R Z6719 u28 28),Z1787,Z1787⟩,Z2899,Z3849⟩,⟨⟨(R u15 Z737 15),(R Z5585 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7089 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u116 (R u108 Z3117 108) 116),(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4872 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5982 u28 28),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2371,(R Z7636 u28 28),Z2371,Z2371⟩,Z3320⟩,⟨⟨(R u79 Z346 79),Z5100,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1494,(R Z6451 u28 28),Z1494,Z1494⟩,(R u116 (R (R Z2696 u100 100) u114 114) 116),Z3665⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5453,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1892 u38 38),(R Z6818 u28 28),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2961,Z3881⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5678 u38 38) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z2131 u106 106),Z7128,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3194,Z4676⟩⟩,⟨⟨⟨Z141,(R (R (R Z4912 u38 38) u76 76) u102 102),Z141,Z141⟩,⟨(R u32 Z1202 32),Z6067,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7660 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3433⟩,⟨⟨Z397,(R (R (R Z5158 u38 38) u102 102) u106 106),Z397,Z397⟩,⟨(R u86 Z1535 86),Z6534,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R (R Z2776 u22 22) u38 38),Z3722⟩,⟨⟨Z680,Z5503,Z680,Z680⟩,⟨Z2001,Z6850,Z2001,Z2001⟩,Z3018,(R Z4064 u76 76)⟩,⟨⟨Z917,(R (R (R Z5789 u38 38) u102 102) u106 106),Z917,Z917⟩,⟨(R Z2211 u44 44),(R (R Z7308 u28 28) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3221,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1298,Z6147,Z1298,Z1298⟩,⟨(R u49 Z2509 49),Z7735,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3524⟩,⟨⟨(R u65 Z446 65),(R Z5215 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6595,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2841 127),Z3769⟩,⟨⟨Z710,(R (R Z5548 u90 90) u100 100),Z710,Z710⟩,⟨Z2035,(R Z6973 u28 28),Z2035,Z2035⟩,(R (R Z3094 u28 28) u44 44),(R Z4344 u106 106)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5805 u38 38) u102 102),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R (R Z7505 u28 28) u88 88),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,(R u63 (R Z3247 u31 31) 63),Z4800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1005 116),(R (R Z5810 u38 38) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2319,(R Z7512 u88 88),Z2319,Z2319⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1312 u18 18) u28 28),(R Z6246 u28 28),(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨(R u113 Z2530 113),Z7758,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3566⟩,⟨⟨Z459,Z5243,Z459,Z459⟩,⟨(R Z1733 u38 38),Z6623,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u127 Z2852 127),Z3814⟩,⟨⟨Z719,(R (R (R Z5555 u38 38) u90 90) u102 102),Z719,Z719⟩,⟨Z2040,Z7003,Z2040,Z2040⟩,(R u108 Z3100 108),(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u81 81),Z5875,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2351,(R Z7553 u88 88),Z2351,Z2351⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z5038 u76 76) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6379 u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u113 Z2632 113),Z3632⟩,⟨⟨(R u79 Z550 79),(R Z5419 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1810,Z6738,Z1810,Z1810⟩,(R u49 Z2921 49),Z3863⟩,⟨⟨(R u79 Z744 79),(R (R Z5620 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,(R Z7107 u28 28),Z2083,Z2083⟩,(R u127 Z3151 127),(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4886 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),Z6007,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2384,(R Z7643 u28 28),Z2384,Z2384⟩,Z3372⟩,⟨⟨Z365,(R Z5111 u90 90),Z365,Z365⟩,⟨Z1500,(R Z6478 u28 28),Z1500,Z1500⟩,(R u49 Z2719 49),Z3690⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1912,(R Z6823 u28 28),Z1912,Z1912⟩,Z2984,Z3980⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2142,Z7139,Z2142,Z2142⟩,Z3200,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4923 u76 76) u90 90),Z164,Z164⟩,⟨Z1260,Z6095,Z1260,Z1260⟩,⟨Z2454,(R Z7677 u28 28),Z2454,Z2454⟩,Z3452⟩,⟨⟨(R Z404 u88 88),(R (R Z5163 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6546,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u86 Z2783 86),Z3745⟩,⟨⟨Z691,(R (R Z5514 u90 90) u106 106),Z691,Z691⟩,⟨Z2009,(R Z6889 u28 28),Z2009,Z2009⟩,(R u127 Z3049 127),(R Z4104 u76 76)⟩,⟨⟨Z951,(R (R Z5794 u38 38) u102 102),Z951,Z951⟩,⟨(R u108 Z2219 108),(R Z7341 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3227,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4814 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u82 Z1012 82) 116),(R (R Z5814 u38 38) u102 102),(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨Z2331,(R Z7521 u88 88),Z2331,Z2331⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5016 u76 76) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6302 u28 28),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u113 Z2535 113),Z7781,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3579⟩,⟨⟨Z478,(R Z5273 u100 100),Z478,Z478⟩,⟨(R Z1737 u38 38),Z6659,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2881 u52 52),Z3826⟩,⟨⟨Z723,(R (R Z5559 u90 90) u106 106),Z723,Z723⟩,⟨Z2050,(R Z7068 u88 88),Z2050,Z2050⟩,(R u116 Z3108 116),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1110 86),Z5939,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2358,(R Z7566 u88 88),Z2358,Z2358⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z331 79),Z5070,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1468 u31 31),(R Z6402 u28 28),(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R u113 Z2636 113),Z3641⟩,⟨⟨(R u79 Z557 79),(R Z5428 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1815 u100 100),(R Z6781 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2946 113),Z3873⟩,⟨⟨(R u79 Z749 79),(R (R Z5624 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2108,(R Z7114 u28 28),Z2108,Z2108⟩,(R u127 Z3162 127),(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4897,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1187 32),Z6031,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2398 u102 102),(R Z7650 u28 28),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3394⟩,⟨⟨Z375,(R Z5120 u106 106),Z375,Z375⟩,⟨Z1506,(R Z6490 u28 28),Z1506,Z1506⟩,(R u113 Z2733 113),Z3699⟩,⟨⟨(R u79 Z656 79),(R (R Z5478 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1922 u102 102),Z6829,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2990,(R Z4024 u106 106)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2146,Z7152,Z2146,Z2146⟩,Z3211,(R (R (R Z4742 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4934 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6115 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2479 u44 44),Z7688,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3460⟩,⟨⟨(R u1 Z414 1),(R Z5175 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z6563,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,Z2806,Z3756⟩,⟨⟨Z697,(R Z5529 u90 90),Z697,Z697⟩,⟨Z2022,(R (R Z6947 u28 28) u88 88),Z2022,Z2022⟩,(R u127 Z3057 127),(R Z4152 u100 100)⟩,⟨⟨Z962,(R (R (R Z5798 u38 38) u102 102) u106 106),Z962,Z962⟩,⟨Z2241,(R Z7433 u28 28),Z2241,Z2241⟩,(R u63 Z3233 63),(R Z4770 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4822 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z5824,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2341,(R Z7527 u88 88),Z2341,Z2341⟩,(R u63 Z3265 63)⟩,⟨⟨Z275,(R (R (R Z5023 u38 38) u76 76) u102 102),Z275,Z275⟩,⟨Z1381,Z6347,Z1381,Z1381⟩,⟨(R u49 Z2547 49),Z7793,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3613⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5280 u38 38) u102 102),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1765,Z6699,Z1765,Z1765⟩,(R u116 Z2891 116),Z3832⟩,⟨⟨(R u15 Z732 15),(R (R Z5569 u90 90) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2065,(R Z7085 u88 88),Z2065,Z2065⟩,(R u108 Z3113 108),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5959,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2367,(R Z7633 u28 28),Z2367,Z2367⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z341 79),(R (R Z5093 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1478,Z6423,Z1478,Z1478⟩,(R u116 Z2691 116),Z3654⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5440,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1831,(R Z6797 u88 88),Z1831,Z1831⟩,(R u113 Z2955 113),Z3878⟩,⟨⟨(R u79 Z757 79),(R (R Z5674 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2125,Z7119,Z2125,Z2125⟩,(R u127 Z3166 127),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4903,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1192,(R Z6055 u28 28),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7656 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3418⟩,⟨⟨Z386,(R (R (R Z5148 u38 38) u100 100) u102 102),Z386,Z386⟩,⟨(R u32 Z1513 32),Z6499,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u113 Z2744 113),Z3716⟩,⟨⟨(R u79 Z660 79),(R Z5491 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1980,Z6842,Z1980,Z1980⟩,(R (R (R Z3015 u90 90) u106 106) u114 114),Z4040⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5770 u100 100) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2156,Z7169,Z2156,Z2156⟩,Z3217,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4963 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),Z6135,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2497 108),Z7699,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3510⟩,⟨⟨(R u65 Z437 65),Z5210,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6575,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2834 127),Z3762⟩,⟨⟨Z706,(R (R (R Z5544 u90 90) u100 100) u106 106),Z706,Z706⟩,⟨Z2028,(R Z6955 u88 88),Z2028,Z2028⟩,Z3071,(R Z4316 u90 90)⟩,⟨⟨Z970,(R (R Z5802 u38 38) u102 102),Z970,Z970⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R (R Z7502 u28 28) u88 88),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,(R u63 Z3239 63),Z4780⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4829 u38 38) u102 102),Z35,Z35⟩,⟨(R u86 Z1057 86),(R Z5845 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2345,(R Z7546 u88 88),Z2345,Z2345⟩,(R u63 Z3269 63)⟩,⟨⟨(R u86 Z287 86),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1393,(R Z6362 u88 88),Z1393,Z1393⟩,(R u116 (R u113 Z2621 113) 116),Z3617⟩,⟨⟨Z512,(R (R Z5284 u38 38) u102 102),Z512,Z512⟩,⟨Z1789,Z6720,Z1789,Z1789⟩,(R u116 Z2902 116),Z3854⟩,⟨⟨(R u15 Z739 15),(R (R Z5589 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7091 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3124,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4873 u38 38) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1129,Z5990,Z1129,Z1129⟩,⟨(R Z2372 u38 38),(R Z7637 u28 28),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3324⟩,⟨⟨Z353,Z5101,Z353,Z353⟩,⟨Z1495,(R Z6454 u28 28),Z1495,Z1495⟩,(R u116 (R (R Z2697 u100 100) u114 114) 116),Z3668⟩,⟨⟨Z618,(R (R (R Z5464 u38 38) u100 100) u102 102),Z618,Z618⟩,⟨(R Z1893 u38 38),(R Z6819 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2965,Z3882⟩,⟨⟨(R u15 Z762 15),(R (R Z5679 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2133 u106 106),Z7130,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3195,Z4680⟩⟩,⟨⟨⟨Z158,(R (R Z4914 u76 76) u106 106),Z158,Z158⟩,⟨Z1235,Z6071,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7667 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3434⟩,⟨⟨(R Z400 u88 88),(R (R Z5159 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1536,Z6535,Z1536,Z1536⟩,(R (R Z2777 u22 22) u38 38),Z3735⟩,⟨⟨Z682,Z5505,Z682,Z682⟩,⟨Z2002,Z6870,Z2002,Z2002⟩,(R u63 Z3024 63),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z940,(R (R Z5790 u38 38) u102 102),Z940,Z940⟩,⟨(R Z2212 u44 44),(R Z7332 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3222,Z4755⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,Z6155,Z1307,Z1307⟩,⟨(R u49 Z2510 49),Z7740,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3525⟩,⟨⟨(R u65 Z447 65),Z5219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6599,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2846 127),Z3771⟩,⟨⟨Z712,(R (R Z5550 u90 90) u100 100),Z712,Z712⟩,⟨Z2036,(R Z6975 u28 28),Z2036,Z2036⟩,(R (R (R Z3095 u28 28) u44 44) u52 52),Z4356⟩,⟨⟨(R u82 Z998 82),(R (R Z5806 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2295,(R (R Z7506 u28 28) u88 88),Z2295,Z2295⟩,(R u127 Z3248 127),(R Z4803 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21518 ok21518)
