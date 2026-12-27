import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s22640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066832859176) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 122609640030268) (lf 101716168335525) (lf 101716168335525)) (node (lf 16443400341) (lf 1098971775351963690) (lf 16443400341) (lf 16443400341)) (lf 3187075)) (node (node (lf 3020038157) (lf 138546787581998) (lf 3020038157) (lf 3020038157)) (node (lf 7583637521) (lf 9002677717688710758412) (lf 7583637521) (lf 7583637521)) (node (lf 1925351) (lf 1062960569982206012) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 1237015) (lf 1004400582834143244) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 828743699323617300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1135039063399416036) (lf 10940022812)) (node (node (lf 1564827) (lf 1099000915631702052) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 1098968476816998436) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13872528070710125199416) (lf 102264245534736))) (node (node (node (lf 1335435) (lf 1134999473396383784) (lf 1335435) (lf 1335435)) (node (lf 1053936882281627786) (lf 122610311200836) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 120410684874907) (lf 990889780730888242) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 774704907479523460) (lf 12214796342) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816619585683) (lf 765688906493804556) (lf 102816619585683) (lf 102816619585683)) (node (lf 7315693637) (lf 129749620490308) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 1269787) (lf 1098983321835044876) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 1098959680724058132) (lf 66524279136297) (lf 66524279136297)) (lf 7584194641) (lf 1597486)) (node (node (lf 352291) (lf 122606955495466) (lf 352291) (lf 352291)) (node (lf 7315480645) (lf 1098968476817162276) (lf 7315480645) (lf 7315480645)) (lf 68727732084797) (lf 1134992876326060056))) (node (node (node (lf 1105927) (lf 131952938975276) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 1004423676739420234) (lf 4094009357) (lf 4094009357)) (node (lf 8389369885) (lf 990893079265771576) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 5435957261) (lf 786518) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299827) (lf 1062926485121630220) (lf 64325524299827) (lf 64325524299827)) (node (lf 66527500754985) (lf 8707854105766852788298) (lf 66527500754985) (lf 66527500754985)) (lf 3342697)) (node (node (lf 33537319477269) (lf 909832138022010900) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 747687705076613156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577880243) (lf 14631067738)) (node (node (lf 125906229469349) (lf 122607492448306) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124504285802479628) (lf 828753596270444582) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1153060609606975708) (lf 16912449560))) (node (node (node (lf 1138699) (lf 12214255662) (lf 1138699) (lf 1138699)) (node (lf 129753983254668) (lf 1062972121699680338) (lf 129753983254668) (lf 129753983254668)) (node (lf 106390194929471084095471648) (lf 101162049732664) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309875)) (node (node (lf 14161240211) (lf 9298239996915272777818) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025331) (lf 1098955282677628940) (lf 134702591025331) (lf 134702591025331)) (lf 16040943787) (lf 3219847)) (node (node (lf 720662262378037388) (lf 105014366797860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570745373) (lf 8117369123332002562084) (lf 68723570745373) (lf 68723570745373)) (lf 1135041812513980596) (lf 8855139796094808195088)) (node (node (lf 1035927981128999074) (lf 1004413779926663224) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6510223377) (lf 9002812842170206535722) (lf 6510223377) (lf 6510223377)) (lf 2056383) (lf 9297996768450533867548)))) (node (node (node (node (lf 90119) (lf 837761896110571560) (lf 90119) (lf 90119)) (node (lf 101166412513444) (lf 129755190755388) (lf 101166412513444) (lf 101166412513444)) (node (lf 16443482261) (lf 93465468338218) (lf 16443482261) (lf 16443482261)) (lf 3326211)) (node (node (lf 86321394720907) (lf 119858847760436) (lf 86321394720907) (lf 86321394720907)) (node (lf 1369155862324903952) (lf 738667308729532428) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1990891) (lf 129749620490300) (lf 1990891) (lf 1990891)) (lf 3359055)) (node (node (lf 5838675991) (lf 122604942229516) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 828743702276407316) (lf 135802102669491) (lf 135802102669491)) (lf 1135039063399366828) (lf 11274838056)) (node (node (lf 1564815) (lf 105014501015590) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 90166933356580) (lf 1663051) (lf 1663051)) (lf 8389615675) (lf 119856431841296))) (node (node (node (lf 1409392645) (lf 94564442816556) (lf 1409392645) (lf 1409392645)) (node (lf 3020251173) (lf 129757338239044) (lf 3020251173) (lf 3020251173)) (node (lf 9224371956933029609626) (lf 1098976173398474802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522845)) (node (node (lf 3154239499) (lf 12483035194) (lf 3154239499) (lf 3154239499)) (node (lf 6863008549520194945170) (lf 828739301277106188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6778560549) (lf 129749620686916) (lf 6778560549) (lf 6778560549)) (lf 3473761)) (node (node (lf 10537361555) (lf 860278798225293332) (lf 10537361555) (lf 10537361555)) (node (lf 66524279119897) (lf 990873288056635412) (lf 66524279119897) (lf 66524279119897)) (lf 140753663541484) (lf 13087719478)) (node (node (lf 1400995) (lf 990896932791222314) (lf 1400995) (lf 1400995)) (node (lf 7315480589) (lf 1098968476817358884) (lf 7315480589) (lf 7315480589)) (lf 68726792364093) (lf 94566053412888))) (node (node (node (lf 1237127) (lf 8855364991469339918380) (lf 1237127) (lf 1237127)) (node (lf 59927477723173) (lf 1062972121162809418) (lf 59927477723173) (lf 59927477723173)) (node (lf 16980353181) (lf 101159767932984) (lf 16980353181) (lf 16980353181)) (lf 3424553)) (node (node (lf 87970662170764) (lf 14630518874) (lf 87970662170764) (lf 87970662170764)) (node (lf 33538930286629) (lf 990868890010025996) (lf 33538930286629) (lf 33538930286629)) (node (lf 13282196222757368004648) (lf 1062970465587003472) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3482023)) (node (node (lf 51131384569869) (lf 990896931314827284) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 765702101170208804) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2007157) (lf 16107462768)) (node (node (lf 8412526037914533249156) (lf 1004423675128807474) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465358) (lf 91264834306086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1056891) (lf 8043537106642709839900))) (node (node (node (lf 9597722763) (lf 1135009369000722478) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 1062972122370768988) (lf 3154436111) (lf 3154436111)) (node (lf 942181) (lf 9003002001051137835064) (lf 942181) (lf 942181)) (lf 3522871)) (node (node (lf 15944596496389) (lf 138546787582048) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 6567779561946705330196) (lf 101716973625493) (lf 101716973625493)) (lf 9224444023324234301610) (lf 3506557)) (node (node (lf 990879889489035404) (lf 105014366879780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 828752496758816804) (lf 1564735) (lf 1564735)) (lf 7986667575) (lf 94567664025616)) (node (node (lf 1384489) (lf 990896933730746424) (lf 1384489) (lf 1384489)) (node (lf 50033618214931) (lf 7453313361573549899818) (lf 50033618214931) (lf 50033618214931)) (lf 1958079) (lf 131951865233436)))) (node (node (node (node (lf 1138821) (lf 11275075624) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622626) (lf 12818366532) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12618104422856248573974) (lf 828760191998033970) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178773)) (node (node (lf 95117487743109) (lf 138550545711156) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 738667310071709708) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990819) (lf 5369282628) (lf 1990819) (lf 1990819)) (lf 3277139)) (node (node (lf 100065692762246) (lf 1004413776973873164) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925142) (lf 909808493555843092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175194347) (lf 11544059948)) (node (node (lf 6509830173) (lf 945860936248999974) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 909817290051633188) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980599003) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 9297969755648862617644) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 122609640030278) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725987057755) (lf 1098976173398556722) (lf 68725987057755) (lf 68725987057755)) (lf 3522847)) (node (node (lf 5301985295) (lf 9298140900131284402234) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 8117396131735627300876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892455) (lf 129749620490310) (lf 1892455) (lf 1892455)) (lf 3162467)) (node (node (lf 12550627475) (lf 1004400583371014164) (lf 12550627475) (lf 12550627475)) (node (lf 12416630964) (lf 1098959680724336660) (lf 12416630964) (lf 12416630964)) (lf 17181843692) (lf 13087752250)) (node (node (lf 88255274414894044227608610) (lf 1062972119015325738) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7315628113) (lf 8117333095634495160358) (lf 7315628113) (lf 7315628113)) (lf 114852675792889672121417788) (lf 12214255640))) (node (node (node (lf 11342585991) (lf 9298140892434703007788) (lf 11342585991) (lf 11342585991)) (node (lf 95119232770189) (lf 120959097602128) (lf 95119232770189) (lf 95119232770189)) (node (lf 778331) (lf 101162049634360) (lf 778331) (lf 778331)) (lf 3326251)) (node (node (lf 5570453523) (lf 983136) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864357) (lf 76971183226892) (lf 64325255864357) (lf 64325255864357)) (node (lf 7315742795) (lf 1062970465587101788) (lf 7315742795) (lf 7315742795)) (lf 3309941)) (node (node (lf 85837127663780156267462668) (lf 1062972117538930708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 8117333094534983532580) (lf 33539064504349) (lf 33539064504349)) (lf 13724936103172250566708) (lf 16912769148)) (node (node (lf 30239724199943) (lf 1098983324385181746) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 91266444984358) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2105595) (lf 774704904257503260))) (node (node (node (lf 11476787339) (lf 786478) (lf 11476787339) (lf 11476787339)) (node (lf 3154485265) (lf 129757338239080) (lf 3154485265) (lf 3154485265)) (node (lf 843811) (lf 5369266236) (lf 843811) (lf 843811)) (lf 3277117)) (node (node (lf 99516339626131) (lf 14965932095) (lf 99516339626131) (lf 99516339626131)) (node (lf 828761849185206420) (lf 738671708118220820) (lf 828761849185206420) (lf 828761849185206420)) (lf 110016824881924623630630956) (lf 3408255)) (node (node (lf 86441664369572614215221262) (lf 105014366961700) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 9002839860469435924516) (lf 1564859) (lf 1564859)) (lf 66528440393785) (lf 9664053264)) (node (node (lf 3825541159) (lf 1062972119954849848) (lf 3825541159) (lf 3825541159)) (node (lf 14698569875) (lf 909820588183748650) (lf 14698569875) (lf 14698569875)) (lf 8658067569) (lf 9298140883638609985564)))) (node (node (node (node (lf 1138823) (lf 927833888658145320) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 12818448452) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510733439179) (lf 9002839868166017318962) (lf 121510733439179) (lf 121510733439179)) (lf 3375385)) (node (node (lf 702640716170477700) (lf 113261912113206) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945179827) (lf 747674507984289804) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852597349) (lf 1062960569982206020) (lf 7852597349) (lf 7852597349)) (lf 3424599)) (node (node (lf 10330428900450345598996) (lf 105012756545548) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813353) (lf 1098959680723976212) (lf 31339772813353) (lf 31339772813353)) (lf 16040911055) (lf 94568939520044)) (node (node (lf 10805813393) (lf 1098983323579875366) (lf 10805813393) (lf 10805813393)) (node (lf 6241787979) (lf 945846087204864036) (lf 6241787979) (lf 6241787979)) (lf 16846250203) (lf 1080943082923098128))) (node (node (node (lf 1351813) (lf 113261241024556) (lf 1351813) (lf 1351813)) (node (lf 59927477723179) (lf 129757338239046) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605853) (lf 101159633649720) (lf 68725718605853) (lf 68725718605853)) (lf 3260709)) (node (node (lf 13892706443) (lf 131955220676686) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 76970512056332) (lf 31339638579221) (lf 31339638579221)) (node (lf 6912794663) (lf 1062960569982255178) (lf 6912794663) (lf 6912794663)) (lf 3178857)) (node (node (lf 14698373275) (lf 122605479100436) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 747687702660694052) (lf 1531963) (lf 1531963)) (lf 7718199347) (lf 1080966176089964602)) (node (node (lf 99517413531813) (lf 122607492366386) (lf 99517413531813) (lf 99517413531813)) (node (lf 6241689613) (lf 8117369124431514189862) (lf 6241689613) (lf 6241689613)) (lf 141304224719085) (lf 14630469656))) (node (node (node (lf 1187973) (lf 837768490630152238) (lf 1187973) (lf 1187973)) (node (lf 95119165653132) (lf 129755190755408) (lf 95119165653132) (lf 95119165653132)) (node (lf 1827023) (lf 8117477220718175928376) (lf 1827023) (lf 1827023)) (lf 3244337)) (node (node (lf 14161191059) (lf 16912449656) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299797) (lf 945832893065330700) (lf 64325524299797) (lf 64325524299797)) (lf 16846266603) (lf 3424633)) (node (node (lf 121506572230797) (lf 860280998322323492) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 6789203550022498926628) (lf 68723570860061) (lf 68723570860061)) (lf 16980549861) (lf 819734300642705424)) (node (node (lf 100616656707719) (lf 105015709040696) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465169) (lf 909818391173873702) (lf 5436465169) (lf 5436465169)) (lf 2105535) (lf 85769960407068))) (node (node (node (lf 13624500363) (lf 113256140750894) (lf 13624500363) (lf 13624500363)) (node (lf 7583686673) (lf 6051198665889813790732) (lf 7583686673) (lf 7583686673)) (node (lf 1925349) (lf 129749620408380) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 10537312389) (lf 860278797688422412) (lf 10537312389) (lf 10537312389)) (node (lf 1098977826827436180) (lf 9002776801278559600660) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 139104396091621) (lf 286744)) (node (node (lf 1564833) (lf 105014367158308) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 90165322678308) (lf 614467) (lf 614467)) (lf 113643749955258445950943288) (lf 810727104206766096)) (node (node (lf 7046766629) (lf 14965833788) (lf 7046766629) (lf 7046766629)) (node (lf 2007251) (lf 1098971775351881770) (lf 2007251) (lf 2007251)) (lf 8657969249) (lf 6715425583125804515368))))) (node (node (node (node (node (lf 90117) (lf 819747497601056808) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 120959097602108) (lf 11342766245) (lf 11342766245)) (node (lf 2007261) (lf 909820588586516522) (lf 2007261) (lf 2007261)) (lf 3219847)) (node (node (lf 1946263557) (lf 100067638165556) (lf 1946263557) (lf 1946263557)) (node (lf 1369119578441187344) (lf 6125057699778824273932) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1990887) (lf 1098989367538040892) (lf 1990887) (lf 1990887)) (lf 3293511)) (node (node (lf 1677910035) (lf 860288693293219852) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 828743699860488212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1080994218402152620) (lf 13087506460)) (node (node (lf 1826971) (lf 860280998456541222) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 909817289648930852) (lf 47834057990151) (lf 47834057990151)) (lf 2056315) (lf 8855274904083629555728))) (node (node (node (lf 1597579) (lf 1134999473396580392) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 12818645060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9224371956933029675210) (lf 1098976173398392882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 8707628891700623392780) (lf 133603213631667) (lf 133603213631667)) (node (lf 7315693605) (lf 134148203872324) (lf 7315693605) (lf 7315693605)) (lf 3375457)) (node (node (lf 3959660571) (lf 1099000914021089292) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136281) (lf 909808495569223700) (lf 66524279136281) (lf 66524279136281)) (lf 8657969257) (lf 12080930868)) (node (node (lf 417827) (lf 105014769516586) (lf 417827) (lf 417827)) (node (lf 5033730061) (lf 8707854084876131860516) (lf 5033730061) (lf 5033730061)) (lf 68727329366109) (lf 11274616856))) (node (node (node (lf 4764852231) (lf 11543707692) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 111063493050442) (lf 7315365933) (lf 7315365933)) (node (lf 16980353243) (lf 101162049568824) (lf 16980353243) (lf 16980353243)) (lf 3227943)) (node (node (lf 10035389081661512728588) (lf 16107044950) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 29140480991253) (lf 1098955282677465100) (lf 29140480991253) (lf 29140480991253)) (node (lf 13282196226605860044900) (lf 1062960569982451786) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244397)) (node (node (lf 33537050976269) (lf 1004413777510744084) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 8707610890496253411364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16846315699) (lf 14631329882)) (node (node (lf 125906229502117) (lf 122607492530226) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 828753597881057318) (lf 1695823) (lf 1695823)) (lf 1153060609606910172) (lf 131949449314328))) (node (node (node (lf 2885787659) (lf 12482723886) (lf 2885787659) (lf 2885787659)) (node (lf 3154468903) (lf 1098993770618060882) (lf 3154468903) (lf 3154468903)) (node (lf 12987084341976450596896) (lf 1062950674377605176) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3359031)) (node (node (lf 14161436819) (lf 1135026961187274842) (lf 14161436819) (lf 14161436819)) (node (lf 99517816152213) (lf 8707854071681992327180) (lf 99517816152213) (lf 99517816152213)) (lf 16846250187) (lf 3375485)) (node (node (lf 990879889489084564) (lf 122606552842276) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11658617006051033448476) (lf 9002812838871671652388) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 8121147507) (lf 702640714760290320)) (node (node (lf 1035920284480454790) (lf 101160438980664) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965201) (lf 828755793951522858) (lf 7583965201) (lf 7583965201)) (lf 2023663) (lf 113260167282716)))) (node (node (node (node (lf 155659) (lf 113260972589096) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 129757338239036) (lf 1400875) (lf 1400875)) (node (lf 134155184259220) (lf 1062942977796210730) (lf 134155184259220) (lf 134155184259220)) (lf 3350935)) (node (node (lf 95117487743115) (lf 12080382004) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 738667309266403340) (lf 1466419) (lf 1466419)) (node (lf 1925315) (lf 134148203872316) (lf 1925315) (lf 1925315)) (lf 3408207)) (node (node (lf 5838921751) (lf 105012756250636) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 8707691946493453205524) (lf 100617327796375) (lf 100617327796375)) (lf 1957999) (lf 13087604776)) (node (node (lf 8191210140627507527822) (lf 105014501081126) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6107553867) (lf 1062939679261229092) (lf 6107553867) (lf 6107553867)) (lf 8255135803) (lf 9664462864))) (node (node (node (lf 2483134469) (lf 1080958476085477420) (lf 2483134469) (lf 2483134469)) (node (lf 4094009387) (lf 134153237332036) (lf 4094009387) (lf 4094009387)) (node (lf 9224371956382669815962) (lf 9002920932959310135346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359007)) (node (node (lf 5301723147) (lf 131953878499386) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273753084066) (lf 828739301813977100) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443613413) (lf 134148204068932) (lf 16443613413) (lf 16443613413)) (lf 3490145)) (node (node (lf 10537361547) (lf 860280997248581652) (lf 10537361547) (lf 10537361547)) (node (lf 66524279021593) (lf 1062930883168305172) (lf 66524279021593) (lf 66524279021593)) (lf 16175186156) (lf 12482723875)) (node (node (lf 1466531) (lf 1004423674591936554) (lf 1466531) (lf 1466531)) (node (lf 6241787973) (lf 9003074047650059616292) (lf 6241787973) (lf 6241787973)) (lf 114852675792889672658419804) (lf 376856))) (node (node (node (lf 1368199) (lf 1080958476085805100) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 1098989372571549770) (lf 59926403915789) (lf 59926403915789)) (node (lf 138553297944732) (lf 909828284765208632) (lf 138553297944732) (lf 138553297944732)) (lf 3162411)) (node (node (lf 1204243) (lf 14630715482) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 76972793823244) (lf 33538930286613) (lf 33538930286613)) (node (lf 13282196226605860044840) (lf 1098999263142838352) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178869)) (node (node (lf 85837127537679366701088780) (lf 1004423673115541524) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998013082) (lf 765702101304426532) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 68727597867061) (lf 16107724912)) (node (node (lf 8412526040113556504708) (lf 105015306682418) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929432590) (lf 990883183661121574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056887) (lf 756690505747988508))) (node (node (node (lf 10403029131) (lf 13825065006) (lf 10403029131) (lf 10403029131)) (node (lf 7449468967) (lf 1098999268176199772) (lf 7449468967) (lf 7449468967)) (node (lf 876647) (lf 1062950674377801784) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 29139004497941) (lf 1135039055815180400) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 6789140490831622602772) (lf 134702591025317) (lf 134702591025317)) (lf 1941613) (lf 3539325)) (node (node (lf 270363) (lf 122606552924196) (lf 270363) (lf 270363)) (node (lf 516155) (lf 8117396144929766834212) (lf 516155) (lf 516155)) (lf 16577880247) (lf 7600833256674315042832)) (node (node (lf 2751782949) (lf 1004423675531460664) (lf 2751782949) (lf 2751782949)) (node (lf 12470512451469747699730) (lf 828755795293700138) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9445859000902036996286) (lf 10469965852)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 14965850180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 828760193340211250) (lf 1794139) (lf 1794139)) (lf 3277077)) (node (node (lf 95118293082253) (lf 927840485727911988) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031319405306755432466) (lf 738667311682322444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929278100447367282850) (lf 111056043720772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293523)) (node (node (lf 31337759301653) (lf 945860934504169484) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 81369229656084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16175194343) (lf 13087637548)) (node (node (lf 2214797329) (lf 990896932522786854) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 8117477209723059650596) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980598971) (lf 927820694518611984))) (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 122610311200838) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555816989) (lf 9003001997752602951730) (lf 53332555816989) (lf 53332555816989)) (lf 3178789)) (node (node (lf 9731956875) (lf 1135009369001033786) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 828739304229896204) (lf 1482805) (lf 1482805)) (node (lf 7986815079) (lf 1099008059235991622) (lf 7986815079) (lf 7986815079)) (lf 3195235)) (node (node (lf 14698111123) (lf 860288693830090772) (lf 14698111123) (lf 14698111123)) (node (lf 101717040857256) (lf 9003074038853966594068) (lf 101717040857256) (lf 101717040857256)) (lf 1990771) (lf 927843788759089210)) (node (node (lf 88255274378863047984037892) (lf 1098983323848310826) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241787917) (lf 765703203097755686) (lf 6241787917) (lf 6241787917)) (lf 114852675792886373586534460) (lf 12482723864))) (node (node (node (lf 1187975) (lf 1135001672419639340) (lf 1187975) (lf 1187975)) (node (lf 130303739125925) (lf 122610311200848) (lf 130303739125925) (lf 130303739125925)) (node (lf 778327) (lf 1062950674377506872) (lf 778327) (lf 778327)) (lf 3391789)) (node (node (lf 10134659219) (lf 16912449632) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 909804095912099852) (lf 64325255864341) (lf 64325255864341)) (node (lf 7315742763) (lf 1099008059235991656) (lf 7315742763) (lf 7315742763)) (lf 3342709)) (node (node (lf 85837127663781805736230924) (lf 1098983322371915796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 765702103586127908) (lf 68723570860085) (lf 68723570860085)) (lf 16980549875) (lf 16912449603)) (node (node (lf 56628540203047) (lf 1099000916571226162) (lf 56628540203047) (lf 56628540203047)) (node (lf 130856783569038) (lf 1062940778772856870) (lf 130856783569038) (lf 130856783569038)) (lf 2105591) (lf 9297933718055750565916))) (node (node (node (lf 13624270987) (lf 16107044910) (lf 13624270987) (lf 13624270987)) (node (lf 7583686701) (lf 134153237332072) (lf 7583686701) (lf 7583686701)) (node (lf 942187) (lf 120952453627964) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 10537312403) (lf 860268902083624972) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296319140) (lf 8707601874500905631764) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 139104396091627) (lf 3506559)) (node (node (lf 1319067) (lf 945860936114782244) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 90164517371940) (lf 1564855) (lf 1564855)) (lf 66528440295481) (lf 6715425569931664982032)) (node (node (lf 7046766631) (lf 1098983324787834936) (lf 7046766631) (lf 7046766631)) (node (lf 16309182611) (lf 93463857561642) (lf 16309182611) (lf 16309182611)) (lf 8658067553) (lf 94569274638376)))) (node (node (node (node (lf 1204359) (lf 8855364989270316662824) (lf 1204359) (lf 1204359)) (node (lf 129205167022219) (lf 14965932100) (lf 129205167022219) (lf 129205167022219)) (node (lf 138003542139083) (lf 97861098766386) (lf 138003542139083) (lf 138003542139083)) (lf 3408153)) (node (node (lf 774698310208405636) (lf 119858981978166) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816485367955) (lf 747674509326467084) (lf 102816485367955) (lf 102816485367955)) (node (lf 7047258181) (lf 115454224498756) (lf 7047258181) (lf 7047258181)) (lf 3539287)) (node (node (lf 1261038683667218452) (lf 122604942589964) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339772813337) (lf 81369229721620) (lf 31339772813337) (lf 31339772813337)) (lf 1080995317913796814) (lf 1080958479508570156)) (node (node (lf 10805805200) (lf 860285396771553322) (lf 10805805200) (lf 10805805200)) (node (lf 7315529803) (lf 990882084149657636) (lf 7315529803) (lf 7315529803)) (lf 16846250171) (lf 79172891050000))) (node (node (node (lf 10000375941) (lf 11543429164) (lf 10000375941) (lf 10000375941)) (node (lf 4094009381) (lf 134153237332038) (lf 4094009381) (lf 4094009381)) (node (lf 8389402717) (lf 101159767867448) (lf 8389402717) (lf 8389402717)) (lf 3309861)) (node (node (lf 13892706439) (lf 13825409102) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 909804095509331980) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040911015) (lf 1098989367538090058) (lf 16040911015) (lf 16040911015)) (lf 3211625)) (node (node (lf 8043618171440365453450) (lf 105013293121556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 7453232293481722200100) (lf 33539064487979) (lf 33539064487979)) (lf 16577896691) (lf 13825761358)) (node (node (lf 95119098552453) (lf 105015306387506) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315431437) (lf 9002812839971183280166) (lf 7315431437) (lf 7315431437)) (lf 141304224653533) (lf 786456))) (node (node (node (lf 1384581) (lf 12080021550) (lf 1384581) (lf 1384581)) (node (lf 129753983303844) (lf 134155384815696) (lf 129753983303844) (lf 129753983303844)) (node (lf 12987084341976450695248) (lf 8707773031077955321912) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3326257)) (node (node (lf 12013723795) (lf 113256140816462) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 990868890010124300) (lf 64324987297813) (lf 64324987297813)) (lf 15906726091) (lf 3449251)) (node (node (lf 88521223348365) (lf 860285396368900132) (lf 88521223348365) (lf 88521223348365)) (node (lf 33538661785629) (lf 801730897652367396) (lf 33538661785629) (lf 33538661785629)) (lf 139104664461493) (lf 9663873040)) (node (node (lf 127005875314855) (lf 122607895085112) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 8707773021182350671910) (lf 62128917192783) (lf 62128917192783)) (lf 2056439) (lf 98966515908636))) (node (node (node (lf 7453250302387237781643) (lf 113257751363630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020234769) (lf 6789068428839538032652) (lf 3020234769) (lf 3020234769)) (node (lf 1990885) (lf 111056043720764) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 12147990677) (lf 860280996711710732) (lf 12147990677) (lf 12147990677)) (node (lf 1098979476296204436) (lf 801722101559345172) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 132507057823917) (lf 1335320)) (node (node (lf 1826977) (lf 1062954526426628132) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 990882084149493796) (lf 680003) (lf 680003)) (lf 13872528070710259515448) (lf 8855247882485865283600)) (node (node (lf 57728185999397) (lf 14965850172) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728661) (lf 93463857627178) (lf 1728661) (lf 1728661)) (lf 17249050865) (lf 98967321215016))))) (node (node (node (node (node (lf 155653) (lf 102265856147496) (lf 155653) (lf 155653)) (node (lf 12416524455) (lf 122610311200828) (lf 12416524455) (lf 12416524455)) (node (lf 1810581) (lf 8707773023381373927466) (lf 1810581) (lf 1810581)) (lf 3285391)) (node (node (lf 3020136461) (lf 102266661453876) (lf 3020136461) (lf 3020136461)) (node (lf 1369155862459154472) (lf 6272631652368769122316) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1892547) (lf 120952453726268) (lf 1892547) (lf 1892547)) (lf 3342663)) (node (node (lf 1677910023) (lf 1004403881369075724) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 7453313349478921994260) (lf 101717107957927) (lf 101717107957927)) (lf 1135039063399415980) (lf 11274616867)) (node (node (lf 1237135) (lf 860285396503117862) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 90165322743844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8389615731) (lf 113259361976336))) (node (node (node (lf 1597587) (lf 837764092583591980) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 14966128708) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191345281055680184474) (lf 97861904138290) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440925)) (node (node (lf 3154255887) (lf 113262180548666) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 801717704855011340) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852564549) (lf 1098993765584617540) (lf 7852564549) (lf 7852564549)) (lf 3408225)) (node (node (lf 6107144219) (lf 860277698713649172) (lf 6107144219) (lf 6107144219)) (node (lf 31339638497305) (lf 9002920916466635718676) (lf 31339638497305) (lf 31339638497305)) (lf 7584161873) (lf 13087703092)) (node (node (lf 1351843) (lf 122606955561002) (lf 1351843) (lf 1351843)) (node (lf 7315628107) (lf 9003001990056021557284) (lf 7315628107) (lf 7315628107)) (lf 68727329366077) (lf 1134999473395925016))) (node (node (node (lf 4765048839) (lf 138550008840236) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 122609103339594) (lf 7315234829) (lf 7315234829)) (node (lf 14832853149) (lf 1062950674377441336) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 9731956877) (lf 983126) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 909804095509397516) (lf 64324987412517) (lf 64324987412517)) (node (lf 108807751488355205487820840) (lf 1098989367538286666) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3285391)) (node (node (lf 51129237020685) (lf 122605479264276) (lf 51129237020685) (lf 51129237020685)) (node (lf 855786745484361882) (lf 6789167521225479897124) (lf 855786745484361882) (lf 855786745484361882)) (lf 16309182643) (lf 1335392)) (node (node (lf 6641602578041397330052) (lf 945860937054306354) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523139655) (lf 91264028999718) (lf 44535523139655) (lf 44535523139655)) (lf 1139548161054703836) (lf 6641584557038233780252))) (node (node (node (lf 5033271307) (lf 1080966172666970158) (lf 5033271307) (lf 5033271307)) (node (lf 3154468879) (lf 120959097700444) (lf 3154468879) (lf 3154468879)) (node (lf 843877) (lf 1098979471933440056) (lf 843877) (lf 843877)) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 131949449314400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1062926485121990668) (lf 134702322573477) (lf 134702322573477)) (lf 16846250155) (lf 3391869)) (node (node (lf 990879889489084556) (lf 105014366863396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11658900734477227950124) (lf 828752495416639524) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 8121147479) (lf 92368640737296)) (node (node (lf 8486322021408760414342) (lf 105015709139000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 828755794488393770) (lf 62128917192721) (lf 62128917192721)) (lf 2023647) (lf 10469687324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11274993704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 134153237332028) (lf 32438747504683) (lf 32438747504683)) (node (lf 47834326425623) (lf 8707854088174666743850) (lf 47834326425623) (lf 47834326425623)) (lf 3293453)) (node (node (lf 95118293049483) (lf 131953475846196) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439284441139) (lf 738667309400621068) (lf 32439284441139) (lf 32439284441139)) (node (lf 1925283) (lf 1062970465587003452) (lf 1925283) (lf 1925283)) (lf 3457359)) (node (node (lf 12282159251) (lf 122604942295052) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9002839851673342902292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7584210991) (lf 94568939110444)) (node (node (lf 2214830105) (lf 122606687141926) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 1098968476817063972) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980599027) (lf 131951059927056))) (node (node (node (lf 4630618117) (lf 1135001672419229740) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 134155384815684) (lf 3020251149) (lf 3020251149)) (node (lf 1810525) (lf 990889780731052082) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 3154239495) (lf 12483231802) (lf 3154239495) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 7453313345080875483148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15906676901) (lf 1099008059235991620) (lf 15906676901) (lf 15906676901)) (lf 3514795)) (node (node (lf 12550643867) (lf 1004396185324437524) (lf 12550643867) (lf 12550643867)) (node (lf 101717107974313) (lf 1098959680724140052) (lf 101717107974313) (lf 101717107974313)) (lf 140753663541484) (lf 12483584058)) (node (node (lf 1351717) (lf 105014769811498) (lf 1351717) (lf 1351717)) (node (lf 7315529797) (lf 6789167522324991524902) (lf 7315529797) (lf 7315529797)) (lf 114852675792889672658419772) (lf 8053440536))) (node (node (node (lf 11208351879) (lf 981879283209945132) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 1099000918181838922) (lf 59927477723149) (lf 59927477723149)) (node (lf 1826911) (lf 101160439021624) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 3422724115) (lf 138553095848026) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 1062926485121695756) (lf 64325524332597) (lf 64325524332597)) (node (lf 13282196226605860028456) (lf 129749620686928) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195253)) (node (node (lf 85837127663781805736280084) (lf 105013293416468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 7453250307880231714852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13724918087124272316468) (lf 1335416)) (node (node (lf 1368103) (lf 1062954527366152242) (lf 1368103) (lf 1368103)) (node (lf 130856783569098) (lf 1098969576328626214) (lf 130856783569098) (lf 130856783569098)) (lf 1007735) (lf 94568469331996))) (node (node (node (lf 11476770955) (lf 704558) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 1099000919389798492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 942183) (lf 9003074058645175894072) (lf 942183) (lf 942183)) (lf 3506491)) (node (node (lf 10182836929063844724740) (lf 105014501302310) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 738671706776043540) (lf 134702591025301) (lf 134702591025301)) (lf 8389533805) (lf 3359103)) (node (node (lf 270359) (lf 909832139095752740) (lf 270359) (lf 270359)) (node (lf 516151) (lf 828752498369429540) (lf 516151) (lf 516151)) (lf 16577781943) (lf 774698307187736592)) (node (node (lf 31338833174565) (lf 105015709335608) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 93463052255274) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105473) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 11275272232) (lf 1335429) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 111063492804676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398278219) (lf 8117396152626348228658) (lf 51133398278219) (lf 51133398278219)) (lf 3293461)) (node (node (lf 95118293049477) (lf 1080962874132398132) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816619602099) (lf 8707601870102859120652) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876069) (lf 990902974870536260) (lf 1876069) (lf 1876069)) (lf 3342675)) (node (node (lf 31338296188949) (lf 990896930777956364) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653868811560468630) (lf 990873288056471572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175194319) (lf 927836092177694764)) (node (node (lf 6509830169) (lf 105014501376038) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 909817291662245924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315739) (lf 8855364976076177129488))) (node (node (node (lf 1155205) (lf 102266124582956) (lf 1155205) (lf 1155205)) (node (lf 59926403964965) (lf 12818645062) (lf 59926403964965) (lf 59926403964965)) (node (lf 8389369947) (lf 1098976173398753330) (lf 8389369947) (lf 8389369947)) (lf 3195173)) (node (node (lf 9731956871) (lf 1135009369001230394) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 8707691942095406694412) (lf 33538930286643) (lf 33538930286643)) (node (lf 7047274567) (lf 990902974870585418) (lf 7047274567) (lf 7047274567)) (lf 3309923)) (node (node (lf 12550627467) (lf 1004403881905946644) (lf 12550627467) (lf 12550627467)) (node (lf 12416630952) (lf 6789149506826970382372) (lf 12416630952) (lf 12416630952)) (lf 7852679251) (lf 981886984287633466)) (node (node (lf 88255274414891845003001860) (lf 860288695843356722) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315529741) (lf 8707628905994274553894) (lf 7315529741) (lf 7315529741)) (lf 139105067245805) (lf 13825064984))) (node (node (node (lf 1384583) (lf 9298239971626505338924) (lf 1384583) (lf 1384583)) (node (lf 130303739125901) (lf 12818645072) (lf 130303739125901) (lf 130303739125901)) (node (lf 778319) (lf 1098979471933341752) (lf 778319) (lf 778319)) (lf 3359023)) (node (node (lf 10403094675) (lf 16107110512) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 8117477196528920117260) (lf 33538661720085) (lf 33538661720085)) (lf 7181262891) (lf 3252619)) (node (node (lf 86322065875085) (lf 1099000914557960212) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064438813) (lf 8707628904894762926116) (lf 33539064438813) (lf 33539064438813)) (lf 139104664576181) (lf 16913031292)) (node (node (lf 88859811084653856798556166) (lf 105015708975160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 91264834388006) (lf 6510223439) (lf 6510223439)) (lf 2105583) (lf 837755296490569756))) (node (node (node (lf 11476885643) (lf 983086) (lf 11476885643) (lf 11476885643)) (node (lf 3154452497) (lf 1099008064269221996) (lf 3154452497) (lf 3154452497)) (node (lf 106994141370981130044981282) (lf 129749620391996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 12147925139) (lf 1004384090159480844) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 9002749779680795328532) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 132507057873069) (lf 10939924496)) (node (node (lf 1319063) (lf 990896932388569124) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 90164651589668) (lf 565315) (lf 565315)) (lf 66528306077753) (lf 98965710602256)) (node (node (lf 57728185999399) (lf 1099000916973879352) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 93465468174378) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034801) (lf 837761893560336424)))) (node (node (node (node (lf 1597575) (lf 1080956277062631464) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 115461539381316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510733373595) (lf 909824986230259762) (lf 121510733373595) (lf 121510733373595)) (lf 3424537)) (node (node (lf 774704907479523466) (lf 12214599734) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213615283) (lf 747674510937079820) (lf 133603213615283) (lf 133603213615283)) (node (lf 7047258149) (lf 120952453726276) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 1261038684137005078) (lf 1062954524816015372) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 66524279136309) (lf 1098959680724041748) (lf 66524279136309) (lf 66524279136309)) (lf 1974385) (lf 1080958476085649452)) (node (node (lf 303139) (lf 860288695306485802) (lf 303139) (lf 303139)) (node (lf 5436432397) (lf 90166933454884) (lf 5436432397) (lf 5436432397)) (lf 16846119099) (lf 1080943083460100112))) (node (node (node (lf 11074117765) (lf 119858310889516) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 134155384815686) (lf 3020201997) (lf 3020201997)) (node (lf 6510321693) (lf 909828284765143096) (lf 6510321693) (lf 6510321693)) (lf 3326245)) (node (node (lf 927820697673220230) (lf 138552290541646) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661834789) (lf 76971183144972) (lf 33538661834789) (lf 33538661834789)) (node (lf 16577781927) (lf 945866979402203210) (lf 16577781927) (lf 16577781927)) (lf 3260777)) (node (node (lf 1286173) (lf 122605479165972) (lf 1286173) (lf 1286173)) (node (lf 33539064487963) (lf 747687703466000420) (lf 33539064487963) (lf 33539064487963)) (lf 16846332147) (lf 13826023502)) (node (node (lf 125905692598437) (lf 122607492431922) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315628045) (lf 828753594928267302) (lf 7315628045) (lf 7315628045)) (lf 139104664527069) (lf 16107044888))) (node (node (node (lf 1384593) (lf 1135006070465789998) (lf 1384593) (lf 1384593)) (node (lf 1062944631225090188) (lf 990907379560972370) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12986944728738600452128) (lf 9002920936257845018680) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162419)) (node (node (lf 14161207443) (lf 1080977167783559246) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 76972793921548) (lf 101716973740197) (lf 101716973740197)) (lf 15906726059) (lf 3506553)) (node (node (lf 121506840682637) (lf 860288694903832612) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 801730898189238308) (lf 68723570810925) (lf 68723570810925)) (lf 16980549813) (lf 79172890460176)) (node (node (lf 127005875298439) (lf 105015709057080) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750412305) (lf 91266445082662) (lf 53331750412305) (lf 53331750412305)) (lf 2056431) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 8053850158) (lf 1155085) (lf 1155085)) (node (lf 7583670313) (lf 666609714691473420) (lf 7583670313) (lf 7583670313)) (node (lf 1876163) (lf 990902974870536252) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 12147925125) (lf 1004396184787566604) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 801722102901522452) (lf 1499191) (lf 1499191)) (lf 139104396091565) (lf 548888)) (node (node (lf 1269911) (lf 1062972118612672548) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 90166933291044) (lf 1663171) (lf 1663171)) (lf 13872496543863466164280) (lf 100065222246416)) (node (node (lf 7046897705) (lf 122609103093820) (lf 7046897705) (lf 7046897705)) (node (lf 16443482323) (lf 1062942977796112426) (lf 16443482323) (lf 16443482323)) (lf 17249042672) (lf 810740298346299432))))) (node (node (node (node (node (lf 286725) (lf 7600896320263237877800) (lf 286725) (lf 286725)) (node (lf 12416524453) (lf 12818645052) (lf 12416524453) (lf 12416524453)) (node (lf 2007189) (lf 990885382684540970) (lf 2007189) (lf 2007189)) (lf 3293443)) (node (node (lf 80999653353768227677749252) (lf 113261777895476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124825265393434640) (lf 6789140486433576091660) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1892515) (lf 6979977276) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 3691192343) (lf 105012756185100) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 828743700665794580) (lf 101717107957911) (lf 101717107957911)) (lf 1135037413930598572) (lf 11275624488)) (node (node (lf 1826967) (lf 860288695038050342) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 990882084149559332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8389615707) (lf 9664380944))) (node (node (node (lf 7158066364012550996100) (lf 11543101484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 129755190755396) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029675162) (lf 1098976173398458418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 5301739535) (lf 119859250413626) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 9002812825677532119052) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852564517) (lf 1062970465587003460) (lf 7852564517) (lf 7852564517)) (lf 3440993)) (node (node (lf 6107389979) (lf 1004392886789505044) (lf 6107389979) (lf 6107389979)) (node (lf 66524279119913) (lf 945837291111841812) (lf 66524279119913) (lf 66524279119913)) (lf 111225898279995991999184976) (lf 12215148598)) (node (node (lf 1368227) (lf 945860936517435434) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 1062939679261524004) (lf 6241738765) (lf 6241738765)) (lf 68727329235005) (lf 11543085080))) (node (node (node (lf 1171591) (lf 927836087681400876) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 1062960575552520266) (lf 33538124849165) (lf 33538124849165)) (node (lf 139103053766813) (lf 1098979471933276216) (lf 139103053766813) (lf 139103053766813)) (lf 3326247)) (node (node (lf 10805715085) (lf 16912449622) (lf 10805715085) (lf 10805715085)) (node (lf 64324987412501) (lf 76971183210508) (lf 64324987412501) (lf 64324987412501)) (node (lf 13282160193960349040680) (lf 1062964968028782672) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457393)) (node (node (lf 51131384569877) (lf 1004418175557320724) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078634) (lf 765702100633337892) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9224480056519836713138) (lf 1597536)) (node (node (lf 8412490009117514285188) (lf 990896933328093234) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 43435743043599) (lf 909818389160493094) (lf 43435743043599) (lf 43435743043599)) (lf 1153060609204256988) (lf 92369446043676))) (node (node (node (lf 5033517067) (lf 102262634922030) (lf 5033517067) (lf 5033517067)) (node (lf 7449468971) (lf 1062970471157170268) (lf 7449468971) (lf 7449468971)) (node (lf 876645) (lf 8707854095871248138296) (lf 876645) (lf 876645)) (lf 3506487)) (node (node (lf 1220629) (lf 1135039055815114848) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 9003074034455920082956) (lf 134702322573461) (lf 134702322573461)) (lf 15772246187) (lf 3416479)) (node (node (lf 990878240020267148) (lf 122606552907812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658900734476825231388) (lf 828752495953510436) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 8121147447) (lf 7600815242275805528080)) (node (node (lf 1035927981061849222) (lf 945860937456959544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 828755794622611498) (lf 1728595) (lf 1728595)) (lf 1958111) (lf 10469769244)))) (node (node (node (node (lf 1106053) (lf 119858042454056) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 134155384815676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104422856248672278) (lf 9003074050948594499626) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3457297)) (node (node (lf 86321394720901) (lf 12080578612) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 7453223273088327909388) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990851) (lf 1098999263142838332) (lf 1990851) (lf 1990851)) (lf 3162451)) (node (node (lf 12282159239) (lf 909832137485139980) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 81368424349716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731119) (lf 837764099630121004)) (node (node (lf 2214830097) (lf 909832139229970470) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 90165322760228) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980599019) (lf 9664659472))) (node (node (node (lf 2483200005) (lf 98967589650476) (lf 2483200005) (lf 2483200005)) (node (lf 7315234859) (lf 14965932102) (lf 7315234859) (lf 7315234859)) (node (lf 6510321755) (lf 1062947375842721842) (lf 6510321755) (lf 6510321755)) (lf 3490079)) (node (node (lf 5301723143) (lf 138550948364346) (lf 5301723143) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 828739302619283468) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443547813) (lf 1062960569982206022) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 14698127515) (lf 860285395295158292) (lf 14698127515) (lf 14698127515)) (node (lf 101717040857256) (lf 1062930883168501780) (lf 101717040857256) (lf 101717040857256)) (lf 17181843694) (lf 12482797626)) (node (node (lf 88253503491431971867082756) (lf 1062954526829281322) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436383245) (lf 765703200144965670) (lf 5436383245) (lf 5436383245)) (lf 114852675792889672658288700) (lf 12080021528))) (node (node (node (lf 11208417415) (lf 8855419034664868462636) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 122609640030288) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 794719) (lf 990893079265837112) (lf 794719) (lf 794719)) (lf 3244331)) (node (node (lf 5570207763) (lf 16107044960) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 1098955282677530636) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925227) (lf 1099008059235991632) (lf 1925227) (lf 1925227)) (lf 3277173)) (node (node (lf 85837127663781805736280076) (lf 1062954525352886292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 765702101975515172) (lf 33539064504365) (lf 33539064504365)) (lf 13724936101522781798452) (lf 1597560)) (node (node (lf 30239724216359) (lf 1062972119552196658) (lf 30239724216359) (lf 30239724216359)) (node (lf 122059683872910) (lf 91264834371622) (lf 122059683872910) (lf 122059683872910)) (lf 115457138689183988937637950) (lf 8043555121041219354652))) (node (node (node (lf 13624254603) (lf 14630469678) (lf 13624254603) (lf 13624254603)) (node (lf 3154485289) (lf 129755190755432) (lf 3154485289) (lf 3154485289)) (node (lf 843843) (lf 111055641018428) (lf 843843) (lf 843843)) (lf 3522875)) (node (node (lf 10182836931262867980292) (lf 14965850175) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322458773) (lf 738671707312914452) (lf 134702322458773) (lf 134702322458773)) (lf 8389500973) (lf 3383707)) (node (node (lf 221207) (lf 1004413778584485924) (lf 221207) (lf 221207)) (node (lf 516143) (lf 8707691955289546227748) (lf 516143) (lf 516143)) (lf 66528440393833) (lf 810727101253926928)) (node (node (lf 57727112241189) (lf 1062954527768805432) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309248211) (lf 93463186473002) (lf 16309248211) (lf 16309248211)) (lf 8658067577) (lf 8855419025868775440412)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 122609103093828) (lf 102815948431499) (lf 102815948431499)) (node (lf 104576584825608357357895706) (lf 828760194950823986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326229)) (node (node (lf 6346382602072256233604) (lf 102266795671606) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617462112403) (lf 9002749775282748817420) (lf 100617462112403) (lf 100617462112403)) (node (lf 7315726437) (lf 111057654333508) (lf 7315726437) (lf 7315726437)) (lf 3359063)) (node (node (lf 1261025489527685140) (lf 1004423672578670604) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1515577) (lf 1062930883168141332) (lf 1515577) (lf 1515577)) (lf 16040943823) (lf 981879287706239020)) (node (node (lf 6509830161) (lf 1062954526560845862) (lf 6509830161) (lf 6509830161)) (node (lf 5436432453) (lf 8707773020082839044132) (lf 5436432453) (lf 5436432453)) (lf 16846315707) (lf 8855419019271705673744))) (node (node (node (lf 1220741) (lf 8043618180232095678508) (lf 1220741) (lf 1220741)) (node (lf 33538124898317) (lf 129755190755398) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241869853) (lf 9003074055346641010738) (lf 6241869853) (lf 6241869853)) (lf 3227941)) (node (node (lf 13892722831) (lf 13825212494) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579237) (lf 76970377838604) (lf 31339638579237) (lf 31339638579237)) (node (lf 7047274535) (lf 111057654382666) (lf 7047274535) (lf 7047274535)) (lf 3342691)) (node (node (lf 14698111115) (lf 105013293056020) (lf 14698111115) (lf 14698111115)) (node (lf 12416614568) (lf 747687702123823140) (lf 12416614568) (lf 12416614568)) (lf 7852679219) (lf 102265520914490)) (node (node (lf 88255274414894044026257412) (lf 105015306321970) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315628101) (lf 9002776811174164250662) (lf 7315628101) (lf 7315628101)) (lf 139105067180253) (lf 704536))) (node (node (node (lf 11342585989) (lf 819754091852234798) (lf 11342585989) (lf 11342585989)) (node (lf 130303739076749) (lf 14966128720) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827035) (lf 909828285167910968) (lf 1827035) (lf 1827035)) (lf 3178801)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 8707773006888699510796) (lf 64325524299813) (lf 64325524299813)) (lf 16040960235) (lf 3375481)) (node (node (lf 121506572230805) (lf 860278799299035172) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860077) (lf 9002776810074652622884) (lf 68723570860077) (lf 68723570860077)) (lf 16443662517) (lf 810727101253746704)) (node (node (lf 88859811120682653817520134) (lf 122607895019576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965263) (lf 8117477210822571278374) (lf 7583965263) (lf 7583965263)) (lf 2105567) (lf 10469359644))) (node (node (node (lf 13624369291) (lf 16912449582) (lf 13624369291) (lf 13624369291)) (node (lf 7583686697) (lf 1099008066416705644) (lf 7583686697) (lf 7583686697)) (node (lf 1892581) (lf 134148203774012) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 99516339626117) (lf 860277698176778252) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 9002758786880050085908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 139104127639725) (lf 13087408144)) (node (node (lf 1319055) (lf 1004423674189283364) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 909817289648865316) (lf 581699) (lf 581699)) (lf 13872528070710259515496) (lf 7600869285471334072336)) (node (node (lf 3825541157) (lf 12818350140) (lf 3825541157) (lf 3825541157)) (node (lf 1810643) (lf 1062942977796046890) (lf 1810643) (lf 1810643)) (lf 8658034785) (lf 11274666024)))) (node (node (node (node (lf 1204363) (lf 92367030583336) (lf 1204363) (lf 1204363)) (node (lf 1053944578930204834) (lf 120959097602116) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 138003407855819) (lf 97861904072754) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 774704907278172292) (lf 131953610063926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602810945683) (lf 6789167508031340363788) (lf 133602810945683) (lf 133602810945683)) (node (lf 7852630117) (lf 6979977284) (lf 7852630117) (lf 7852630117)) (lf 3391835)) (node (node (lf 1261038684137005076) (lf 1062972117002059788) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 31339772715033) (lf 1062930883168223252) (lf 31339772715033) (lf 31339772715033)) (lf 7584194665) (lf 1335342)) (node (node (lf 319523) (lf 105014769451050) (lf 319523) (lf 319523)) (node (lf 6241738821) (lf 1062939679261327396) (lf 6241738821) (lf 6241738821)) (lf 2072701) (lf 10469212184))) (node (node (node (lf 11074183301) (lf 11543511084) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 122609103142986) (lf 7315234853) (lf 7315234853)) (node (lf 68725987057693) (lf 101160438956088) (lf 68725987057693) (lf 68725987057693)) (lf 3162407)) (node (node (lf 1187857) (lf 14630469718) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 76972793757708) (lf 33538661834773) (lf 33538661834773)) (node (lf 135255904018598) (lf 990902975675990090) (lf 135255904018598) (lf 135255904018598)) (lf 3309929)) (node (node (lf 33537051025429) (lf 122605479182356) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 8117315080136474017828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16443662515) (lf 1597526)) (node (node (lf 99517145063557) (lf 105015306403890) (lf 99517145063557) (lf 99517145063557)) (node (lf 12249124504285802479684) (lf 828753595465138214) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 1153060609606975724) (lf 983064))) (node (node (node (lf 92368641507460) (lf 837769590141796398) (lf 92368641507460) (lf 92368641507460)) (node (lf 129753983303820) (lf 1004423677276291154) (lf 129753983303820) (lf 129753983303820)) (node (lf 12987084341976450695200) (lf 990893079265935416) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227955)) (node (node (lf 12013756563) (lf 1135020364117508174) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 1062926485121794060) (lf 101716973740181) (lf 101716973740181)) (lf 16040943819) (lf 3187075)) (node (node (lf 121506572181645) (lf 1004403882979688484) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 801730898994544676) (lf 68723570810909) (lf 68723570810909)) (lf 16443547829) (lf 85771570872336)) (node (node (lf 819747502366670982) (lf 122607895101496) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7584096337) (lf 9003074048749571244070) (lf 7584096337) (lf 7584096337)) (lf 2056415) (lf 102265050841116))) (node (node (node (lf 1946296333) (lf 1135039055815114798) (lf 1946296333) (lf 1946296333)) (node (lf 7583670289) (lf 666609716033650700) (lf 7583670289) (lf 7583670289)) (node (lf 1876131) (lf 111057654333500) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 810733704834072708) (lf 860285394758287372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796967) (lf 9002812830075578630164) (lf 31339772796967) (lf 31339772796967)) (lf 139104127590573) (lf 1597464)) (node (node (lf 1269903) (lf 1098983323445657636) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1062939679261163556) (lf 1728707) (lf 1728707)) (lf 13872528070710259417144) (lf 819734305072136208)) (node (node (lf 10920940896786378440740) (lf 115461539381308) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14832787605) (lf 93465468256298) (lf 14832787605) (lf 14832787605)) (lf 3162371) (lf 9297969753449839362088))))))
set_option maxRecDepth 524288 in
private def p22640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8434946c78d921b1a346c6c90d191a6636d86988d8b1b9c372469f8dce1a7a343c6e70d0d194e37386528d671bbc35946098dde182234ec6ef0d391a5e37786968d131bbc344466b8dde19aa331c6ef0cc51ade36286ce8ce31b1433846598daa1962358c6df0d6117fe36f85fe8d1f1b7c34745cf8de2173a35ac6f30b9d1ace37685ce88eb1acc23a46b18d6211d2318c6b708e918be35a847482e318bc0b8462d8c5a05c2315c63102e118263158170801b182400646078c0e00322ffc5ff0019188e0c8844f08c21a9437386230246053437285890b5e1a8c377866b058e0d02683c19d093e341a1a0c36b06810d0e1b58342881f114c207441188a610421e5c45507950fb61bd83ec9b13113c22f445b889e116a22ec44f08b935de22b8d769ae70dc46b94cdf88ae337a6afc2031abd358e0d48d629aab0dc46aa4d37834a34da69cc1a51a7134f626a8d3c9a4b0df46924d2b8a8a34aa68cc37d1a31347e1be8d1e9a2f115c68b464786e2191a674c44719d107260d281c8838b06940e2421d83520872110c1a90441087e0d4821e8847115c211439586fa0e521c7c37d071d0e361be838c99cb06ac67243cf88b20f3a1e6c45907990f4e22c83d2861f0dcc187431386e60c4a18ac37306290d361b8834c868f0dc41a3434586e20d120f2c1a703c907860d381e083cf069c0f342a983560aa2156c1ab05590fd61bf83f483bf069c0ef430d86e60c32188c37306210ac60d582b0855706ac15542af83560aba112c1a904490e461be839087270df41c9442b88ae10aa213c457084d109622b84248853115c2144d61895a3582111c1a9044505a60d581689b0f04646c2c6a70c3b1b6c30e4d8380620e026c0c0ef1a6a0e026bfc0cf1ad5192636d86488ccb1b6c3324d7d8a9a35ee1c0867d0da135e60668d6a9aef04dc66f458d8356164c2c682b087030dd41c04d758b22111c2e046298cea18a26b9c593068d118e22784629ae3144c28884929adf1a9c36cc6db0db11ec63d887a3064620023d8c32b06421ec26b6c70b06561bfa6b5c375006203b469a83809abb35743df4d699aae1faa6b3c12b011a05826b2c5fb09fa16fa6b1c37d09ce124a6abcd571085358601e825701410d261b883489abf00e4025805e8ca319cc3284d5d902a0c7c4504d5b826a0d2a25ec4bd097617aa148c1a30521356613c88749aaf0d544564d558b260d22687c5fb1a1d354e0d284ad014213dc249434b86e20d2a6a8c3710b260d2a111c4e700f2088a6a7c5ef0a9616ba6a6c199012603220e5c1a5095e0b940e54aa395462a841178ac09547090c1158aa299c3090467044c9893613226a5c1a100c608526a4cd491a962b241d08ae29a9735246a5839f1599352e1d28d4995ae2b541db8ac49a8f0ecc1d7839d192935166718d4511060c8c4474d4599c61eba6a1c03f01fd35061d383a3194d34fe1b8853d0a7e0d1a69ec1a100ce085233ec6a10cf934ee25785608c2b1a8430a4d39807a071269bc03d039534d633f86178ce6185a2e3c093011a171c02680269a67019c109465d8dbe1972698c1a505d200fc0e44d2f84ee1dc2696cd2d094e128c6564d2d9716127c5c64d2b81c60fd2180c36d060134a60138ceb054a0c42693c251007a0282692c06f071d195637786548297113c230814b1a471a94690c6e70c45071e2c7858d092502860d281c6813b027400880a083c7069c0f14d1f80de0e4268dcd1f1942346c6494d1f9a3e0e8c1d08ade9a3f32e41dd8ad29a3b049420b4d1b87520e845634d1980de0e4a68bc59507de109a68acd1519420ee456f4d15876e0ef45634d1395b633241dd8c9c8d571ab43554d1180761b840134d0f8a2217aa0b4c54501c60ab20b3c16702e605a2686c2c7019a03ba685c49d0369342603a8487090a12041128131004d341e16b8249036d34160fc82290365340e0ce82d7046206da680c09702aa056c0c546c38daa1b0a67fc2d719fb16942a746058c0a1b3c2a74cfb819e03ba67cc19102e2117c31586ef0d4533de0778cf58c72184e362861299e7187c35686dc99bf16442134cd586fa3352298c6e101fd14ae29585d50a61335627380790721191e2cd8346800f001c00286468dc30354069818a8d7708e45a845c782aa056c046818b01a61aea2e2c5c50ba2171a35dc1a70132009c0aa815b19a91a0e0d582e719bd191e29b829087a311641e8460b8c16191a340c6a10d05180630086808c971b7c32546918c0a1a42326c4b50709180e30186ba8c831904370864c8c7f1b7c31f4cf18cbe193e36a864e99df06940e54ced896e1322307c6a90a131b2430745058a1211e42824ceb821e04340134ce98b2204bc2134ce78cd61bbc3714ce585be035c156405780a2015c013431999ca228418c881499cb0c74193880099c7338c194831d0f61338e450831b0f7d3386122822d17ed31ae292852118d5337e06b853f055933760ba817d02c900760d3801d090a079a66dc17702fe05920d9c19d036530460d384830546079a5accb5919b63042609cc1319ba0ad41648b5e99bb307c15b8b7899b7336c5c082b718452d665ac82cd056a0b245b14cdb85760b445ad4cd98e96335e37b82790e4130466088b5999ae0b0416b8b5899af2dc415e8c1898232d9460882c5188d304e6098b69057a30fa66ac04f0315) (q (ReplayFast.packedGroup 6 0x23643a988af114621dc3e98123020e199c0b880ad0152181a721c5371c862612726c0cf019a26444c28e4986e20dcc071c0e30a8a0ac2722c4db0a01390e1b883730a6614d415880e3132138fe1148982842b134c71f8982800b1b0c27840038006001410a8cf1052538c646a8323113d0c7e1b88835049a38c211bc31f046e09344c18e451c920c7c721898706e6392e41983231085392618f8237049a260c11589889c8f1e3c13888749c8b0dc43d987ab041a1e9a126c3711c7508de47c831f1c6a05e40c08989046e0934177892902c2050c3e6424d9312266418f88f9046e390c4c389950aea210a11bc24d046e265c69389829c8738d416e898513120bac18f885586e22154693898304560cec41a4d2786e21a1242ac995133226242f085e90bb214a44cb85bf0a3e16941218854863f0c7c4c48e35038606e469389831ac20dc42f485d91c860b944c2833b10c6201413b852d1155390e4c489970bc217a42ec89990b7e169443b881704ee14b446b431f9c6a06e47218e451312261c49488f902f206041b9814302c21f1c3ee831f0f3d3916721892911f238d40dc85e106e205e40c082eb05ba26240b08999130a050c3e387df0fae0cec13b89830fd2094c6b289970b4a1fb2721ce3513120b8c4c282e9130e0bbc1b883731c86391412989830676225c18f87b29c8b26244c389990bc217641b989970b7e1694451831f0f81390e71a898905c626141778999037217841b885d9100a0cec4c18253132e16fc2d288169c8314fc1554d37895a095c69b4e3f86e2133c268822500f2263a71ec373066138ee036821c99eb03b467a86a09c7312d42644e3786e6351271ac373066235144c34e338d6e18e2125c997049623e2718c33b130538be1b8837305560aa423d8013039138b63fd831f0f5d38ae01c84af039138a61b98e278096077a712c36b0b121aca711c77507c2222a710c5890b61387e5838c6505b62da270ec02f035d063e03f818f029d36e60588db89c37174c2f185289c33065c0538de908c537962f98de4816b02cc05a80269c2f048c2c483409c2b15b418a4e13885e0e2c1ea8cb49c2310fc0a74e0f821215942074e0d8516152417c4d159a2a16ca6c8c3591b21382e0fe81f7174d19a633486ae9c1333ac01382970621344614d8348992b01b40d48d1090a30c8c64a47d38646041c2b383028f9f1f3c42884330fa51f3e218843f0f9d381e0ca811c9c0b15942bd4c95820e3802070cd490db632541dd8cc081bb038406e818a9c07042470047f1887610f421787f08f4310ec21e87a09c0317dc6d4c1951b5137fe05d8d029bfb04b41a54dfb8ba214ba6fcc78f07ba22ea6efc10b1bbd37de1718db69beb0acc6f38b589be7137411048e591ca1e6c1ef879c91cb0f841f188e49be3042c2b481710cce0c02686c44f021234342314def895615826f6c5870b6137ae08e861f0ccd37a61e4868d8d1a1aa26f3c0d7055137966c48d150b5d21ee05380a510f5378e68a84609bc30dfc1be84249bbf15a41804ddd8266062a6c7cd8f029d364609185891b22053a04bc03b012d188e21f86229bb70dac335860906820404145831088eb180c23a454186e21502685c0371a16009a6eccd0b00bd375e68a8d889bab04e41a44dd389fa14aa6e5c2171b95374601c8dcf895a33ba6e6cb4f0492302a6d0cda107011a5e34b86a308c5372e15080269b93082c1a1c123068504ae094812b004d0d0e1ac83429b8f1a7c3454dc5825a35426e1c5d30625370609480f302c536fe2318d85023d36f62e985db0b8536ee1c58db98a1e0f222a0c597069215042f54db7807e33ba6dac6030c6936ce2cd834a9b63063c6d68d9786b2365a6d7c5090d5211726d6c43f0be611826d5ccdf02d235521a1c58906851a1626e821e870f04040738116801b003434283869b53118c6c2811c9b4f048c6d2c14f1a421a9422e4da3836a368631e867e882f162c1c584169b3f33ac1894d9d8b3a10aa6cdc4fb09253666048808b004d365e091843f03221a94690807f029d365601d80989b2704e42144d918b62363e31486ea9b1b012c0f14d8b825e10a26b6c1250872161c20b4d5d827216742144d4180720722699c123029d34be03e84eb04b934a61d18b849a3b16c468ac6c50d49344e33e862e8ca319443184d0f8d661a8a686c6090d45342e0238049031534160b886b49a0714541e94d018032017a67fc4a51af933e62f987b1887e3622379c66d0be610fc3558d888cdf19bc35746f181c6151415745c78076171a377c03b1a011bb61b98d288dcf113c67c414b8322052a22fc5f708bd1b962538cfe8dbf345468946db875235022c7c58f1a1d1b566b6874e8d9f1ec46ae4281850234ba364c4d51a6519362288d1c86ef0ddc32646ad894e340a350c19d1a1519d60188d0c8ce7127468241af833a06ba108c1a1042108560d08214842706841094461889e11821c3c377070d0c0e1b6830283af067c0eb41d5833e075219fc36b067d09b61b7826c836b06740da41b1833a06c2107c1a1041d06de0ce81b68527068c14943eb86f60faa1c2c3770709105e2288416879311541e4462b8cea18aa337c6750cdd19a633a866882e31ab40b846278d5a189a30fc6ad0c3d0036339800c8cb719cc32d463d8ce618f2303c6a10c0d1836350860c8d27) (ReplayFast.packedGroup 6 0x18e433883730096079c23b84810906255c28085030b3e089c50389990b7a0d941b38a65028e05244a6891905ce09544e5833b1359255e2f485d90a5d1546240850086d302a400e80ad065e255c2a880ad065e0da400e45518aa202a24ccc2fb13260bca2a8ca11096a0dcc714804b0ea607a40f389d908ee12042ba89990b3e154436986cd0c7a180c0d884c5044e14742814999942212d44cc85010c6a147430184c492af02a400e8363015a0cbc1b480a9145612ac2ae898f0152284425a8373133218d430184c70a3a255c280499986e606c4113850712af012c4ab4995934608c44fb499386e20dcc06b82b093170424702898999e6046200ec363015a259400e897892d31474263492989b6347a00ec969096a0dd41b9892903d2012c3a981e712ba11dc240898b0d721afc300867d0702000401688f7131225b41cf8975003a00c4492401d86e6012c0f38483003a069c1b8803701ea009c158895b034601b44ac84d50d6214dc204897e931712d471c84c70aea14744bf89858aba1402494c3730d9e0cd44ae436386c624a23fcce2d0ff124a61b98d45066225721b1c0ad065e0d8c4948a3514760dcc447857506622772494c929130a0dcc6a2833113d9261671e898491f300cc47c81b4930b12d40198e2903d206d431a8603098e38dc29289e4930715d444743639252260c056832f005e0d8c7144983815a0cbc1b48407127524a61b98d45066227623ccc4890ac10cbe1598999065e259449489ba865f0cbc159899912b60ad471e895c856b0ad44b0432f85660cbc15e82b71c7a27523a9c2051c510cbe4cc898f065e1b0e0198984865f089c693899b046226da0efc373065d02b60568753056626643cc81df12f20b144e541df83be1b0c4bd41df856626641b982c5006626fc4e6804b03be07a452a898a8f33259416289ba8ea702b43a98a2312ca289c50884b51c5208140f489d9047e147c2ba81b11b6a13123a9c0ad13061d4c4b48799146d1d4e4c1875312f600cc714820503d227bc0da857511f318d43018e388ea7260c1b486c38bd2176471482050a52257428f857511a90da64c7831e86c707a411a431f806608d66d081b4815b0c7c056804b046a0acc1b1837303be079c0f484b106d2259451389930ea606c21b4c37303be07a415988f906d21b0c4b448f992f61b0e01986a19b421a821b4c37106e6079c24182b101ae12c40ef81e905660da4492803107021b0c33c4369806623e4350436386e626ec4df895b139a00cc02581df03d22954350423586e20dcc4ca89971332256c4e6803306d2120402581df03d229540d98227046a0d8a52ac1e911f10da6019837106e607840f381e9003223e40d98227046a0da24ccc37106e60aac15484830036079a4cbc37106e628ac72089ba932b0dc41b989bf1c8228ea4c9c965144e09244fb40ad86e20dcc511897914e629bc4e580330a7e0aac1598a07049202b218fc31f1306288a4c8c06d0449262624084b11a3e0f0c1c2498394de0eb452a431f930626244c88a2b144e38a410281e913b208fc28f82b7036218cc31a865d0c0613141fc8407143a24ec29c80d1005e0c7c19182909323262401987991c5208140f489ef056e1a8431a8603098e149452c47998f32263e0f48e288f3300cc4c4823f0f31262e11f81b293130dcc4c3c4b10096079a4c1c96512d225fc4bd8e29096a07a428f84c70d72260c1d0896c93070dd40d188ed12b2134c4c186b0930b36840d949838a7225cc1db83fd12e9255e24081e692530af44fb48f9896a1d4a476c37110ab139c03c82248f3306cc3a9c6350d87180c278c51f098d05c622a80b102e10da610e899a86c7087c4cd431f819a0b0c67a424b8f3208de1ea8794842b120400c81e68283136c68c413f80320262056cda1036d02a64c4823712ae265424e8e35056602b410a802f036e18ec30a8e4d049602a44c280ad06e20c7c09f833b130609540368225132e139c4c783a1131504fe11b82151c6a02a44c2813f1332255c4ca849d056602b401781b70c7219c4319865d1c9a0a4c1b18539028e26441fe8992815304fc4cc8995046e255c71a837105c2261c0fd80a90281092e47c814301dd02a611b8957132a127471a82b3015a085401781b70c76185472680ef027e266411b8957132a127471a82b3015a085401781b70c760d6405441418412201209fc23712ae265424e8e35056602b410a802f036e18e435b863b0c2a18cc3478e4d01ce23b41b8836906e6152472182fb05f20c5c1458e49132233ec1f58143027e05042a786e511f20d644cb8835112e218c12a8df104ca260a10ac0ad046e255c4ca849d1c6a0acc494824b062e0bb416f8989130a1d4c0f481b10c7219c471f84f10676260c10a885489e30dc41b988970f660d8c3e98107031a199c30f8118842b38d4494824b05da26644ca823712ae0acc056849d0ea607a40d886370d8626247278997042a169428f84f09c9f0dc426e8255044a23e403c898f0746262a71fc23712ae38d415980ad132a12743a981e9036218e435b892904960bb44cc8e430a991d4e12583730669092e1b9898704961b3a303c37310c20c8c3d5424b846e0822056c23712ae38fc113823712ae0934693824a8153185471a82b3046e255c0178e4d01de03b40c6819d11da0dc41b483730aba))) (q (ReplayFast.packedGroup 6 0x25ec0a08413084e0fb421686950c2e03bc076818d1b22181e1318862865f07b4724885d12e608d447b8921056625940208993124a019c1428960847325cc29a80670a9e00c42f08181085608e433d83808473167c01886130d2203bc1f6813d0872112c4ba4067806235ea020ce4912e614d415984891322256411c897b065e01042a786cb0d1e0fb42098d1912da019c26a862f04562582020c4891322256414f848f08f600742cf850704c625842d389750082019c4b6814106e2218c1ac84450fad010600e826305660dd40d5819f06e2218c1ac87d702be023404a8925004e00c407780410bfe1842197c23912f63924005832f124a0b7c4ae8961091226444ac89730a6a0acc11586c90c0e1532364c6d30cb61b2c01d899112b200742f081810c5e13544b6806f0282109c0af8099017e07c4364462f8c9626444ac894d003908e6244899112b239244b9853505660074269862f001625842d282390a9e1b2c325894d84c6084a317c489132225642698e4912e614d43178693129a0fb2490c37106e60aa46f382ab003e14fc490462f86ea00740cf862f096e25e24a6c413074234644b6492186e21224112895912fe249400e896105b238fa42ec01d06e20dcc72189af12420aa41558e2f003e1224112885d12a626cc506826310fe081c4f9487f8596216a42ece43135e2654490837306e20aac24482a9003e089443f885d09d617842ec85bf129a269c4cf494d803a098c169885a90bb13ac00e85e10bb224ac2df8937059a217243fc37106e6248415482ab0912007c112899509d626bc721801d0bc217a42ec8cfd125616fc49b894d0a521694131851f10fd33f64908e2f132a26bc67e485d8b4a098c42e4cfd89d617842ec85bf134e081c4ea49a785b216944484921932a390c11a8e4905660b7449089a713b224cc4f389d5006235ec14249a7924226544d78e43046a39244d3890b13ee394c35089a2934f269c47989371ca61a8449549a78bb213ac2f085bf0566269c67e80cf0a6a00c40bc8181120e058414286cb0da21a3c30a83ed19f6104c0a3844b122933f600e8e5319fa267c2d281f1048621140dc881699fb00740f8822f04c6390441349a7922627fc72986a1134d248616e89af124228344f98e530d4226ca4cac9af03da265467e49af86e20dcc29f82e5055526567218e37132a253c48e8e4f13de0b4c7288a091ca61a844d74e5384a20932350c01d03e2098c72086a09ca300741b88373055612244c889af1c7f098c42d49959c8608d44ca8e3f1206393e16e82071c5d393631f81d49c870dc41b982e31bcd38fe47982d306c623ec00e89071c7e07c4131885b1c8306e43fb4e3f86c61a8447d4d578aea35a24cac363095a39241b882571a6e37dc15982dd132a24ac4d3899d133e00c471f8cfb135a15d46ab4e3f8a6a1854368854d0aea26b24cac257003a38fc4ca89d49c7f38fc00e8263140e15d443a4e3f84ae1a8271bc90b144e0d8c12b8df1934627dc350c995003908d60f6801d046a129424f89651216289c1b1825713ee26544d1423583da08d425086a119fb00744bf892114ea0d8c12b8a0d136626561158a4a8d43126c1b883730a7e0aac17289788d07100c4ba4235851625944cb82e5145507b60d680ad0d0607b4350894d0066265467e8df1046938b600c809a846b33f40198e2d046938d6009801f013138b61b8837305660b3c155853f13e526561b9833503d200cc1b98995066138a60bc81810806058a6f8c2db046933f60f5801c8d5b0dc41b9853f05c20aaa341c6a114450a1629a8cfc83db1a840d6801d06e20dcc34189931bce122423d82b305be1ab448589d913ee00ec4c881ed134608c40d886330c6e192c32c89911346007414280bf0d93098c14142859322268c6f88991134600740cf85d904c6096c3648285142a14740a0806f0a0235d404c4df1803a292e13188268d5b0dcc1b88de70566007401986ad0da618f43a9c1eb03691ab6019837306e2379c16f82b3003a1ab452589028d5b0dcc1b88de705be0acc4c984890a660a2c4c887530a9e1ab44cf85a7080a26a2356ca07006636843564607803a098c3034753806600743a98a4b83da08d2142c263050926461b88990932b0acc11a46a1803a0dc41b981ef132a00cc5258de705661a8267ac5750a99292e4ca8a4b00660dc41b98cf505660aa4155801f0912089449583810cfe18f43394a4b932a292c67ac033003a07bc3504a6384c61fda525c9950066007425b8e4906e20dcc15982db05520aac065801f0a66122429f8225124226cc531867306ea00740cf86330d1e1ac41f684d309aa104c53a814114952656145837106e626541598de7132e0b6c49d4995921600740f78cf50362089c126899499eb18d4301801d096e07bc2638525143133ce13189a294e70dc426e899094b3120c0f34a55896a28ee29284c6946f09c44394a3591f623b448749bf896a131a4c7c2790f551d4e1b989f30d0626d2197c0cd019e256c72489728153098412c84dd04490076054832f003919c633b83808ca313543288d3c86d30dcc3674367895e0bbc67743658902141a10ac37106e6087c10a821c86c7094c693432f840638a200ec01d015b02b424e849b12c902b651184a912f1007605480ad065e0d8c00e836914461d4c4c78033036a) (q (ReplayFast.packedGroup 6 0x27244f585050a0e126429b85750a3a133c23a84c485cf19c41cf82e712260e0a173c671073e0b9c69b890c85cf177c2eb85c10ce20e7c48684ad04ae141c26e82e68ce31d4c47685df0bae115c4888a4113fa34dc17782e90b8229344f085a70aea23a421788e2872b255447685df02f6060c16e816312720d2c6ab893481db177c2eb817b0306115c2d3833b02c6170407642e78306177c1a588ed0bae0bbc17182e90b820e5447e8909124624041738904872b179c2eb82570a5e14121c1c1830bbe0d2c47685d7134a288448689f91a6e0bbc17182e9145a17044de89db05cf169c19d8575116902be48e8753015e0b9c1dd893c85cf02bc2028382833b101c51e40af91da02bc24d8a28815f23b448e8951033a25f41ca8a61015e26c4424845708b20e342678479145200b4338837b03420b9c35882270a7237dc4e7484b8a6a1532424c4b514711c7600f80fe85cf0dec32586b11a9614e429a8339139e0b9c53b419d923a1d4c47689490c6a180c0fc849d123a067449b84f112a106762f385d70a5223b4202819c87070eec1de8a20833b02bc0d6807d04ba2524319823d0056067422b8459072a0e3c030894f0a3e212c42788490e3a0ef452f83831465253e53483b91451253606b80fe929300ac24e823d03f206ca49fc3c50709247648e8405127d250625a896a927f250c1d1893c926f12d449f491d923a0ee449b43e98c3204721c1c3e9070617fa49bc3a7142d249625a8a129163115c458492181ae0aba48eca410746288248dc19d0342068c4bb89ab139212b41298df6922b12d451942e78a7e035c17382ae9227094c479428f89520a3a483c45708b234921c2c04509720e12476ca2511da29141cb8a568c0b04240ca85f31b0e36221fac6050cf50d9623b8364872b115c22c838f071a007c24483f4815f115c22c807909ce0e52055c0ab015e17fa47fc45710b923ee2ae85c091ef217420548f3807e0d9a476c45708b234943a9891b077629c2459c26303a922c606c83f491471adc35e485d86fe34aa42bc4ad1a811f862568db68ea7115c22c86d389b60e32368c5f30b651b2e2ce81390695001e25286cb0da2197433e800707011b2621d857b1ade362234ac1a7034a0822341c2270a0d184e02281d4848f091c309461181de0fb434786108cbf0b640a18cfa8c9f1644211462f89ba140a309c2d5028633dc0db460789b60e422adc4e7072510666da81b286eb04bc21541e5860a079215ac55b0b7d0a3e01981b6850f085c09a83448473075414386590c8508460338041042200cc254864f047223fc47989070c260b0c06681b70c6618ec31e865d0c2a03bc0a3828f122a0a4c1fe8539122508e63418239057a0b0c49b42398d0612a40198239126e106406686330c761a3c30a80ef07f2100c4ff862f140508e634184a9006600741b984190c6618ec3478615056a08d417f8239019a03bc198865e847300741b88238856b00cc25484190c761854319864b0c7a1a0c1ba82b5125608c419d8d3d128217840c083f90806109c0a0860686eb157432e8375019a03bc0a3840307f2297429c829305220cec1ac89a903a621da341c4a9006624bc4db82d5083218ec30a8683028e1a52327c4a90066193c6d0841884730ad411c892a8d2b100c4e3468381de033c1fc89c48cbf0fe420189e713d218be21b862e8c9f1a0c49782db13a1181e4a483b7129d08460338041121626ec00e893b0c0e0bfc4ec80cd058600bc4fb86950832119c23484a3144e29cc4d182310676387414981cf0cbe193c108469593ee26ec49d80cd058600bc1b9863b0c2a03bc0a38a1f08060be41984607803a07ac06682c3005e1a5451589f70d92181c0d746c9819a18cc31d865d0c2a0a440778539028e28741fe8a1e8d6b007c04d4695894e14dc0da82910cba18ca349c01f04491a461d0891c8d070b1416189528cc30bfc4f7462f81a214e41f6417182e21ad2147c33b146a23ec066837506e6051c1ac8915074224742de88a310ee0a3c0e9c01d033e0dc40e981d10c6217fc26780610449184e1138231049223ec693891c8c0f089c118824d1345002e005829288331d4c00e42b591da29cc4a083a1129d08e619d823881db22c445984330fc1019e020896511ee019c4ae80ed1c7908e6131885881db256c15a892501da2574176897f094a0acc4b08239067614dc14986610cbe1974349864f0d96153c2cf85a50b4e25ec4ba815f0c0e34f44b68141082610641f68972856b256c07382b505f1181e1b887df06e20d8445742b592c200741b882b512f629cc4ac832f8676181a15ac3b70d0508d61b9888280cf256c47b8067094225ec5398959003a0bfc1b88373112e0cec4b0406792b6019c49282b5080e25fc11a8537003a0bfc1b980d10522198432e86930d960fb42a78d4501f610143ee843912e908e6068823587f625ca033c06711ed07b6305867e80cf25c403383ad12f5019e4ad82b901ce007417f831706e629cc4ac826305e2215a020c1ed10ba259447b8921008225fc173896100ce2564714801d06e2098c43187d706b2157443b404183da217447b8965008203b64ac806791da29cc4b683a112f501060f68e4910ba25cc29a823511ee248415989650082264c492837106e60ac406580670a9e15342f78031003a17840c08239065e) (ReplayFast.packedGroup 6 0x152c2f886250c4e1b643748d4f0b6617342bc416d805e06ca08fc5dd0baa0ad208dc11f02da046a4cfc16f029925ee21f869b1a46054a2bcc51f0af11dce09880568eb307f40f88b408eaf25ec3b98757063a1d623b9c32306521dca4bdc77f111e0c6c3ae427f92f609fc1398770932b31ac631851f18c1207640d83d510392646037809a920324045c583af152925e65cf8245152109f613e89789173233c1ea88b8925b24b45cb8b8b073e2e8a4bcc979102526362a585ef0326261e2bd897f8dba187c08e4977832a25da4bdca370f1925de2b381070bee25da4bcc26f10e525de23186a712eb187433286d906020464163857a92e7147c650496d8bde152c2bd496b8bde25a62b381071a09256e0258049062919062fb819508c507b60f6883683ab19040ea495992b614844ac495b974e14945cf49598a3e2e724a9c0eb12a3361c231494f896e131a4a5c0d70559196e32d86c10999251e6c489438b16343a4a0c82704f21da249ec843126f20bc19487a6926b159c2bf492d925a2e1c1d28b82925b0e841db8b92924b04b41a446c7924a2102293c6a90d8e149a492c7f304ee209a48ec8d5111a0ca43de427d84e609f43fb491b91aa09cc43a4915905e244e41a83531089241655d83a1156d24061d683b5151523d647a8c7491fb01b404d48f9869637f409a809e91eb2b041d18c8091df00d404d48eb83320582474c1091b51239e473824304822a52473ca89048a2dfa471c81706c21f1a470c3470692237e03a82208b8f069c2e3465186f2194245ac1951b7d22c62ee8dfa8ddb0654686448f891e1bb2451c49919e90a1616c828491270f7470c484f893623e2424c1911c21188e1a9862288e3064423848378936360a32fc0290cbd20660588dba882f049c20b445f889e117a0ecc10f03b1077e17481de8d630d6470b469b832236b20e2c0e703891a5e05b8d028ce7115c674417382e605fc0644671896a12dc5ea45e58e5a1d441ac87008bbf08ec1148bf2899f1c1c13787108603159c18043cb88c21a341e544c1825e109a259c5e30bba151c6b841d983b20c4a23ac4b703a911c62198d8888df11bc1db83a118f911be63983a518dd107628b8492882b01dc20e83928823115c6ee4395832205321c1c5f71c090d9e29b8290848f17dc0ca86971c1d079612a809a83c314fc2b041c9895e0bac10081c8833b0f5c40c4115805e091a089c2051b1902ae25a80ab022603b40578941022a2704162819c822b12c425b84b5022604540f289de822712dc25a80ab056612c44c6811312820d9c0f08a3c82270b0c16789c10226277a1b3c2031c55079605584b501da250416489fa83c30b644fd40ab924a07940188465015612d425b83810cee197423684b1131a078417e83051382033414842e780620e0433b865d019a0a443e98d6a83cb12d4232846d01da02bc4a08407006628f46be83810982368a0c3ce33036904564c68113840a012c0f240ab896a277c232846d05ce24dc1b380ab147a15d46be89248157061c25a82e7126e0d9c4ef8465124a368447f84b514620d9c06788ef09661194236846f08e211341c08d6b0cee19fc08a81130d1e185c1f683eb01de1044092869b0c5602ac1c182e5128207ec0da438388b2224c201843312290d9e0188924830f061c2f28311096e12d44c3898c85cf101c07381c5128212d44ef846508da28f42ba8925006635f20f0c20503c1068e244847b0a0d060e26e825502f701b411040af81da02bc47688f5124e05ec4a88183093a24f401983810cf2180c33f863d0956068c339892c8307255447680ed124e127449e803303060e020e5c49d03f228ea0d1c49d126e137412a81f912d2140a0c1c67f0c7a07e40da82d7127105ee05781cb11e903b60e288ed01da05ec0c181a312a2072e49e845708b2072a0d1c93d09360ff44a3837b095e24dc69b8d6104ae16f417281e90a0a141c498851d099e068c29c8475098d060e0e2817b03060b9c4a882071ac10b9e0e2893d038a11640bd8457039734941d08942830723b40e2817b01da255449a857508ae11646928943030625444aa85df0bae115c22c89390b7e169446f838b11c5060e4aa89350aea126449b803d1a6e358412b82b303d2060c17a88ff128e14d422485050a3a153445184c48307177c0c1809f00da24e41a58d68838b1014076417b81da02bc20288f481db177c2eb80ed0b8605ec07681c5080e072c53b8a6d0b52283a0e5c1cb0b46169c50541cb94d2169450241c582f603b405788ed0bce175c29481c505ce072c534851f11ad0b9e22b88cc8397089c22b83830a3e247c4248251120e282c4d88a49039606841bc837f1a5622c44e78a290a660cec24d8650838b179c2eb8529007e23b41b381c505ce147c53b89f10aea2362173c2e708ae23841c1c42f11cd0b9e5348a6d13d6147c2ba88ea838b00fc17482070389072e524841514c105ee4a580ed12a202bc47a845708b234941d2894281db02bc2ef817b0306115c17388f5129600f40a08257128603b40e589310692058c49c809f07f201b44a3892d082a0cec115883681db02bc173895511ea095c69b803d1296177c0bd818302c624e404f806d125a0d2c1ca80ed12610b9e25688ed0bbe175c338837905ce245c48a891b1a6e358412b82ef05c60ba40f485c114da)))) (q (q (ReplayFast.packedGroup 6 0x291604e8121146a2b8a4e8c10b02a21774285827f0a2a391c6018d4f10d61c7c3908d711a1a17dc41988930d4a3484522885b07de218c1c48081071621bc52f89d10fad29162fb850b0a2a21ac449838907ba177452287d714be34526a7c7711807042c72382710f16054408582710dea09fc37b8d710a2a1e142f185e90bce163c2ea8dad0eea15541f787811a9e08346d7875f1aea29cc3c4838d0716300a6d7c1950a2a29cc21e8085146628f26d6c5150f0a178c2f485e70b1e17741ad875f12a611241c68e130f110d6e19485f706b5250e227894308e133a62a585f719d1368e0838567032a152c4c34a05887e2814424435b86b603ac6d74d4f89c2087a363c6c702161474670c05d04f92a8e2c4858711522f744644989831a26224bacce11545249614e892492a711144a9413b888604ea4a0c1070ace25d249bc5bd0a0d20ce0cb83dd08c5173e2e686c51a9d162e22a84170b16173a1f7c5110bba0a746d1410b8f4e210c41f810b07de36b2386c4490b850fbe4a08151104e210438887130a2a35c441c83ef0ce624da085cdad12820544419870d1c96042a5eec29d1ba9042e2fb819510821f3408586a7087a3622386c94102a2178c3868bdc9b5300e40504bdd8bba178c41388410e2635c42aa82990a8e0fbe28a883907de24de1ea8bdc9067250449b8da9108220bc419851512ee36ee1ea88389b5324dc2fb894102a2177442087110e2620bc3e685111ae203ac6d48daf887a267a6d4c3511b5220d2386c70d1a960cb42674dad9282054442085111b1d36a615188e09b1704b46c54da39b160d1c09a82209adf17cc0758d6e931303ac4c44d8f8a0e14aa41dc1850191042e3888713106635c4085883a9b1714442ee8349069606ac14e8221004635c26c2c5ef1b09361e2b28e249b0b0644695451b8916146a6becd851b1135ee276876c928314744a04d6f887e267a6b5c03b01fd35a60968d57852a0d226a5c1a703560c3a699c4e102f534ae1af8d2a933f06346c486a70d4a1874690899f023134ae21f854b19d333a46c445cf8d3e173a0abc5e90bce055c07b80b50315107628c841c8d8f14743634d23853a0d224a9c3ef0981042e36c810b0a92381234cc2eb0b7d172e08381950636254a2c0c5dd0baa16fa2a2c1ab06fe1514249440f85320c42085c569021617742f186990cca103c6ef83e70516151a2bec5810b9615f268ac38b10dd34363c5827110e133de2f98cf699fb02f40c54cfb83221d7a2d9c5f7032e21dc21d8de30b6533de21d845a99eb10ec2fb854b08b633a635386a50db21b142bd85cd1a9d2fce038822097bb20fc41c883d032a28f419fc68d1031054619f815113be14ac27c805d17ab211443b826f102d125620b8dc710310cfe24a833f170e01740a8433f892a054419f805d14e321c41378810867f12540a8805d032a17cc4ef85150bc62b04538826f101610ec1ea8d890d4e1a8c352861d0cd61b142d987fb08ee36344288801067e0c3c18a83170202381a19fc28b052a201410683570b120cfa538c5150fee21ac1ea8a709727375c7104b878f4609bc3d54ac1902a09bc43a4a9586521fea538c52b095a11dc6c6865a892b054402e84948cb729c454a44959582054405f89df0a2a147424a84770a5612b46c687f3107e20e41ea8a9514e2196c1444b418bde10ec0ca8de50b9a1b22560c9df0a2a1fcc3d3883f10720cac1ea8e01021220ea54acb9d03d62f72538c1f903e62cf20a8ca710f16277c53881510a2a29cc3ba89df0a2a1e143b8875b032a09ec3c78a3d0d461a2440c87891b720e243c7847f08fa17742f1805500b621443be832d1c1204dc51b415194e2277c28a87690f160544539c3d50f0905463c5875b032a14542ee87850ee229cc3c88151147a1e3a0a8c6a30d4a1a246908db910320e243c48a5f0ebe02141ad80eb087a0542539c5f30876118435286c50b661e3a538c9df0a2a29c413887ab10e221ac0c980a707ba21d451e86a90a1202040614a719086277c41f81970a2a0f8451e86a90a121a8c34485dd0a16209c0528839079220641c4883d018601fc3e68a6d825e2986222842894bf111c6c5476d8bee152c21d857b0b9a16aa3b5c76b07aa1db252ec9890af5295e21e89da92f703ac4bd45b38bee0d74277854b087616ca522c3290bee289251ec5f708c528e66d780c293b703ac19485f713b6254213dc27b14721da4137877094731d9413dca3904f609d44134a398fe609c43fb439581d60d7c34d843f0d4e1a9430e8d21022e05bc1ca4a37885228d61fb842a92f70d7c4bd46d19bae1b42518c5f70a9628c2519cd23138128c621f869b06be3452512c0eb116928166918d8893ff2b742ba8ae08dbb041c2fa88511c0e149430f86dd1269277e0a989df128221024f8c32d05f525064a0815293d7065429349e7865a08224f0c0e7081525064a089df80ba09fa4a0c05d1281276e0b7814a93a310f44e049cf852a35544e4c17d062927160838300938306441aa8d32937b1b8408845278bf2149c23149b18b52169463449878bee261a4d7c6b90c7e15e24d5c47908ee146a4d3c0330369269672686328d8f09fc4a046258bba17542e1461384fe183e4a08840800b001431b45f18c1e030a2bcc4b90c2505ae0928d8f1bd9054e13e86c682a305440b58152856b) (q (ReplayFast.packedGroup 6 0x375c2fb84630d4619540ec875f14ae1d6a0ecc76f0eee02c4136820b04b5045e1d08cb680d3047c02e80850bc6263c66c81950dba1a54215806913120ca408b8095011a0f8451e88510d4e1a9472e86d90d8a07642478ceb004e0c4c18881db05421c341f08e631af61d9c4a1c3531155045e1948e7080d31a544c7819519b217a42f385e30372082408580351baa0234035806907c2066c51e818b0d4e0404185861d022e039c178442b8dba1a5402e8cd9131e047c04285e30856025404688a10eea39ac3648943091e33ac18981db0e1b1c34635c4d712f713fc2494943810a017408f8cd9012a023445087750d92042c12b870c91431a542f181b91baa042a215c6dd00ba263c08f807d010a22842f1897b03b21a5466c85f70bba142c7328e35006a009c037806b1cb215943af8771118a1e041b7824712860f9c215878892f7397c3be88510216095c635878c82170824025810a8dbb1b7408f805d131e06544bd83e1147a1a9c36c86a50d8a1aa42848e75062e39dc2fb85dd0baa11242e085491cf338146ac4e77865a26241f0831700fa398c6bd8873014a030a73ac8511cb925ee36e831700ba263c0ca811f0bee17742ea897b065a1dd436488c5147a1a9c36c84490b82152470287868d9306542fb878d0f22152c43784ed08761b2435285cd1ce71b142d5497b80ba263c08f89478efa23144284797885a251c3cb46dd862e047c02e898f0dba25ec19689891ce339a41f08d4f81d606542fb8951021235624bdc6dd00ba047c4c78e5d07c2214236ec05d00fa047c4c786dd065a228645088c587be1e32450c775032a295c3af46dd80ba047c18b898f0efa1b743c646c789fa06f46a78d70823f1efc02e80850bba34ec08f87ad07c2144428a8d1f0be2236427e86c68be306542f9843b10ea22ec23086a30d12206453688ca823f047c447805d0f5a145403e80851ba61fac0ca88d91bf225ea08fc7bf1a7601743d685151bf2021402e87ad0e9e1d3408f88d90be6145443d819500fa17c4231456986de1acc4508569118939be2f884609a7701743c7411f8bba34ec27e811f1ae139b6194898e9ad738d46b54e6b8eea1e3c194875a9cbb397444f4e698fd2399e13c87d69ccb17742f1835b852a0d6c1a44e6391ae09e443b4e618f1e1d6c72fc3230ef9397613c886091cb008c04c45cb8bf223942e54e5b8bea1e324c4c88d04f2216a2bfc5f50ebe1dd44c4857e9cb335643c347c38f861e2a6acc86d04f2230a293c3df0a4d1f0e72c88ce8f5b1e3c6ac88d48ebb1f0c3d682790eb9263e3de898f0eb5396613c88709caf00540108098804b178c2478311004a35c209fc00f027d39560b2840502c1394607881609c9f36d40d84e4d816209b2724c4fb0a5539062f788d293cf06e44f34239808a08e25c9c43f172538fe136820b04b138f625585009c6f155414c82f29c6706e41304773826a1dca718c205066233ac18a4e2f840e080c18945779bae1e7c3e08d8b0a9610fc2bb85cd1bc938a618882050629387603a8dbe9c331f9c454835911a510de3f887e7086e232270bcc31057a2e82708cb79183e0b1464548fb8bba175422188fa804b00941574e0f9bc623524cfc43d133d1b1e2ee85d50d8e16fa6e3cdc7111912161be84851bf702dc1e74df7911a22ac1a887e89bc717dc4674ddf8bba0d246df4ddd9c621ef23f7c43d085e1fba6ebc191032a1e7a6eac1d91c11361e2298d86987b30f462283a11871371e46b835f0fd136fe27082249b5f007c157499f8bf2267a6d6c8cf032a1ef26c7c8d70fd20d644554d8b8f5e1e7c1af87c09a9f17742ea85530b7d34ee2aa8d64891f0764247458b8aca162a67ac7250e9e0ca437f4a458f7606343f34a338bba175422185c2917322e41ef83d7116d146e1d08c56890b121428d410b8bd217742f385d502151d9e4678cf511ad1c2e29f8d3a8d8f100c2e145b38bd2179c1f7c06b00d2062a0a8c3e107aa1d9a085c4bd03cd0216042810b02a22e1a1adc17d06210216042815102a50216042810b1582054602e85b2810b1b1c52280850b66017422485110a2a042c13781510bba133c405870b14e235c44a9838d1c26203a042c51502161b1c13785b302a20d6c02e84cf0f8e202c3858a711ae2063404283d5087a0fbc51e8a3310090d6e2d9810b0d8e09bc02e87c714e20d6c3fd4d158e8e0f5439e45df8bbe2de41158b4e99cf15943f24c039a961c9a386c5dd0baa1c32437c5ef08763622363c6c710de21ca4edc3d508b927062b4894290df21d452289c10fae21c40a887210e3e35c428a886b0a2217742248953071a384c43749c18216054443880850e421c7c6b8851510d606341ea843d147a276c352885b1a420fbc4e08862907705d441d4a458a2205446c745b3821616cc4e8c75b04e21eaa2d9c9d10b6528166738e208b67042c72385b304e21e2c0a8810b04e21bd413f86f71ae2144428a85dd032a1e443c2850714e628f43518689103236e43c48389140a254c3af4a0589de10ec2f7813d06c202145228a048b671dc4438810b1c8e09fc28a886b07ba300c2d9885a9807142c085827f0a2a21ac43b85ef10661a943628d211126064c1c4810b04fe145443588770bde14440a885dd0a0e10ec2778081071621bc60187d71b16218c1ab8e20980713bc09e8361029e) (ReplayFast.packedGroup 6 0x26243e187ad004a11c4731891d0a9617dc0c9852702ce039c132452780ba02140a6898f046e135c4c487c30f5a00942388e63123a368c23185dd025a0d241518dfd0352152c2fb819319b210b46c486a70d4a1b64362896d0b9a16ac2758261037a10741f08cd51a35135e02e8085029a00943d6898f046e1f0c23885270372096442a8e3309ae089403881d9079e26aa293c14d00ba263c3d68237032617740968d690692118c6ee828b020e37ac4e244718bee064c1f28e63147a1a9c36c847113120ca42a58e7888e3064c1f28a3d0d4609e42fb844f0bba142c42884631ad2218c71285651ab108de02e87c3029a11c402e82371cd6263c01281950baa1eb472d85dd0892059c2e080e70a92262c3c3447180ba1eb411b8e6b0f861dd4364898e846f0174042814d131e33643d68025037238cc12c81a90a4e13fc2af84630f8606542278e5b19b217742ea850b06da159c23882370aaa24946ba85c10f2e1e0a11bc41d046e2142293c085029a009402e898f0f5a1f0c3c687910bba06e471989471ad21e042c4836b04b206a4293847b03b1149e0ca844f09ae13ac0dc8e5b19b2142c4f381db092612ac29388c513e221bc07386a3116a15cc359447187be214215acd9705ed053615a8085004a15fc02e8cd9029a172c4c784710f5a262473483290f86378c1f08a2488e301744c782b5010a00942bf8cd9029a172c4c48e690f5a0ca43e183e51a9d053602e898f056a1eb42bf814d131211c47318dc70b1639a2238c98f0f5a262419481930bea398c734854b01d609964c58d58829b0cb4732814d1cc6363c73488ab00ba1eb40c985ef10e6099433686270882048c0c742f78bde1ec20a6ce631cd201743d685f503260cb4732827910c6142c17b844102460d640a686211b0e396217bc085065a3994431805d19b2009407382f70cda1104313812306b2063a15ac2b500ba1e3215ac05d0afe263c15a8085004a33642e58e6b0ebe1dd40758471133e1f0a238c98f0eea39ac3af83510f0203ac3d680850f861bd43af8cb71cb633642e7878908e21a9c30e811902121e1a2e7c5dd1466110c365813909fe364c68b841d19a9172e2f181b9065a09846a5855f89ae13fc6bd42b580ba263c3d6857f0f22157c7358775056a1d846e3858b8b961f0a15ac54b196e396c3af80eb06be39c415a814d02de046452e85cf0c35157e02e878d00ba1d7c02e832d1cca1e043ab8cb70f5a396c09187710abe099433686271ce20532132c1230b120dac28585e30d620d0c14582650622396408084530aca34122afc08500ba00943d681b9065a399472d87570f02336407382f70cd61b8c2af825d09d639c4710455f80ba1d5c3d68e5b0416162a17bc5e3065a352c0dc86b106860a2c105830f05ee09740ed855f0aae135c249475d8cd637223abc75f06b21e022e5c3291add170e331866b0fa6098c1a1458b89da1d7c3c08e71140a0d0a2bfc0850b1606e46a2805d0f8601744c785c30afe02142c581b900ba118c4c483e112ed170e02e87ac8aff01743e1805d010a162c0dc87570b86263c23187750ace041c4bb878d0a4a15fa2e1c0850b1606e402e888f0eba1e743cd877f0b961d8a2c5c10b062e01743d687c3131e375c23185f710a224d429283e10f19118e72e877c80d30d441a987ec808f22f443b83d911c9009602e80690baa021423187450e8e023404a88a70a2a177473f8ceb004a13f42e1815d02b2015473a402580d2021423187471cfe023404a874519d6228446888a70a22145468f85130bba142c2f18e7d04aa13ec6fe80250ede011c3b38e41116e21c446988c9118222a41b784350b15228619688a09cff01a404284630e8e229c04680951cfa095c27d8dd500aa1d1401380f11ae2009c2ab829f05f139f629588a690f3029c05288789cf700d404c4e7780da096a72fc44111a518b6075898b1181118e02e8e5f114e01a43dd80350132118c28a819300fa066c2d98101116e21c43f388a908aa029c1b781230c5a14241ec80c29ceb17a42f385b319f939c6220875e9cbf01a402e878a9c930f6446e4935820e25fc49a44638bba00d404c806d08c538c616a8b2c9bab0cc40854d7b83720cb44f381db0926123e14c848e996f06343af46d78dae25b2453c05d00d21f0a231c06b0695076626b8500823f161c453406980d214540ec83e1032e047c2fb807d08c61aa42848cb699f71f041948890996f065c06180a7014a21aa52bc7db1b2e2212472c8bd1032233244dc87710b60d4c431489990c2226440c889a8ecf17a42ee85e7025e10a40ae818a8d2b17dc3eb88771a56216a0ecc0690a2a017453981d8891f155c17941d980d202140ec842b84ae14aa0ecc05d010a10ac0ec8095011a1a5403485130a22178c085848f0dee1b1e724849283b310ac34a80690a2a047c03e805d010a142c4728e6b0ece13f43638209039a0762472c5150bee06e40858e650ee21d7c3c2875b0f0e1e041b780b102461bb2215c05d00d21454539842a8d8f06ec47286c68ecf33ec2fb87910ebe34ac3ba470d8ee21e1440c878888571c34042842b011a025403485130a2201742f180550ece13ec37a86f70edf0cc47188027054a124a3b3c52b00d11c3608f805d065a1b763ad88510ef910ae02e819b062e047c01a80990b660404700875a83b3))) (q (ReplayFast.packedGroup 6 0x162e17083148b0b17742ea86988aff06443e3457d9aee181a2bbc1a9034a096a17bc5dd0baa0bda2b9c28f095200cc6d04569894a2ea22b1c2770e3d157e17582e11bbe096a2a7c2fb060a0be2291c4a109362e9a28bc397075a2e5a288c49d094612a465441e38976078a284cb9f07422e4226bc53519fd134620285c0891f14d42a74471832236921f4c8cf04ee21c21b5c7a310262044402880d101e1f1c40089eb0a460dac4e043e78a2e34646fd43c9894234b21cac979047e2b7c11e8978870f392c3d343838322369a0abc16101e2055a1bac3df0fdd027e6eb8a44802b0054010809e868706e40e085028683157417bc5c1080a0bea15acde3113e36b446789c50cd2362214ec29d07560e64637429d98fa0e5c639426d80fa0962123c417119508e634d866f068508de25c823882df12ac0f0414d8746315a085c7570f210386731835f1cd1030e2f485e709c2089470e80710315029e180816f0681011e6a480e10db60ef41dc8c98804b0214053814d0a2a144c28885dd056a13f427d8247004a1f043df87b50dfe17bc37d87ab0f76124c0cb83e10876118435186891032254c3dc4025848e02140a682b509f613f405385150a2614440c9802511a21d1c3a288d30926011c061888a808f22dc22a8e410bba06e449288a9008e0cb424740478a16042c44e8317046d00961238193010a053415a84fd09d6029c28a822703d2177428583e1004a0bdc2fb8a3d0d4e1a8c35286d90d121b141368383008e0a74443885b112620641c48a6d11110a76194829c84db33d43aa876d0e4900960428247029a145405382b507c2064c27d85130a2200942f181b904b204041368a3d10a21a9c30e83751b7e008c2498395065a0a64207838705e10e560c98a3d0d461a2442885dd12a622621bac5dd124a35a43948d7084db02140a682b50a2a029c01281b904b2082c080824707c2113c0c984fb09fa144c28885dd0a161d3c46c887b10ea124c2f9843b124a118445686a30b12195413681cd13ce15a2123c05d0eb60534053851500ba17743c587710f0a1e3c0ca8a73147a1a8c344870d1b720e241ba83e7048e1e1a1c1c085029a13ec05385130a2200942ee812d1bfa0d24080825309260a8c6ea436790321a344ed40c38186230214ec193147a1a9c36c896d0ac6152c2be85f712821a9436286a30caa10ec3b68b4111360d4c05288a50e561cbc1e5829d1125011e2fb85dd0a16011c45e812f11260e2453042f78326029c0a685150bba142c46883e111b222ec43d82f70be610ec1c48de908c10bde46883e10be2236215ac52b0299029e0a680851ba6029a11bc567020e38941f441018352069412c40eb8f220d7c3ba40c386521594084898c814f029c3dd805d0202063c05388d11c82222c469854b03260ca431687e6814f021402e814d0a2a04040c7822703d2142c6eb82370bee030c3e087b50f3e1ebc3d586fd0df2362c05383dd087e152c51886230d360f2c35386a30d4a1b6432a86890d8a0f242d7858501d60c742bb829d89a212d424b86310ca2182c1368289808a075a075c3830f6d030e02e814d0a2a04040c782370bee03ac06187e30fb620cc194854b0d4e1b6470287e48187053428a81010bba01740c7850b046e03ac2fb8dd705ee030c194888714ae224c1c4838b111204e451b40c380ba053428a8101031e08dc6eb80eb05ee1aa428485f70d2a34ac052888707ba01fc06140eb8bee375c67d8891117a1fb41ee80eb12a2042446342379bae223c3df87eb11b237e41ca418f8f1639ac3af87910f1e36143ba410182021eec144810111a6053428a8879046e39040428025053a142c2f1819311521f9c45b836b06b2048c2c4845512d222741968ddb0c42397c0c74101810a00940a6823705120a7428a81010f821ed43cf87b307ba36c2080cdd7046e17dc2278085004a0534144829d0372142c1b382b502020c8c23889e707c2073426b8a3d0fbe1a8c6738e2489af029417b86a30caa38fa238c7dd08e20bda080c085029a375c15a85150a26144428585e309ae0cb46a583e11c020404207855f0e061b1a2afc0a50bee10fc2aac07f1cdd135e1b785f7089e135c3ef87dd0fc616242b38d0f1065135e17b86a308e2170c45283dd10a111c66cb8896856b1f5c15a886286cf145445e88af0fda029c1ee836b02461bb4463429d8372145428985110bba11c4130825909f606a41b38e410e8e2274249856717ba0a741a481210f76234c1b685dd0a16064c0838871119222dc551845102e105ae220816a86cf17dc6eb83e106ce1e8423086a30d121ed437f87ab092620645ee87b886cf28f442886a30d121ca444c8bdd09250a2602e878b09ae08dc04282b3029a145402e8dd70eb617dc28e822703d21e443ab875f0ee20a243c2878105ee10fc1b786570162048c2c486a30dce19746f2866b0b86040c1b386b08a4f215412e44d7846e053428a805d08e21e2c53986dc88e30cb47324237829a234469d87eb11b208dc23883e10d3511c66cb88ac846f23443f588d9087e1d343a780850372144c28880250bba098427d83e1092601fc5ee844b15b50536012814d046e17742ea84490b82101c0b34265821225fc702423780ba05344c782370f5a1f0c2388e6309ae262448e854b04ca250c5a0426580ba05344c7823709ae) (q (ReplayFast.packedGroup 6 0xc8619088828cbf08ec473465d87760ed4612463b858a0b5c16d8afa8c6f18dc16182d5184518de58c82bd15fd18ae2ce8d568c4311046c8861109d618843ae825a8c23048c1ac814e8c1b1f6c03487de8bff394c10845b3831a25aa23dc47b0a01165e2558502826704cc1f88424822b033c08a82d508d2184206cc03701b10db61b681070c55162e0be83488af315ac189831505320cda2b4c5971a45029e1a980a685db0bb45738acf075a2b8223ec3b307622b321ffc49d03610de61bc8d2917210de61ce83af17050bb617683af0776333a176ccad076a328a148c291075e0eec666429199520ed464f42238bc6078c189420f89b60e4a0e9c9bd03150746246847f0a0d05360a68aab155e0e5c556414d829a31341ce8c4a829b0ebc0a6419f875a19aa0c0c4a10936129466940cd893615a2056c3af07762e7a043c48b08fa1402032c2970619002e03280411376021c36889a30016289c1b885e90bb2288c294851f10ca0cec4fb4065810e0194005858a810f002c513837110aa28541cd8a1880cb0dc40058a271be2088c126890b07522852005c9f70016349c4d186d10456209a005c9f702f20604005825304ae268c368890b00ca26ec721893b02c21b52032c90b003a0dc40bc818106e60cec42f82ff13b2081c0ef893b02c2050c3ea400b93ee0dc44b2800b0da2137412a82251216083c03282b305ae0af44cb406592ca00ac00f86d1003a07ac11381af0c6618ec31a863d0c2a1834301857913760334032813d0292287c32e801f00220dc442a8a1506f203fc17683ff14562874253853701a2074c148406592ca00ac1b886d110aa2854032801d03d6021c13c8a23015a253a066c3710da2215450a806506f200740cf817906e624ec6b38143019a17fc0e887dc8af30dc41b980e30d5a18dc50e8a2b0cbe24ea107c37100161b4426e8225003e09544858965044e27dc0bc837313b20b24107893b1ace050c2d987da841f00744b281eb005627dc4ec82c9035e18ec30683710da2215450a80650db6021c0a48405143d002e00e896503d6089c4fb83710016268c26e8255044a242c01586d70af2276416481af041e1b6e0608a188daf05e449d8d670dab050c3eb4579803e18dc2bc89ba8c6f0dc41b982df055115e6485801d03d600ac15e81af0c6618fc2bc8a10841f18dc32c8282801700744b281eb044e0dc41b9820b04b201f4020821113760cec15e885f10b20bfc4ec82ed1456129c29b81b10c66192c32e800b041d1b46679801c8cd71b7c1d783ab15c5198e12980a088d70c6c23144679442119c22b845908d63494520446b872e294a233ca21122e0e8c52083bb0ea629a20c3c4a7030e123a1f6c3df0ca10a362f986d083ab14d41f6406380c60a34233846503aa084a146c1b3051a18cc235864b04250a364d281b2814f0c7414685670b121b5c331866b014d05960cc809302c91aa66b8852e8b5f16bc6a64137826e1aa2334c0350cd11b2617283488d8f04e42ce83488d6b05d40b0468d86fa12ac34646a98266009a2f8c5f10925166609c8d9c8b2b16542cc849288a7114c22788c08d3702dc1e9469980ee0e4a34ac4d909b6108a346c4db092519be16988a2898711b4261466d844e027222ac45508a6113c46d466980de009a06cc0d9004d0a4629c82908caf094c6f946518bf21182318cd410c5b11dc6c6462389ea366a2adc0790ab5004e00986b48c3734642cd84e70695182e0dc82fa8beb13dc4bd45f180420e4a2e7c5150b9b17ec29745c38b86204a2e5c9890ee9170e3fb82790ec916fe0f581f7178516ce17d82f10a7e0ac22d7c17702fe024c4758e5101ee02d22d5c4490b8916462ee85d10a51162e03e825e8b0b01e442a8d11004d157e3f188a506b222f2291c7c7102e0d64402450b8bf217cc46b449f887223221f4c3e910210a1624f828489a3085c6ad44858952148a1e4c4eb0791103e172870a879717d46f1436b8646271217bc59512a50ad62c88a5e8207346c08183ad076a0e6c5624105820a0ad41d683b515550ad655783bb189904166318c53075e2ad2058c39b189500362ae85dd0baa16fc2ae808505ee094c02e8d61034a177427e800d09d601640b9883b069602c41e58485020a178c18985dd0baa1704216850b11f6101417a828b056a31845e081f306d50ad620783e907be235415a87bc85ef003417b44bb87720eac557415780720282006c05d001a078c2ee85e3010a13f46b2858504b609840ab806d02fa157a081c103073a0ebc64c4103959a0e5c56b400d801a17742ea8102881f20441ef881283c7012c0f1413b873e2b4a074c3af1511020e5488397151d0186018803315e100362ae83cb027620ec0b9805900a601742ee85d50a16178c19a89cf062a06ac16e82df052e0a6447585c1085a12140138061010a13fc635841d0962003445c865a801b027c3d1819d001a1f1c074808314fd0f2e029805d03c5028625680a0833b20741ef819c8277017406280c700a6078c6b085dd0baa0cd42ae813b060e134417c413b8bc60cd44e7855d0bd217742f385d5031616cc18a80df0b82056409d41578b160cd2082c19902ae0592081c55d0b7d02c62f186cf0daa103c18984bb1aa500363fb87a30f8e204c3848705100a2044405836f024617e405883cb0dce1bb408181050019) (ReplayFast.packedGroup 6 0x2ee2136c1ab034a16720e7c71f099e073c38f87070e0209d408080930de9073e0e7826d02461cb2136c1cf027a17943a8862904da1ba43a28555034a06a439687450b1217cc4248d2f091509b631381cf027a17943a88629034a06a43a2826d1091073e3a881ab03520d1409687010e3e06ac0d48345025a18ec383861d0e4e073c1a681a506be1c443a084390aee09641a687410e3e069c147814108962f5c13a82770dea1d2405b838b0e750a3e1a68339034a069c0d48b43176a121c5ed8d3d0c9618cc1478bd28aef15dc3884487802e124423f848d090e17c231dc71f0c9a18ec0e787068c9b1874393463b835606a41a2812d0e02069c0d481ab068a04b41a6844108962f2a314c4cf0e3d18760d581a703520d1c1a285db1391184608485f3065615944c38e070b4e35f22fbc55d0b891726388875106ae1cb22e1c1a5035216c4544822d168d16c6114823d154105ae0d281a904b60964275807d02d5155631485548b5f323c5bd82c51841167607d82f08b3306ac0d482888b17024c0804587834a06a436a457789d615da2bdc2c716b515560c8843f0d5e10c21a6c139069915360c686f30d6114e600b85ae8a1b159c083861d0cca1b6408c836b0af6039c70640078a6e001c2a644e586920d14272817a89df057c0378d9489db0d644484145957a32140a28b12869b06ac0d4859d069912e60c8843d07c21552245c43f0b6111be72b810085030a042e1411582860452219c4a5070110c62f98d8887bb11bc6408c75073e32321b6c19306d90f6e1ea8022878306544a843a9893620dc25a8d1286ff00941e6437d8892102a192c3250656223a1b3c19510dd05c62878170867f39cc35240d18a720342149c4a9134d0346068833b052633c469e4289825a0d120b2c3e1032e28e2031c02b00c504be14a830f061a176c2c54087895206ca023c4b90511008e2178494802f005c30880470eaa008c3a184430c9d008e68a873d0e8e005c02387550e42008c245842f0716206424a868b0d121cc434f86a3010e1c0c6e2812d044211240b240878c9a1724219401799b20cfc37b87470752065c043842d002e1c843c1812f06ce1d0a097c0470eaa13f4011848b06fa0dfc2cc812e810f005c02387550c7613f43c14017808e1d5437b8023002e026404d84fd089217142a4855d0e8e0ea43a7873f008e1d541be82b50e86065c21785f708c21a9c36c8cf50af5011e1e080870e8e011c381842d08621e621e0c74706fa0ea437b8dfb1a290ea61f283dd0e960cfe2c3873c825f089412f4087810e011c381872106fa04bc222874309da1d2c1d486f7016e1cf419f850c87531d1c0238703025e11143a187210be6065c23086a30d12206439e808709da161c3a5412f810e13ac3a380470e061c84097863b0e860ea437b827907821d2a1d4c087008e1c0c04984ef0e25021e043874b0752161c68a43a98e8e021c3a580470e060ea4097874307830df42c38e130e790ea63a3843b010e1d2c39083a907b601f42c3873d10320e2c34586870781161e1be878c87b70f6c286ccf70e8d0f6e043874b008e1c0c39086a30d12206439e866b02fe05dc72a43a9808e1c0c2228742810f1d1c043842d19ae0f6c390850d0be6113c1d4836f0dfe065432886a30d661cfc3a740878a3a011c381859f0e42335c043863b012609cc38943db86fa0f6c6fd873c87530df41bf85890b0d011e2cf8047010e0df43c683a8808f011c1d486118f621a5c3a543a98e8e06442f984410e420df41bf873d1a2a118435186a50d12348436288191b721d0c2cc87310c220ea43cb40478e8e06442f98441027a167c011801706fa0dfc37b809907c2011c230844b0d4a1664690879b0e611ec6390837d04f237ec37b463b86fa011a31bc63b0c6d1e861d08cb48f3b2e945b082bb16d5193e1be837f0c9d1e6e03f86108e7f159439f4799825e1d0a3cbc3591c41161e39885870b321d0a0bac17d02ea058a335c37d0cd51aee3cb86bb17451e5e118824918191e3628a83cc825f04bc6f047838dee1c4c13887208eff04a407881628efb31945d082c9191516ee2dd82d70c6d16ee2dd8af505822ba22ddc2bf05b22d8a2dbc5bb0b6e17aa3acca6f0776246237ec3bb0746291a2dfc5bf0eb21bf2386c72b0e520e8c0f5c77d03d61c323beca9d03f22a0a20fc41f08151dee08383231c0d1dbe1f78cfc8aa311dc2a846c389521b0a3b6c33705d209623b3c12b0332062c064808919d51d8e3b18b8b072e2e5a3b1c3ad07362e0a3b0c4790f31144644f87bd06362232242c511090a2e2c24b8b888ebb22541f0877a8eaf1d5c29289728eaf327c2908ca88e5f0d7c4574475989a03045554009845e0022109c1cb1b6a2522004c26309a611d4004821285d70bac1038e2a85230a4457282910e5e2b72235c46b131d1cbe14883ad15951cae3958b3903e62e22395c1f903d62f42394c72903f207ac5ec4729972a07cc59d472587b222da386c1f315250a06140887304ea1e32385c0390372017a384cc61075e2aca382ca87075e2da237ec5bf166a07cc5b646f98a561bb604285cd0a0d16fe0fc85be8dcf07cc5e046e381e2026236ece7704c11b6e128817a8daf174c2f1852e8dab13f412d46d184c60cec41246ad83ee0c7e254831e816f02dc335c51507a110ce0c8843308c1))))) (q (q (q (ReplayFast.packedGroup 6 0x72c076411d8752010c1d783ad0ea6241c48f40cf875200c406788ed09360e02076c04307520e5c1d6845708b225f4369896e819f19e43018043075223b4055849b1475010e1d488ed093628bc47880ed077a119c2268405128a00c40e2840307ee0e0452d8a4f0cee19fc33d8535019e180434786170d6e0fac0ea80ef0cde123c2068125031a047430c869d0c1235b402183c706ed0ea620f8a1314360ea450b83c508b20ff422788dc87fb286c50983a9142e0f1420f83fd073a243422c83e107be1e5402e881b1ac223b40fc8966889f149447643fd94360ea450b839b14510ea650d8753120e28a41da890c815f101405741c581da0ef42338d7f149e0ff447f8a5b038a270a1bdc6350c0626fa163c569029d07b61288d38838b129423441a183da011a076c47f01da06844c08a0f05aa122c4aa41a1834203b44b182db091624e20d0c0ed05ae0b64245892681db03b40d084650566081c1758857145a0eec53b41a181da11941598459040e0bac6a08857124611e453b8d1f08a103b607682d908de242416389a103420712163c03d0566094467784790db5071607682d9089e115c0e282c710ba03b416c8a010a6a0dec47689f9075227ea237c46501da0b64159820710ae27e41dd8a0a889f115c22c84d309aa113c50542c7858e26e416c893088cb11bc23f89f513ae0b5c16c80ed12bd0b1e16382bf057a0b0423f8955038a2602163c465058e11fc507446585161192245c3bd080a119a232c48b08ca03b44b1448b880e24e2237c46f01da0b4c23f82cb141d11be23f846e890f00dc4a6447f877a100c233446f88de2604166896288df0b441648a0e88d30b1c6bc40ff806e03fa232c465141e0af44e94465858a0b5c4dc4451945a0e84526444f8da627f21e0c10907810ef61de844f07320e7c50d43bd8ea60ef2227ca17075628fa20fc5e70bae14ba007c00f1c590ef622b84591a4a107c51483bd1219107e1db83b9123d106e20d841e882f105c1ea869d0d4633da20ec0351bb110262228392827304e43154401827236aa110c07909ce08821f6c57b170102ee05d802683cb01b40f243e78a1e39321c5c4cd08ca132a00bc0170b090db600b8766869b005c2fa40d9802e036219ec0170cd10ce600b8594826f005c09b431d802e1aa2095c01702550c0e00b8d9e8603005c31142b5802e372a147c0170ee509d600b841c84e7005c25940b5802e02d2136c0171c1109ae00b8c9484d3005c685420d802e36620e8c0171ae1073e00b85c6838f005c0e3416b802e33aa02bc01700ad009e00b8026829f005c249412782e601ea011c1910045021e0198086819b12a40664101840618c2032c10d00c9008e2f98b9280430c744a0401587ce1a6a001c71f02d6008c00a8003004212343a285cf07221cec15a83db0e81008e0118101002a162c3884023804606a438f816b041a06945a38101002a162c23f848d0a0609aa011c0030046073c3a285cf07aa1cea011c14f0e22008c139871e8047053c0d581a9000635cc09380230e3e069423f848d03521ce4281820d1b99008e00a8003035606a46b98021091a173c1c882b500461cdc39987350892384a011c71f0e8a1cec0118740824f053c00a81ab0352000c6b9871f00421234387871b0b9e1c6438a8391056a008c093414f829e162c00a41cf8e920f7c3a24127824e1c5a0a7c6f502021c7c09382710e21052e32083230a1a1a9a080c71f0dea09e43a44015802a06a400181a50daa00540a586f500ba04020a5c0bf08dd049e2c38002802b0054388822b0452049a080c7070ac61d2200ac74502d6000c0d581a503520054080825b00fa13f43808749024606442fc843d07be0fb40a586a501ce34840a78351180e1c8c2de82f8802b0054388416b835606a40018d730e5900560d581a9000635cc39681a9034a1c041aa8b47044e00542d840038e3e000c0e7820d02d6089c0d481d104d22fda0e7c1cf0e5909a60d481a5000605ac38f820d047e2d1a0e7c269039d09ae11f8bf684d306ac0d48345025a000c1138014839f05ac2e1800282d71d440018227035606a41b085c905121c02093c71f034a069c0d48b4704c62cda001c1cf0ea21c4400181270e5a0d342cc87410e021bec3a6818d0bde05aa093c751024e17bc3a641278ea209a43a0843504d61c9c0938451034a06a412d84eb1bda1bac136870102d6063437d426d82021c7c04986f5014a0db437d426b83560694136832d05e2101c179426984d209ac136c7230ea21c7c248847f034e06a43a685610a962f341318bf884d706ac0d38727034a0cb4601830d05e20bcc2ed817d0802102421342698e9a040437d82690326063437a80930e0109a63a885ef020201f40d282690dea024c310870084d31d4405f8269014e1c8c2f78589034a06a412d84eb020206ac37485ad0a920be407d8e56800706940d4871104b604043a881cf0e3e0dbc001872d0bca16241a980930e461bd413680a5062e0cb437d874d0e4e041c0c985ef0ace09a43338303060209ac19e8969089e1d12134c1930d5621bc3a240038ea2073c0f4871f06de06ac0d48339069a0d1c1a2861d0b3205043a0858302421c9c380845108720d7c225800304d609a437d85b30e99000e0d581a5034e06a45eb8b3f1762135469e864b0c6606c40d784690006) (q (ReplayFast.packedGroup 6 0x1440df800300aa04ac0e081e9044e1be42378e47091213cc116828d0562091417e8445051e011c3228681070a34343b8878107b61e22147cbb3175a15d45db4271844e014414e83c5037e02dc00180550256017413782f50026060c13f817503821be42378085091208b42978dc3056109be07d80b6848b09c4431835710ed086e10d828e845b0d2c2cd828e816f014411380b700ba00e467784ad0cda25d40478221048904be66a8102816f02dc028829d044e023c1e2805d08ce04bc120818b010a391c172852f0bf609bc10fc21d045a10fa0c5c9d1044e0214723852f0646174c1878338825f0a741e2805500ba01440e0822706c6137432b821f17e601d4097844f08ae062a233c05d0cd911965e28bc9072e2f1a227c4dd0cae1a1403a8d550a0d0f16103805086730f147304245858e09bc12242c78bf60214294426f84de09c443b83610fad087610e8abe84830b1c1158241153d0a7614e8227067209ea21fcbf50aea2fe21e2c27110c10ce61018050848b23d41228904858f2aa41168be28543112c19c8a348223007c088429d80a2089c02e862d1b51032614e80c918e10a3e00181c1058d0a365ff8be70aea3002027c06d009e025a137c75f06c21e42121c45115e1073e14d80268317066c055404f80da062c0ad804f039d08f625589368477311c16d8b0081930a740644229854e053a0c6c44f19150326642839f18f5014602880b78a56023e670827e80a303240c1805100ba03142ef8183011e09f46818929016e06341158b4b078a2d320c6cb77078a2dd2064c05100ba023c113827d0d2e02dc064822b04822a145488a8d04420f1454740c9811e089c5bc8a8916ea08b41e28b4704422dda05bc26f10150146113827b016e08ac047805b00a2060c4c88b4f169a0e5c5a44051844e09ec02882050c2614740f480b7048208ac0478a93150a2a0c1108a8b151e12dc548849b098e1ae4300893f151902de113808f0486089c0478a89045a2d1c6f98071044e023c1168b4704422de4060808f16f22ddc5ba83cf078a1e12047c08f045208ec0288227006a02dc0f4805d040a184c28e852b030626442ef8bf5175e2fc424e84b7098e1ae4300893f17dd02de114823b044e09ec13e852b0d2e060c49485df17ea2fbc5f881f9051d023e11e823b00a22af455f823b047a089c2d88221157612740fc8525031a09ec1028a99096e131c35c8601127e2ae2028c227011e0884028828d16ee0324234805d04fa02dc5ba8b79051f0f14405428d8192023c0288469031908fe1cb8c74831b08f411f82270442017413e80b7101606340c18c8118f20f14644418d95762ae41e28abc82f70b4c5c040c9844e023c0c6846700b60154104817b11ce13740288b7d0192184c7238575170212ac37c418d88ce015402d808f044e08240bd818c843b15d4561417b82f601b4240828f04390636113808f047a08840288abb157a0e5c55b408f811e01740c68051168e08b45448227048700d44c88b7716e60e5c5bc418d811e017402885df0452089c2d8803513222fc41cb8bec811f0634028808f168d08be458834a811f01445be822f011d0636114805117ea08fc047c46704fa014423480c9044e0214560808f0a5e15d43e385fb17aa29c421f857f05190146028805d03190146115823b00a22d4c0c68ac1047608ac121805116aa03240fe8575011e2d5c3e388e30b7a2d4421e8a70831b089c042822b047601441208a85006a26440c6426983aa026a0c6cb4d169e0f345a583c50f0a09c44354051831a0a8402884dd0306032402e8227010a090411d8ac104d2173434142a180a2060c11384dd0482032411d891b04d2140a0c6c22700a2137410f8df300ea349c001846704fe021415085fb0b2613e4104818d023a053a150c22700a213740c18241019208ec7238a930aea2a5c255850684d312ac5498575152d0146113865f1a6609a4113865f0192014423b428f8006009c0f3813105421392028c06d043a05ec001803500a20a3c23284e488ef089c32f806d11dd1196232802705363512134c0c90486382c1348467844e09ea134c0c9011e09f447181998bf614b2064c467047608ac1218241168a2dbc0c18a86811f1b3c23b800315820dcc064808f011205ac186819900a609a20ccc0b5052e2a545c340c98332000c41d817301920c34029805902c202cc23fc0d7004d11de113827d1b1a11be23b84810df111a623381f703fa2df2233cb65045208fc11e8be3188a060c55444658542086c0134189826e109a0bcc1790312032222cc3390845115e06d811088a30b3c1698ba084df09bc435444f85b62c4a226c6f11aba217209ac1350262009a1c5c575114607f436686030715107e0e081b90a0d043608680e487db18dc1f68aec883b1264676440d894a360a1fec6751a6a10ca1f7ca0d058a26da1f5c03706ed0f1e16d8572877b0e441c784e3084d0ea618c87f88087010c20e4377808614c21b6c0430edd09ae02185b684d3010c1b641d38086074a0eac04307dd073e021826a81bb010c06e41c5808609a20c6c0430a81062e02186ee824b010c2c7411d808612f2076c043039d033e02186e0815f010c2f540ab8316010e02183bd015e119a021c3a911da126c05580cf03d200c402183ad075e0e5c1c086790c06047452489111ac2) (ReplayFast.packedGroup 6 0xa3a105c3271022119c40283830f8d077629683ab0762314a0dbc52b036e05c415381ab09f613d4115820b052e0a64106830103a2077425f420b82e20a9c1b981b7011606ac048816b09f613d4115805d066e0c4c0d580c7018a012c2aa80aa836f1a5c0d58171054e15fc14c830109620a5414b830509f613d411584fd09d60a2c02e883b0a720c74189809f0bda012c02c826d016a06dc171866305ca049c1c48239041613342a683d50b0a133c23086a30d1236e4431887706b21f5a105c17109fa114c1058e1907ce2abc4f18c61160e31940a1855f0f3e1fac3f687d70a1e19042b785a11a1d0f9e0b884fd0a6908e6291845a841730fc55483af187106de0b8805d039a17b404f88b102e613f412c820b19aa160c0db84cd0a9a0f5426784610d4619541f3823906561eaa2c2c1fd190d06de02e817109fa05cc458825919aa160c1098e19056605c427e805109a610a43f881b68b07148c40b832708ce134c6424213987e2d946218213155115fe182817109f60a9c0d584f50456017441d83131a82012c12c8059056a363411284831b5d153645e87e3114a15343da44cd8f760cac468445b902e2044193846708b6133435185890d12201c6dc87f48af71c145b3457796d21b0c626456991160d7c3f34305854e0c14183817109f606ac27a822b00ba15e42b3c30103a212fa2b1cd4b0605155606f820c87b71ee43d987bb0f560f6c3da454190b62214444888b07b6221a296cc63189a0edc62f450d864213a41d98aaa8a072dac18f8c4e854f01740b88dd3054d13b61d08c588433000c10c834a8927319c62783ad18bd0c6606f80aa854f0c6415381710a5609544588003068e0d2c06f805304190a9e18c82a70a5605c412988b102e60d2a153c17104c20c640b88259042e000c458817306921b5c0b884fb00a6016401382a7071f0c040e88492863305c418c8093071e014428e80bf0a56095c12a8e270b7e148c36785408633140c18c852b0a06215c0b8838f09d9140e29581710a06094c0d2850d1c4e0e3c028851d017e1b3c34b852d0a4615065de8be3046e30ea296c52d0a6214d670c83d50abd14c65de81f3188514b63738c608a1b14e40b8450382e20e3c36784ed8d2e13b20dbc1b716d513b60a68cd504b113a61908c4e893f1f9c4458351115108a624f865a814f200c41087fd103e029c40440f78b1203da10cc21904520d22071c0e305f11396276888480d301a439744e390aa15a46b141bf826e009c22581be848f22b412388ba826710b409987f089ab01d411244d3946a112a267c43b087a1fb2266c5f31a3a33da246c5f3067e1182147c48d1a8e0a3a11bc263046d132e6dd883e897b374410441c78bf6073400e81a7038d12ee0e6801d1b1a22c408e4495892a20d20b8c05d02e201443f9438f80ba0cd20f5cb5f17322e445a780d116f1078e03b838e82e307a40f584bb001a078c0f4833702e112ee2e681ea89670fdc202810c8247048c42241eb8a560d940f48d8d0d2e07a429581570cb607ac494849f8e520e5c39541eb8a5607a40ab865b03d60ebc39541b783f215cc628417183d214ac0ab85be82471f341ac883481ef048c0b840f181e203dc0134005800a06da249ce27097d124600e811c891b32746a38ac880f705f403d816a891710bc21e87c8864f10ec193441b8836050223bc37302d6009c05580df062911be00c80aa88d304dc34c408386f2020c545446790160f54408439987660e641d58ac4864f11043e54325864a119c19387be88cf223c19587ae81070de404143218976317c1d78ab086330c64190446586260c5416e833688a305ac19a444f875a0e6c637427f84fe1f7c1ab87ec8753000c01343558ffe1e94194882286430ea4190888e84ff0d841aa88ae838f076c27984f9038e09fa15dc6d70621015e06380568487090c22882d116590ae615c82bb05a62bf215ccb2d057230c221fc22b0621105e115831480af031406780568793129425483c917550f1607a8026851b176c1464339989a15d4651429d893e1f9a147c39715a908e643e87d9110208e4433428d89d208aa071c0e3081504463ba854b0f21006600c8110817b007c05e427f845602ba13eca91063e2b1a138c8d3117a384c466426f81ca009a0c5c89d03162342127c1950eb5091621d8416848300f447e422d895a18ba115c56d0ad6053a10dc3df0435087e27180ae84370f8412541c189ba053a0dfc0dd0815062e19187ba816f01c405e408f93fe2aba028c051011e089c13e818b1b51023e05b8051044e00e40478cef031712b429540b780ba09fc29580b7078a0a7402e822700a206fc0e0827f0456000c02a812b010a391c29785d3097e086c120818b05ca087a115c0b7053a017413f8051037e000c02a812b044e14ac042852f0ba617ec25f821b045a0914146421b8cae086c34241c180ba09fc29580b700ba089c02881bf03062644275827f0456000c02a812b03821be423780851c8e13cc116852f0bda0a7402e89d100fa01440d680c908ca10b4686819508be1a9432986c5049e098c4318e2110ed08ae02e822b0a5609fa115c3c5053a01741138051037e060c4c8822b04de0b94138428d8f020d5c3c8427184fe062c5f48be5072e2faa137c227078a060c02e826f05ea004c13880b7078a0a7402e827f0456))) (q (ReplayFast.packedGroup 6 0x1d5c28f811683ff07fc10f851f1c1d087e0ff851f118623a41ed420b997230bc66380d1181502461b980170606031c062828300a6000c1068035011611440558411002a078c09880db0126016403e825b05f234246c682290aba148c0484059866a005c18180070506358406380c500fa08440298003041a036c17c84ab05321a6c49480dd0116024c01a816b021a04c402c82290af238541a68523080603220a9c00702a5036e06d831880b312ac181800700b22612093c017006a017c025827b0416049c14042138a2612fa0c8c6590321055e0ab87fa834b2c245b682c3182d04460288110815b06941c9401b970a02b45484017802e02d400d801710ae0cdc0824157911a09dc42d401b802e02d400d8017066e01446308c4d16d204460fc86c280370444181883b02ae005c00d82130d360fa411183df0a21084e00d88b88223055c00b801b020a215c2bd81110a4a07e440941a589be087a0bcc7611c7905ce56383a71925055e00b8336825f0b0416b8b5e8237046c0ca8d7c8187127420c40b5864a1e8c54a881481670f3c1e68177030a030a02cc4811b19008e48183bb13dd005e059830300a6008c02c8039034a006c0b98153002e097a059c1030047006c02c828100a602d400d84ad02ae094c14081a50a72090c14c869b02f220ec01c80b309b6391436983e9117210f409786cf0456008c17382e3033b321456d8143165104be22184e88167053418280b30d9e019415a804280b3006c097800302060a0402c805302e6054c00b825c825f0c0c141800300a601640b9812f04b2005e66a869b0bba005a097c0b5029a006c0018303050614e40b9805300b21b3c12c84dd0466067417d40b5803602d419a82dd05020ba417581730426040c0a9825f055204bc28c869a8427006c001828102e6055c25682990d360fa44758243087a0dcc45c8247042613dc11582e68487090c3f44213990a2b6c64e8b291996084c61642478a023914267848105420a3a05ac28304c2006c0018283060614e40b9805300b202d43b6819d80a20acc07a840507f6009c03c83e901060a3c11c84250ae60c7424540b58036000c14183030a720164028833506e60c5c12c84dd04660be42a78309052e0a5412380b500f20fa41e780830e1a06743e3843d051e0b9c291829d19160f1c638431d83f2327a181c01b05010b9e006826a84670dcc25582330b7216d4115800d015d0ad62b68d8c8553070c27142a78ab61b1c42a42138286084a14ec8110f46142c45a4299801a0762141c01b02a509b613a83d2846f30ec6218c3f177a2f8c2988525046d091e02980591076009c14b831484871f1c13b87d6848308ac2b142338a0a38f426e8258842b122423d41278006158c2b5856d0602386a027c215009d02ce059812680c708cc031421380620ff20c8c0510505054612882408273064467c411580b601541d441138006053a053c1cd0921028e0178114809306ac15a40439a9609b200dc01b000e09ea00dc007014600d402f804b0a56095c105809900921b5c07b8579066a16fc12a88b11bfa37fc00d84fd0086029c154815118261fea07bc4fb0006159a021c007006a017c025820b0132095c00183030086155c27d8003071d010e03e82fb05e6056c0aa80410085028e00380a30dae03dc19a820b000600e46af845108c903de0518335066e001c458852b09ea13f410580f7072202a46b4813908960a6207bc0a3066a0cdc003852b041614541e6820f027202a2051c52b09ea001c10580030dae028c01c88571abe1c2c1818dff07221b3c0a640a38146001c45886d70a5613f4105814d0d9e03dc054835b064a39ac1aa83e108760a3c201840504861fea051c0a304b104463848c508147001c105852b0c0e14546ff805f006e340c0bb817f09fa13ec0b0809f116221541a4852f0bda0614051820f0dae000c12385bf097e0c4c18084e30d9e14fc3fd8e1f0426044c1f081108427084c62184b71779091e04f805f006e089c7138d8d182204e42588561048e084c089811107c211d45b48e1f0ae504463c781110eb609943c3424781ee0c9473583e10972090c3e2421985aa0b5c586420b802234020eec1dd075a146a0eecc5b072e318a0e4c131043106de0ee849282e31b2c42e41338486387a08ec95b08ed044e2b488d282130b5c1608b6081ef133440840918416205a003c2a706e6001c06280c702e20244045800302d602ac049809f036e017429584fd09ea13ec6b082bb04560c5c19b895b08ee009c09b846909761a5c09880d5089617b42a78549019238640998d890d461a742af83db048e384c13288be804710fc0d3830c800f06dc02e82a706e60bf40b88109034a00e4295817310761b5c6e988b109f6215c18883151a620acc29c811303921a5c08e85ed039a0d2414e809f09d60e2422a80f7099e362400386a30a461a242af83d51b7221b43d588770c2221d2003cd8900461a9c6388c1f1626322c33284a50a6e0b9c0034109836e0174153817100a601640b9883b0dae374c4588311062a069c34b83370a720422182c027016a049a084c1a702120a76269842905330a3c3f8829d04e1042619b801704b103de04f87bb118221c446888a9116e1f9c469856502120dbc07b402387aa229445e80230fc50a3e11c8cb515b60e8c64e42398732) (q (ReplayFast.packedGroup 6 0x6e417980d70b1a0d0407e85d9057a096402a828714b2082215ec13f08ae078a15ac30b0411079e10a80d703720ac40f381c904b1079e2a8813f03ce0822153c16b01c2311a0c3c1db0411051e592839d150105067358141028b39b43d64141911a09e414640f5983a320c1628b7681d714641e640e5803e03941f88392805f02e413a83d0805303ac014802f152103ae578802b14fd03a65968af1030e2c9a06cc1470289033600182151c8a04ec05d40af857a03345c684991711012606c8048814703d406980f30281022e05c83d280e701cc18180e9075e2c3c16d8c7680e701cc0458ca5163a2b3c0518b8c81171b0c1d78a9680e70b6416b8a79075e2bba024c073042a0034075808b054e37bc103833306620dcc184804904b2172c2fe811d015e02ec20d83cc809303ac1988073042a0034045805b00aa081c12a8049055e007c05442a780b601541038ce5090e035c49081150092023412c408b80e608540758def001a081c0458091033f0ccc2e5408b80e608540758def001a081c199808b04b235ac04680f30229022e006820706660a9c1e685cb0176022a075c00d040e07a403982150aa20ccc0018227056603ac2558e3d0d1a0b8409d84dd07f202ec06840eb801a0cb4103833301d60be4145819e850f13740e486930561067e4c784630f5a0dac333861f0ef61f0a075c00d065a016c02a820700e60b7c199800301ea067c0758287017604c415a433f8f861eb44c7885108c502f60cd80ff017a0dda193c05b0dc604520e4c217053604520a0c331129a38a2039c0d900e504c605c833d079d0366012800c80e70034039833301760c5c193407380aa016c199800309ee13fc1e683d3026211a40bb8073017238d40a08673088e03640b14131840a081c12c82b50b26085c08a81c9026212fc1a4856d05360cc219bc0031c6a0cf219ac0650ab60962199c05d00190c9e3d6898f0f86380c72c416b8f5a172c2a5832082930a8c0b540eb8f86142c0754147828e052453f42b584b202a442a82b481d71f0c3d6898f01d6118a192c2b306610ad603883d08297038c6ae82b481d706540a540e18b960384075421b811a0254013410d8256009c1f9810c8177086c05d416b850e05aa190ce630f210c6618c849e82ff11240b3416f82de05fa18ec7c3131e0f0472c417f8ec2105c198416182fe05dc0b0424b9a7e37ba074c0e916e501a612580690c19092e272860c822f2c6c3618af08177045c3c983d70495010e0218d8e817302e405d431987be37da186cc9d0d862e6a182c11d1242022a181ca890d862ada16ac3fb05be151a15ac8f705f107ae2be86d2814f029c1a6412f87de2582045c12f1c21020e041808b0d860b5416b8b1c81a30ad40f586c301a1022e04186c301150b9e5b98c1b058a31da16ecde719ca150c6fe42c398e21b0c5bc416b82d60c5215ec0cd094e127465542b596f215cc63842a996f61b0c6394127824e222a084c1090b5d03465fd8c251926034464d417185f2102c0b880e2853b00b4548412f825e385a084c109174a0af4619412189b61a6208ec1210239054e0a9875c824304845d082d915e10a663038064851f10ec21788cc851b216c43a83290f5509de0ad826882b305740ac836c848f01c405542438da601920eec1dd188108ee02887a6847326c463685a718cd08de2f9833f086108ce6388c7b07423222075c0eb0ebd08a621d848c80f7061403d422380e602aa10fc88b0f760ca446841ed843e07b41db84ec843f314c633839f18b508361f884c08417101420182fa839f13440e7834683ff154c2ac814e83df0254046856283db313c1d28c4a83c7066c0ea809883bb30e41db8c448163077462980b11899028601f80a08387057c04e41bf8d8630e209ccd97027106c61158312834b08ac187419f81fa0f120c6c2d7187d05ce11d8b6482af14341908c4c82a70f8c1ef8778827709d41e6412791520d4c469412185ae38c208ec18d16f1036e36f819f01b5045e1f18e4881bb03741f08a7281bb1c943c540db88fa329c1da8ac880cb08e4147806502e5031e0f781b0818b031416b82bd184d03165c682c116b902462dd83ec8037240400d408b98de31c41ce8ab680cb0ee409d405382fa1ad2021c3df1c31005e2f1828c801b0c0c0298017000e02fc0068043066602d402880030506024c10680650116215c0f68995046e055c1218df706be04c46a888d68117005c003807d01160dc41088157080e37d2045c0170126031406383eb01b616fc003815718260694292881280cb010c713405987860e12021c00d008601640298017011603140638373006a0cdc001820d02d6036c18682b5062101660068337024d010e0218153024d010e19b800d802e0c0c029800d0506000c07a820c801b005c18180c5018e014c03e800d0086054c00186cf041a01640db80650082036a032c40305e9016603e8d610422036c1784043801a005c1818053006a054c0458043000615b41068d8d00c900360068334802b00c46c0400d8606005c141808b0126016418b80c5018e014c01a83730006114410680ab0822037406d8131012206b417581c304a2001c121801503c604841b980c5018e0acc01a807d07d210f40df8117001a0734146811c822f090c02883e9013e22e422e84710d4e082c32481ff1026) (ReplayFast.packedGroup 6 0x14c186406980d613d401684ab044e000c1fc8407080601c46f781e10a7a00340f4805500b601dc034833504aa02540ba808d025609ba04ac219086e0aa2034cdef0a7612ac0f0825304ae080c1258167061e01a421b81ea80e300b4201840707f201ac27a82270006155c180800d03d206e417882091162015402d81db03120a1c12c8d1901d603741868577051e062a035c02d080e01ac01684ab1bde00344588003080601c4102816f02fa05d468b843680e312ac0f081e9044e000c102816f02fa05d41a4806905d60aa2035c00d005a12ac00185570602074436b8194805b00b427e8020805b0084458802d09ea0254006805500b6027c17982fb041206ac26880a904b201d403881cd003a03ec0cd806b061602aa054c1cd003a02a40f1830b08ad027e0168095001a008445886d7040a03dc04f82550dae22c404f800d040a07a4159851d044e0b5417c81c910aa02cc06e80a5815e00a413e81530ce2131c360863d035e0de204fc00d00b601540018259039e01f40e0800305aa0be4071821108ae0a7c15e813102b10256010802d09ea107c0064077884e062421180771bfe0e42035c22509aa01c4237405380a609c421a88c880a710ec138402d801a008436b805b00aa07a427d82270006014c0c7802d040e081419880f70292120c03482c301820c0c10b810d019100b60298021116200b412a8e7b042e01ac269834b00d20322016c02100a6063c04a805b00aa13d427d802d0816055c36b816901b200943ed80fd057206fc2a2402d916207a41138003085a112c1fb813709a60e24016816b04a61b2c034818c805b027c36b81e90a3a089c275821f02d211743528687077e1b0c016825304061b2c07b80690a662c4c6438c8b05a60e2a016c1b100590256458805b00aa13ec001840507f600442438189041e09cc29783cd0bb202f2029c0210dae016c02a800300a6081c102833101ee052417b80a501f2023404a82a5022903e60b08d030a82037408e40a5840e0154001840501f2023419a4053804222c40f482270456014c205817502ce095c12a80fd1bfa1bc415d8d450232140c448843b024d014e1158223004222c40f48227085a1114029807d04ae09546fe80a50aee04641f08126814b087c14680a502c9014e36b84f5044e014c0b08d03071a047c0a6416b8aee03f4060816a823f07a46a281691c5e054c08f811d130508ae01088b100b6015427a8003080a0fec07c8189011a336c681838d00c9088e001805b00aa04ac01088b103d2089c73582230456059c0b1825704aa05dc2bb811901fa37f4681812707aa1dda115c00300aa39ac0108223088a08ac12b80fd0ee908ae0b0814d1a061b4a111c40501f202340ab410d889604dc1504095812a023408641eb9a8a3102085ce1907c2042a072c1eb08d209d4045826d030a039203dc07b051607aa053c5530b6a16e40534219849601a2004c1f30011041e0fa8106842f04fc19b40c7893a031a0a1c14312250836222820c842b13845f941c1865a00320d5c1ab08fd06a60d481c083cf214c42684390fa106c607e894d16b101ee03d81b0837f357c25f41878456061a016cb85173a2e842ba802c833b062c73083e51bb9065610284be8023004438e4143869e0d7445740f981f203cc01340d981b20672074c02904fa03a45bc831f18e103a60a1811706c203a20c6cc3f01822aa20c3c07b062105ee02883868033048400c820e81bf0ab415580df1aa105ce028893c82d72aac18f8a8682430484111820e8043184c0248020805b2a445cc802d09ad041e2ba841c8153023419340218152041c07d802082a7327c3618b9c823f2b8465d83a31945041e054860b050102a602480a881db09e43c040a9804203b412980a9095a140426c8dfd04ae041c2e5811f028a1f0c190816b087631a208fc0e7085a05143e1898f0642181472c410789d6059c2e5842d028a1f0c4c783210f5a05ac222819519d20d4c08f823681db172c08380a9042a00845ac892101ae252c4c980ed042e045414040ed84b237f407685db03dd041e2e580fd820e03f40a9817b15d9054e16682cb15e9041e0b9821916e20b6457540a9809200840838257015202ec0bf80f3030d041e01080a902a62d6408380d70176061e1408025000603e40454169843e0f847354107815200840a98b5902fe09546e286f106f902a62e580a90042095c0bf80e70f5a05141e5831c8153172c054877d059a0b445bc402180420a02054c77d031a2da2010c049000602a40108373020e06f412b8141004a0a9c27b822b04d6055a083c0490152041c0df82a6820f01240838169030e2d640018021015213dc27f828b054606fc0f38172851708ac0a7827503b612fa0f3c319026506fe054814082d3041c0248b590152121a08cc1bf16c9041e05485ca804302a4024809f1a8a041c12b85cb0f861eb4231898f054e0f2c42880210d4e117c216837507660f7c2008df71551041e0548d45013e01242e58b590f861eb4231898f051605a41b581070cce1aac30f845f023210b44f04187817604ca07ec2cf05920b4458c40a9809206e430582f3030e08544cc81e7052a03f405442478672327a054c19b056a078c12c80a909ba135412341e7837201240c3860b03ce0bca0c3c1b90092000c16d8e37030e0d3216dc0490c16)))) (q (q (ReplayFast.packedGroup 6 0x1a604f8068809b013405b40b3806a04c2055c7a703721e8a04dc3ad07560e5c6604095812a2e7424d8b84812b12742548c9e81232cb45988b1d01222bd401984a900a202540d986350c062954590409581222bd40fc8b3080a700cc24e805103f2014a048c00d012200e404a822101360ccc47e409b828e2cb204ac20315ee024457c809384c601444134091866600340f4820315ee024459884b7092e147c26386b90c9618fc0048af904a22a041da8b2c812300b45994075806a2642036c2b700e901ae27984f909fa1be2007c09d02b6010c0aa803b013601bc20288fd01f6101c00b800f0b5601ac036834502020322007c00f02b6010c0aa8095030a074c07d8407002e0064071830b16b201da035c1ed012224f200bc017013a03ec69b80170a56184a00bc42b002e081c1404017802e035c14081b90b96095c6a180b502be103c0a285c502220c82013c7e91cce1d7a00bc405050206e412b8003008600ec049815502b6023400b80cf0156009c20385ab021e0c8405e83310221005e128808d02aa0a040dc81bd04ae00ec035820101e606141fd800301720ef400b406b850206e42e58257016a0c84203806a81270a040dc8d6a80d705140884043880a010a02ec2ff0469010e203806b00ba255c501807d0082271c53581090bb217842e080b300860c842e585a505e6012453340438126010a059c24d0a0a26a453385a5022d010e50185d90bc217041b8804314a101ae2ec84070bc217044ab806b022a02cc469809308821f9a08ac95700fa01742ec84070bc217040358051008210ec21e87ed012603ec08a883080d71f0c21d832080bb01f40208957080e17842ec85c100ba0a0430987c3064206e42e5843b14d6271c1608a0280bb394c03e804112ae101c035811900ba0da208cc119023e26d208cc5e10bb2170409281190b4e16a44f98a7505d201243f0412593aa047e10381de8233045c4d9899d05820ba44484117803a0dc4131833b10d101ae4ab837314ca00341038a5100d627a208ac371028604ba088c239188e31042d18c44821712740288e4f039504060a188910b3e24541ab888481f31dac1ec83e1108d03de1e68215079d030e09a8d5080db0754036830705b902fe02880c3039501d603a8b63186a044461340af893a0dec0b64075815e308c03a80f51832014441782cb15fe1f846db8c35186e11e428f88410b220b1c4708914815f309c0578aa700ea34dc0808c36815f02bc05f865d005a30da057cc3501ea30640fe8c3501f2042c1018bbb096e02bc07b8be082170ccc3b240f981f203de12980f681f301d403e825f10ae080c5dd8045185101d603a8c3701f201d461b810b000e00340dc80511082147c61a410b81ea306408581b904a22f846af8bbb03e2298a085c0f505ea00f403a8c370136070c0378c33074a30aa03ac05100ea045c085811517c1042e08b80f50215045e0dc800c822b080c5258bba80eb03d426e8115083e195c03a82531aaa1a1208ac2530217028417a4101875a30c207cc65d154d03de32e8c3681eb081c00640eb8666006205ac0b501d211240db40b581d6351407580e900060dcc22485ab1b7a02d407a81db03fe049407b8093028103de07485ab080e05fa07ac1ef19ba0c4a077c20304c103ae22485f701d30ccc01640e58b020662048c3dd125a024435d823104920e7c60240e38412003206fc441087a214a06ec02d04c1034626d8596819b1bf4348890e818b0edc3d040c1840a003205ec46b0b9502ee129822c80cf014441e883900ce10bc21a88d2802f0cc400b83148167014441f40af9166098c0c88642815301443e640a7896e075a052c5091709028e1e48d2c812308c41248bfc81172d3c1318b3c8107012412e407b894a0fd2039c7cf03cd01a603481930f1501a604f87ba80cf20f424a882d10520914412402980a2210a00cc0a7003200b427984f90df100660168505005a006403d800300d20fe4255820703d200b415982e10aae0d9434681a90f1a014406e80d08033006403488b1040e016c02a802d0006068c014806700260cf40f288f9060a050c15780f5072e02a2033c019005201a436b88b1040e016c02a81e9005a000c028808500ce10141fd80a30312022c12140678122019c205844d0de221741108421045d019e1fb811d010601cc209844b0da605846814029805a01da00cc02d034601a40f482070566019c19688b100b601540168003005202941fd80fb031202740cd801900c902960b88221029500a603481e9040e0acc033832d00b60154102802d080a0fdc17c8457005202740ae8268805300b4042805105f20acc001802901ba340c045816105361da408580c1060500a6057851d022e054c01480e9014a19c4263822109b6105435f822f0c2a0ac406580ee8153031417340a7805a184a04fc197049d019e005831f12e20ebc0334095813a00ec13b407b8956068c2b0407780a220ba034c02d04f5014e1bd81b2805b000c016805300f601dc03480a7041101ee03481b9005a014c1298257037601dc080805509ee13f42de84ab000607fc203855307f201ec06f833f01ca03ac05d407780a601c627e804880d3014c27e828080a7014c016806902f101ae2928ddc80a700b403484ab07f2100c00681e90372089c001855103b239140668459079a) (q (ReplayFast.packedGroup 6 0x2e8c2778af2800b09242d2800480cf2e7c20280d680bf31b462a83a118b9015e29582610089013e20280da805300a402b804f00c61d5c02e881280af00a403181e9192200a40288057056606e402f8b8480af019c626802901d2015a033c1e9192201440758207040a1d5c5c28c9f012a2f3c4df86b90d8218fc31e80cf018e0bf4192405f993e02541ff86350c0626fc074875680af1d5c48e404f81d200a6028805f0f9a013c64f805700a232840758c4d034e0a0c49e838703b600a407583390aba12ac1fc84030aae21140a78c9d0d2a10e441e405f809e32840758c4d01ba01a402785051941015e5e7805701262fea02bc283009e32840758209097a0ccc34284dd0c2622c446f86c9048e00a2027c4eb193e14ac022404d90c603b4455400589460012025c0510a422102024c4790912136c09d40458a3e00ce0288840802300445d5833301022f7c6568cd3199e32cc02e8525075e010c573826302a2303a016c33300590046019801118d900ce0d6805103ee028c65680870c6a180c6698ccf14aa32ca008ccad006603045ef8cd3096e0044667403f8466113c11f8c80801f056c0af8dc10006055401f800f011a020a01fc0030112015a017c007013a14ac0c180f5095a22c4042803d1bfa14bc2fd80070a5626440018013034600bc07280dd189a315c1cf8c5f088a019a01bc09b009100b6103805e804337f40968543068900660fc810a802307e405f400b880e00440748085008a137400580211162013417188e10d0900460058019005a00fc025400b805a002c00c8405001e01c40ab400b806e0fec00c80ff080e00444a6840501a6035401680971b9e013c0bb80510f9a20bc005806d19be037a027c405010a0f4c14c404d80fe02842f685d30ba200842fd8019041201340278df3003e01e400c807301ba0532039c01900fe015403980fe814314bc010407f81d20a0a038c06900e2141203ec333042d012e03e82830c26082402585ed0ba617442fd807380a220fc01b80e7000603ec11d87cd00fe046c10583fb031201ca03fc769070e0d6c41a8139108901f630980850a5d00fe07a8017007e053425684db0dda184a01fc0a105c603d401f861309b6021402884ad00060e1c0d281c70a0d00fe00b8051095a0b8c07a82ef007e000c30980dd01b213cc323807d00521da403f821c81b3061c1c340cf979e011c648407b896e01ea015c0cf006600ac56340cf853a2e12036c06d019d02a60b380d9015102061998d5e80ff01fc04087cc80db0c5c036879c81e70b34165809081cb014407c406d85a201b203dc1f9093a01ea071ca7f16360eec595407580ea2c1a035c06b0a0901d658183ad16162c0c0748333160e0ebc1cb8a7b00ea2c1206ec06300e3001c03480dd00a21da407180290476209c1b78845106a17bc2c4852b09d61a1441f83e104520d9c2ba85710d463024133807081c7064c3d340dd82f622c46b4817280c7001c03140d7876e0eb45cd406b813a01a603580690666035a038c4530d6501ae0358199066601a4309406b810a01a605a8449066601c4312819900d2263c18b806b0a921eb41e582651cb101ae0358449066600842e2406b80d6039206bc06b0c25033e6348b6b058a3052066cadd0a3e2b7a061c49700ba13c205ec51f00a502de02884ca815b030c666400b81b6002c0324025804a14ba005c00b0241027e00580ac8107002c0e2407d84fe048a03dc4190989015e02b800c80c700b4295405d83d20032024c09f19720e7c6644045844203da020cb0f0082033c58b40098d72192c31f8008808726bc05b404181d22c4c0208b11072e2c3a020c04109b62c3c07583ab16022c5411e80430d5a2bb401e8d611a6e2644003834280870acc69b80fc808329f458983af161d008e36e8e7b04c1007619980dc8017002c03e8043042203d4011801d12ae184a00ec023001601f40218211008204242f485d906e6095c294828108c606e42e5801d020224ac165899c803b00744ea82ff136d008e005807d00860844020810901ae001c0228257004606e400e81f306e6204c400851f00f5008e02e8022808b001c005810900a2035c00e80bd133a098c4f285251055008e1b989d51412147c288400b80160dc40118855008a0d8c066404581c603d44ab83330c2601240794023808a008c18b80e2808b0114041899c808b008c06b801d03e6098c041890312ba018c02289dc8107008c4ab808313bd038e00e81cd01c5008e1998022817b01441b98386804703d400689570c2606e4309800b06e600b405e802281af002c1b8810f140e044448c83a31486215412c89ad01ea27b435080d68223281c00e837100fa042402089ad065e272a02ec01d020224ac4cd899d057e0172087ca0706e200740878685012626b2087c01d06e2043c03e8e3b008201444d686d11395043e3ac800a821301f402185fe820300741318371020224cc4da82bf06762162080c01d06e621fc43082ff125d03ce00583710a4e033206bc3731a8a27b203dc01d0cc2273202fc03900bd00c6018807b0865016602c8cd4819f0eb458940c98d6e1b92062c0990dba0272061c0c307420e6c64f40c3992e0edc65f84051646128401883810cf61adc65f840307ee331465e828518fd015e02180568173000c06140b7893626fa04fc3ad0189) (ReplayFast.packedGroup 5 0xae1a9804c80071dfc001400f801e00ec00b808e801301bc02540078012001c0588c51000e00a46298b6703f20ed4555851f00a206dc0398075015e3122003c00718a2011c014400980520024629800701d200cc2928c50801300ac5f2800d04062efc62884b7001100ae014802b012e0412015c251005e025c01540098012030a035c00700d5025e00380ba80c7067c041854b00c5024e005881280931d8c0524023809203ac011401b8666006a047c33301890136199804c80d70ccc03540038006086a011c3330045023600180f0804f0ccc01340178666005a044c3330339021e1998168810b0ccc0a2408386660c82040c003016501ee19980e080ef000c1204073866613ba038c003067901b6001812a80270ccc0094065866604fa031c3330f59015e1998e34809f0ccc711404b86660262024c3330139011e028852501d2210201cc0e906660144003860e8057012c6294025827a00541598761081100060058000800b341c002863908e60322000c02b155e03ac0128ae10002011a015cac700022a44254802b001a07a40128ae105a206d431a8603062e2b740478048804b009456f8add15a22b1c00080bd1521009607480250a0a03442de8064804b014406688408017001c29540018016081c01c81e900a2000401287a9011e12bc0558cee804b002c1038aaf0372018c07480cd1239002e14180e900ba0092000c057000203ac027400180ae101402b80db0016000404780e911e5015e0058001158e29fc02b806d155e0cac191808115362b740d08ad080db03ac06d4057801a100c0058001040e023a005c00100162abc5638a9106521ab2023cadf157a1694563802b1522341c25482d70c721adc2478ad907ee036a012c52b019a204a000c001008e0bac012404780022b745638aaf00ae020454d84b703ea132435c863f15a2011c17f831b154a0b94447405780a22abc5488ac715ba07ec24d802b036618d430180499c722b42000c00101ea0096006802b152203ac56e8205072a2a6c066807a80032b745638ae1094a2abc0248a9101022a6c0fa81070d721afc35e863f0cfa1adc2068a7f07f600941c0831b0002029a024cac715c20b440fd884f15a10096570884b15b1002e56e80eb00ae2b7a003c0e9000e02dc012400781d2001c00180eb0a2a1e34024852f0bf6068c283836500161a3425680fd00e1009603f80e9000603ac03684ad005e00e410186d700aa009410986f90bf6136c032814d01ba0432036c06d01d203ac2018405026601c617d807680db01fc0f480eb00da014406e857680db03a4003809d01d2001c00580a880370eb428b83ab0036))) (q (ReplayFast.packedGroup 4 0x1c409e80cb0029002e1cb83ad198632bc02484b5003100160098081004d000602e800100fe25640494001800a000402a8b9d012a00a401d8b9f0092002c01780d700de01f403880b515e2032c0124005805207a45ce8b8f096a03ac0608b9f12b22cf406180430d72022c01e860100b10006002800100722562017c04900e6035a002c03900ce00a2000c02917422e7424c8af1081a19ec33c86b70c0600fc00080eb16d100065788ba1081a19e43018b9d09322e7c00085a505b200c4236805d098d000600280010066089c1e38b78800b0244595800100c22bc408e800500810006000805101d200ba01fc2d3114615d426140018002002401940018002060414880e305da0eec2068cb10cf2180c02e89be807b040c01980090092014c056403b81d201aa005c00b008900ce0058032805f002c420402b80160222013c00b11710086005819e802f002c4ef4009802e01a4006803d04a2019405c800904ae00fc03481b90016067c01383510099005e00b800d037200f412b82070016067c0318085187a008462387611a31008661e81dd088a002200bc00d0372005c005819f0056020a00bc02f001a06f40dc825104ae1b2c14480211bfa04b46d9861b022617742ed800b033e005c031840f01e6017c10084be805f002c00681b900f5) (q (ReplayFast.packedGroup 3 0x72000c00d002e089c0018029001200040f486c28007003402a800302ee009c04083cf07a6007c02b85e30baa1774106809e800700140058007002e003402a80270102015c09480870056000c14b84b28017005c004800d00aa00ec01a8023001e096c0368163004e0dfc222855a800b00341d6803b03d2015400282270012002c00980150d862dfc16c8403002100561d583ad0d862e8a009c009044e1b0c00d400b807601540028009090a07a41d58397075a002c00d82930c6a180c00980150032101401b401980aa01bc03e808d009d005652a8b1e80272cbc66880731985002e01d8055000a0024242800b00fa) (ReplayFast.packedGroup 1 0x340008003002e03a413081b90041000e00b805b000203a4001810301de00740de825f09ce01e403b8ce30209000e02a8001005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22640 : (runProg 6 (evenMask 217) (s22640,get4 s22640 0) p22640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h87 h88 h94 h96 h100 h102 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u104 := (R u108 (R u100 (R u68 Z1862 68) 100) 108)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5236 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R Z6512 u94 94),Z998,Z998⟩,⟨(R u106 Z2172 106),(R Z7460 u99 99),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3318⟩,⟨⟨(R u38 Z263 38),(R (R Z5508 u87 87) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1201 24),Z6900,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2530 113),(R Z7710 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3642⟩,⟨⟨Z512,Z6052,Z512,Z512⟩,⟨Z1364,(R Z7107 u94 94),Z1364,Z1364⟩,(R Z2800 u102 102),(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R u79 Z749 79),Z6232,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7247 u94 94),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R Z3097 u44 44),(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5309 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u87 87),(R Z6556 u98 98),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2339,(R Z7584 u94 94),Z2339,Z2339⟩,Z3451⟩,⟨⟨(R Z299 u102 102),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1273,(R Z6935 u94 94),Z1273,Z1273⟩,⟨(R u49 Z2547 49),(R (R Z7752 u98 98) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3756⟩,⟨⟨Z618,Z6098,Z618,Z618⟩,⟨Z1403,(R Z7144 u99 99),Z1403,Z1403⟩,(R u24 Z2875 24),(R (R (R Z4328 u32 32) u87 87) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6308 u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1930 38),(R Z7277 u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3184,(R Z4920 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5370 u32 32) u96 96),Z88,Z88⟩,⟨(R u24 Z1090 24),Z6616,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2368 38),(R Z7639 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3500⟩,⟨⟨(R u24 Z369 24),(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1295,(R Z6990 u94 94),Z1295,Z1295⟩,⟨Z2656,Z7813,Z2656,Z2656⟩,Z3800⟩,⟨⟨Z683,Z6138,Z683,Z683⟩,⟨Z1470,(R Z7185 u116 116),Z1470,Z1470⟩,(R u113 Z2953 113),(R (R Z4534 u32 32) u96 96)⟩,⟨⟨Z905,(R Z6416 u99 99),Z905,Z905⟩,⟨(R u38 Z1948 38),(R Z7336 u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R Z3226 u94 94),(R (R (R Z5011 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5432 u32 32) u87 87) u96 96),Z194,Z194⟩,⟨(R (R Z1128 u88 88) u94 94),Z6668,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2478,(R (R Z7670 u104 104) u116 116),Z2478,Z2478⟩,Z3560⟩,⟨⟨(R u65 Z450 65),Z5867,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1318,(R Z7021 u104 104),Z1318,Z1318⟩,(R u113 Z2739 113),Z3868⟩,⟨⟨(R Z718 u94 94),(R Z6190 u94 94),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1520,Z7223,Z1520,Z1520⟩,(R Z3013 u124 124),Z4765⟩,⟨⟨(R Z965 u87 87),Z6464,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z2045 38),Z7422,(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u127 Z3256 127),Z5137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5254 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6526 u94 94),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u106 Z2181 106),(R (R Z7471 u104 104) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3327⟩,⟨⟨Z275,(R (R Z5537 u32 32) u96 96),Z275,Z275⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z6906 u94 94),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u113 Z2534 113),(R (R Z7716 u94 94) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3680⟩,⟨⟨(R u15 Z519 15),(R Z6060 u94 94),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1371,(R Z7115 u116 116),Z1371,Z1371⟩,(R Z2805 u102 102),(R (R Z4211 u32 32) u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z6250 u94 94),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R Z7254 u98 98) u116 116),Z1871,Z1871⟩,(R u63 Z3128 63),(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5323 u87 87) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1077 24),(R Z6564 u98 98),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2345,(R Z7604 u99 99),Z2345,Z2345⟩,Z3458⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5659 u32 32) u96 96) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1282,(R Z6971 u94 94),Z1282,Z1282⟩,⟨(R u49 Z2551 49),(R (R Z7766 u98 98) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3761⟩,⟨⟨(R u79 Z645 79),Z6106,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1410,(R Z7154 u104 104),Z1410,Z1410⟩,(R (R Z2907 u88 88) u116 116),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6334,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1934 38),(R Z7291 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3197,(R (R Z4950 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5394,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1094,Z6624,Z1094,Z1094⟩,⟨(R u106 Z2393 106),(R (R Z7643 u98 98) u99 99),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3510⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z5743 u32 32) u96 96) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1299,(R Z6997 u98 98),Z1299,Z1299⟩,⟨(R Z2671 u36 36),(R Z7828 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3830⟩,⟨⟨Z691,Z6154,Z691,Z691⟩,⟨(R Z1496 u94 94),(R Z7192 u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2965,(R (R Z4542 u32 32) u96 96)⟩,⟨⟨Z914,Z6436,Z914,Z914⟩,⟨Z2001,(R (R Z7346 u94 94) u104 104),Z2001,Z2001⟩,(R u63 Z3232 63),Z5068⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5453 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1135 24),Z6696,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u49 Z2511 49),Z7684,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3579⟩,⟨⟨Z470,(R (R Z5871 u112 112) u124 124),Z470,Z470⟩,⟨Z1328,Z7040,Z1328,Z1328⟩,Z2750,Z3878⟩,⟨⟨(R Z723 u94 94),(R Z6198 u99 99),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1553,(R Z7231 u104 104),Z1553,Z1553⟩,(R u63 Z3037 63),(R (R Z4788 u32 32) u96 96)⟩,⟨⟨Z970,Z6478,Z970,Z970⟩,⟨Z2096,Z7426,Z2096,Z2096⟩,(R u127 Z3261 127),(R (R Z5145 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1045,(R (R Z6534 u98 98) u99 99),Z1045,Z1045⟩,⟨(R Z2214 u44 44),(R Z7567 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3412⟩,⟨⟨Z285,(R (R Z5541 u32 32) u96 96),Z285,Z285⟩,⟨Z1259,(R Z6910 u104 104),Z1259,Z1259⟩,⟨(R u113 Z2538 113),(R (R (R Z7734 u98 98) u99 99) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3703⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6072,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1390,(R Z7120 u94 94),Z1390,Z1390⟩,(R u127 Z2834 127),(R (R Z4270 u32 32) u96 96)⟩,⟨⟨(R u15 Z762 15),Z6270,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R Z7265 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3153 127),(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,(R Z6580 u99 99),Z1081,Z1081⟩,⟨Z2351,(R Z7617 u104 104),Z2351,Z2351⟩,Z3467⟩,⟨⟨(R u15 Z320 15),Z5701,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z6978,Z1287,Z1287⟩,⟨Z2594,(R (R Z7780 u99 99) u104 104),Z2594,Z2594⟩,Z3765⟩,⟨⟨(R u79 Z656 79),Z6120,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z7171 u116 116),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z4472 u32 32) u96 96)⟩,⟨⟨Z886,Z6344,Z886,Z886⟩,⟨(R u38 Z1938 38),Z7303,(R u38 Z1938 38),(R u38 Z1938 38)⟩,Z3201,(R (R (R Z4980 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5411,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R Z6638 u104 104),Z1108,Z1108⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7649 u98 98) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3525⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1303,(R (R Z7002 u99 99) u104 104),Z1303,Z1303⟩,⟨(R u49 Z2706 49),(R Z7849 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3848⟩,⟨⟨Z696,Z6164,Z696,Z696⟩,⟨Z1506,Z7198,Z1506,Z1506⟩,(R Z2991 u42 42),(R (R Z4550 u32 32) u96 96)⟩,⟨⟨Z934,Z6446,Z934,Z934⟩,⟨(R Z2027 u104 104),(R (R Z7359 u98 98) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3248 127),(R Z5084 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5460 u32 32) u87 87) u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1185 24),(R Z6704 u116 116),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u49 Z2517 49),(R (R (R Z7690 u94 94) u98 98) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3602⟩,⟨⟨Z491,(R Z5926 u104 104),Z491,Z491⟩,⟨(R Z1335 u94 94),(R Z7046 u104 104),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2775,Z3882⟩,⟨⟨(R u15 Z741 15),(R Z6206 u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7237,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3075,(R (R (R Z4802 u32 32) u87 87) u96 96)⟩,⟨⟨(R u24 Z975 24),Z6488,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u106 Z2116 106),(R Z7436 u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3266 63),Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5288 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1058,(R (R Z6542 u98 98) u104 104),Z1058,Z1058⟩,⟨Z2326,Z7577,Z2326,Z2326⟩,Z3432⟩,⟨⟨(R Z295 u102 102),(R (R Z5600 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1265,(R Z6921 u94 94),Z1265,Z1265⟩,⟨(R u49 Z2543 49),(R Z7746 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3719⟩,⟨⟨(R Z588 u44 44),(R Z6090 u116 116),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1396,(R Z7127 u94 94),Z1396,Z1396⟩,(R u127 Z2849 127),(R Z4298 u112 112)⟩,⟨⟨(R u79 Z786 79),Z6290,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1926 38),(R Z7272 u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u127 Z3164 127),(R Z4898 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5365 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1085,(R Z6596 u99 99),Z1085,Z1085⟩,⟨Z2358,(R (R Z7633 u94 94) u98 98),Z2358,Z2358⟩,Z3493⟩,⟨⟨(R u79 Z341 79),(R (R Z5729 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,(R (R Z6983 u94 94) u99 99),Z1291,Z1291⟩,⟨(R u49 Z2610 49),(R Z7801 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3793⟩,⟨⟨(R u79 Z660 79),(R Z6128 u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,(R Z7178 u98 98),Z1447,Z1447⟩,(R u49 Z2932 49),Z4502⟩,⟨⟨Z901,(R Z6408 u94 94),Z901,Z901⟩,⟨(R u38 Z1942 38),Z7328,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3214,(R (R (R Z5007 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),(R Z5419 u87 87),(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z6646 u104 104),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7663,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3547⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5752 u32 32) u96 96) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R Z7016 u104 104),Z1307,Z1307⟩,(R u113 Z2731 113),Z3860⟩,⟨⟨Z706,Z6174,Z706,Z706⟩,⟨Z1510,Z7215,Z1510,Z1510⟩,(R u106 Z3008 106),(R Z4738 u76 76)⟩,⟨⟨Z951,(R Z6454 u98 98),Z951,Z951⟩,⟨(R u38 Z2034 38),(R Z7374 u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3252 127),(R (R Z5100 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5484 u87 87) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1192 24),Z6884,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2526 113),(R (R Z7703 u94 94) u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3633⟩,⟨⟨(R u106 Z503 106),Z6038,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1339 u94 94),Z7081,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2790,(R (R (R Z4077 u32 32) u76 76) u96 96)⟩,⟨⟨(R u79 Z745 79),(R Z6222 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7241 u94 94) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3093,(R Z4822 u112 112)⟩,⟨⟨(R u24 Z983 24),(R (R Z6496 u94 94) u98 98),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7443 u94 94),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3272 63),Z5222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5243 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z6518 u94 94),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z7461 u104 104),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3320⟩,⟨⟨(R u38 Z265 38),(R (R Z5510 u32 32) u96 96),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R (R u24 Z1203 24) u32 32),Z6901,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R u113 Z2531 113),(R Z7711 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3649⟩,⟨⟨(R u15 Z513 15),Z6054,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1366,(R Z7108 u98 98),Z1366,Z1366⟩,(R Z2802 u102 102),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨(R u79 Z750 79),Z6234,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R Z7249 u98 98),Z1783,Z1783⟩,Z3124,Z4846⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5312 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R (R Z6558 u98 98) u116 116),Z1074,Z1074⟩,⟨Z2342,(R Z7587 u94 94),Z2342,Z2342⟩,Z3452⟩,⟨⟨Z300,(R (R Z5607 u32 32) u96 96),Z300,Z300⟩,⟨Z1274,Z6944,Z1274,Z1274⟩,⟨(R u49 Z2548 49),(R (R Z7753 u98 98) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3758⟩,⟨⟨(R u15 Z621 15),Z6100,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1404,(R Z7149 u116 116),Z1404,Z1404⟩,(R u24 Z2877 24),(R (R Z4378 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6310 u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1931 38),Z7288,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3194,(R (R (R Z4926 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5371 u32 32) u96 96) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1091 24),(R Z6618 u116 116),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u106 Z2380 106),(R (R Z7640 u94 94) u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3501⟩,⟨⟨(R Z375 u4 4),(R (R (R Z5740 u32 32) u96 96) u107 107),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1296,(R Z6991 u94 94),Z1296,Z1296⟩,⟨(R Z2668 u36 36),(R Z7815 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3813⟩,⟨⟨Z688,Z6140,Z688,Z688⟩,⟨Z1471,Z7186,Z1471,Z1471⟩,(R u113 Z2956 113),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨Z908,(R Z6424 u104 104),Z908,Z908⟩,⟨Z1977,(R Z7340 u116 116),Z1977,Z1977⟩,(R Z3227 u94 94),(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5443 u32 32) u87 87) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),Z6670,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2479 u44 44),(R Z7671 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3572⟩,⟨⟨(R u65 Z452 65),(R Z5868 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1322,Z7032,Z1322,Z1322⟩,(R u113 Z2743 113),Z3873⟩,⟨⟨(R Z720 u94 94),(R Z6192 u94 94),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1521 u32 32),Z7226,(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u63 Z3019 63),(R Z4766 u124 124)⟩,⟨⟨(R Z966 u87 87),(R Z6465 u104 104),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z2046 38),(R Z7423 u94 94),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3257 127),(R (R Z5140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5260 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z6528 u94 94),Z1023,Z1023⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7472 u104 104),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3328⟩,⟨⟨Z276,(R (R (R Z5538 u32 32) u96 96) u112 112),Z276,Z276⟩,⟨Z1235,(R Z6907 u98 98),Z1235,Z1235⟩,⟨(R u113 Z2535 113),(R (R Z7717 u94 94) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3682⟩,⟨⟨(R u15 Z531 15),(R Z6062 u98 98),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,Z7116,Z1381,Z1381⟩,Z2806,(R (R Z4212 u32 32) u96 96)⟩,⟨⟨(R u79 Z757 79),(R Z6254 u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1873 38),(R Z7255 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u63 Z3140 63),(R (R (R Z4855 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5324 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1078 24),(R Z6566 u98 98),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2347,Z7611,Z2347,Z2347⟩,Z3460⟩,⟨⟨(R u15 Z315 15),(R (R Z5660 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1283,(R Z6972 u98 98),Z1283,Z1283⟩,⟨(R u113 Z2572 113),(R (R Z7767 u98 98) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3762⟩,⟨⟨(R u79 Z646 79),Z6110,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1414,(R Z7156 u104 104),Z1414,Z1414⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z4469 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6336,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1935 38),Z7292,(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3198,(R (R (R (R Z4955 u32 32) u76 76) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5405 u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1095,Z6626,Z1095,Z1095⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7644 u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3517⟩,⟨⟨Z406,(R (R (R Z5745 u32 32) u96 96) u124 124),Z406,Z406⟩,⟨Z1300,(R (R Z6998 u98 98) u116 116),Z1300,Z1300⟩,⟨(R Z2672 u36 36),(R Z7829 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3842⟩,⟨⟨Z693,Z6156,Z693,Z693⟩,⟨(R Z1497 u94 94),(R Z7193 u99 99),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2978,(R (R Z4544 u32 32) u96 96)⟩,⟨⟨Z915,(R Z6438 u116 116),Z915,Z915⟩,⟨Z2002,(R Z7349 u94 94),Z2002,Z2002⟩,(R u63 Z3233 63),(R Z5069 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5456 u32 32) u87 87) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1136 24),Z6698,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u49 Z2514 49),(R Z7685 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩,⟨⟨Z471,(R Z5872 u124 124),Z471,Z471⟩,⟨Z1329,Z7041,Z1329,Z1329⟩,Z2753,Z3879⟩,⟨⟨(R u15 Z726 15),(R Z6200 u99 99),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7234,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3057 127),Z4791⟩,⟨⟨(R u24 Z971 24),Z6480,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2107 u42 42),(R Z7427 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3263 127),(R (R (R Z5146 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5265 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z6536 u98 98) u99 99),Z1046,Z1046⟩,⟨Z2295,(R Z7571 u104 104),Z2295,Z2295⟩,Z3417⟩,⟨⟨Z287,(R Z5562 u112 112),Z287,Z287⟩,⟨Z1260,(R Z6914 u116 116),Z1260,Z1260⟩,⟨(R u113 Z2540 113),(R (R Z7741 u98 98) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3704⟩,⟨⟨Z568,Z6078,Z568,Z568⟩,⟨Z1392,(R (R Z7121 u94 94) u104 104),Z1392,Z1392⟩,(R u127 Z2837 127),(R (R Z4272 u32 32) u96 96)⟩,⟨⟨(R u15 Z763 15),Z6278,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),Z7268,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3154 127),(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5341 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z6588 u99 99),Z1082,Z1082⟩,⟨Z2352,Z7629,Z2352,Z2352⟩,Z3488⟩,⟨⟨(R u79 Z328 79),(R Z5704 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R Z6979 u116 116),Z1288,Z1288⟩,⟨(R u49 Z2596 49),(R Z7796 u99 99),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3767⟩,⟨⟨(R u79 Z657 79),Z6122,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1444 u76 76) u124 124),Z7172,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,Z2912,Z4482⟩,⟨⟨Z887,Z6346,Z887,Z887⟩,⟨(R u38 Z1939 38),(R Z7304 u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z3203,(R (R (R Z4991 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),(R Z5414 u112 112),(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨Z1109,(R Z6640 u104 104),Z1109,Z1109⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7650 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3528⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R Z7009 u104 104),Z1304,Z1304⟩,⟨(R u49 Z2707 49),(R Z7852 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3849⟩,⟨⟨Z697,Z6166,Z697,Z697⟩,⟨Z1507,(R Z7199 u116 116),Z1507,Z1507⟩,(R u106 Z2997 106),(R (R Z4551 u32 32) u96 96)⟩,⟨⟨Z935,Z6448,Z935,Z935⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z7360 u98 98),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R u127 Z3249 127),Z5087⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5461 u32 32) u87 87) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1186 24),(R Z6706 u116 116),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u49 Z2518 49),(R (R Z7693 u94 94) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨(R u106 Z492 106),Z6030,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1336 u94 94),Z7051,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2781,Z3885⟩,⟨⟨(R u79 Z742 79),Z6210,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7238 u94 94) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3080,Z4813⟩,⟨⟨(R u24 Z977 24),Z6490,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u106 Z2119 106),(R (R Z7437 u94 94) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3267 63),(R (R Z5197 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5289,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1069,(R (R Z6544 u98 98) u104 104),Z1069,Z1069⟩,⟨Z2329,(R (R Z7578 u94 94) u98 98),Z2329,Z2329⟩,Z3433⟩,⟨⟨(R Z296 u102 102),(R (R Z5603 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1267,(R Z6925 u104 104),Z1267,Z1267⟩,⟨(R u49 Z2544 49),(R (R Z7748 u98 98) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3724⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z6092 u116 116),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1397,(R (R Z7130 u98 98) u104 104),Z1397,Z1397⟩,(R Z2855 u87 87),Z4302⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6298,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1927 38),(R Z7274 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3165 127),(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5367 u32 32) u96 96) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1087 24),(R Z6598 u99 99),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2362 38),(R (R Z7634 u94 94) u99 99),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3495⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5730 u32 32) u96 96) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,(R Z6984 u94 94),Z1292,Z1292⟩,⟨(R u113 Z2633 113),(R Z7802 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3794⟩,⟨⟨Z669,(R Z6130 u98 98),Z669,Z669⟩,⟨Z1452,Z7180,Z1452,Z1452⟩,(R u113 Z2940 113),(R (R Z4522 u32 32) u96 96)⟩,⟨⟨Z902,(R Z6410 u98 98),Z902,Z902⟩,⟨(R u38 Z1943 38),Z7331,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3217,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),(R (R (R Z5420 u32 32) u87 87) u96 96),(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6652 u104 104),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2475 u44 44),Z7665,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3551⟩,⟨⟨(R u65 Z446 65),(R (R Z5824 u107 107) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1308,(R Z7018 u104 104),Z1308,Z1308⟩,(R u113 Z2732 113),Z3861⟩,⟨⟨Z708,Z6182,Z708,Z708⟩,⟨Z1517,(R Z7216 u94 94),Z1517,Z1517⟩,Z3009,(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨Z952,(R Z6456 u98 98),Z952,Z952⟩,⟨Z2038,Z7375,Z2038,Z2038⟩,(R u127 Z3253 127),(R (R Z5104 u32 32) u96 96)⟩⟩,⟨⟨⟨Z244,(R (R Z5486 u87 87) u124 124),Z244,Z244⟩,⟨(R u24 Z1194 24),Z6889,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u113 Z2527 113),(R (R Z7705 u94 94) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3637⟩,⟨⟨(R u106 Z504 106),Z6042,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1340 u94 94),(R Z7096 u94 94),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2792,(R (R (R Z4078 u32 32) u76 76) u96 96)⟩,⟨⟨(R u79 Z746 79),Z6226,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7244 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3094 u44 44),Z4823⟩,⟨⟨Z985,(R (R Z6500 u94 94) u99 99),Z985,Z985⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z7446 u98 98) u104 104),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u127 Z3292 127),(R (R Z5224 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5247 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R Z6520 u94 94),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7466,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3324⟩,⟨⟨(R u38 Z267 38),(R (R Z5521 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R u24 Z1204 24) u32 32),Z6902,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R u113 Z2532 113),(R (R Z7714 u94 94) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3651⟩,⟨⟨(R u15 Z517 15),Z6056,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1369,Z7110,Z1369,Z1369⟩,(R Z2803 u102 102),(R (R Z4209 u32 32) u96 96)⟩,⟨⟨(R u79 Z751 79),Z6242,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R (R Z7250 u98 98) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3125 63),(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5315 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u87 87),(R (R Z6560 u98 98) u116 116),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2343,(R (R Z7590 u98 98) u104 104),Z2343,Z2343⟩,Z3454⟩,⟨⟨(R u15 Z308 15),(R (R Z5655 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,(R Z6964 u104 104),Z1277,Z1277⟩,⟨(R u49 Z2549 49),(R Z7758 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3759⟩,⟨⟨(R u15 Z622 15),Z6102,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1408,Z7151,Z1408,Z1408⟩,(R u24 Z2878 24),(R (R Z4380 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6312 u98 98),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1932 38),Z7289,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3195,(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5372 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1092 24),(R Z6620 u116 116),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u106 Z2381 106),(R Z7641 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3505⟩,⟨⟨(R u68 Z380 68),(R (R (R (R Z5741 u32 32) u96 96) u107 107) u124 124),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1297,(R Z6993 u98 98),Z1297,Z1297⟩,⟨Z2669,(R Z7816 u116 116),Z2669,Z2669⟩,Z3823⟩,⟨⟨Z689,(R Z6144 u104 104),Z689,Z689⟩,⟨(R Z1494 u94 94),Z7190,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2958 113),(R (R (R Z4538 u32 32) u96 96) u112 112)⟩,⟨⟨Z911,Z6426,Z911,Z911⟩,⟨Z1978,(R (R Z7343 u94 94) u98 98),Z1978,Z1978⟩,(R Z3228 u94 94),Z5059⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5451 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1132 24),(R Z6690 u116 116),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u49 Z2509 49),(R Z7672 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3575⟩,⟨⟨Z455,(R (R Z5869 u112 112) u124 124),Z455,Z455⟩,⟨Z1323,(R Z7034 u116 116),Z1323,Z1323⟩,(R u113 Z2744 113),Z3874⟩,⟨⟨(R Z721 u94 94),(R Z6194 u98 98),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1522 u32 32),(R Z7227 u94 94),(R Z1522 u32 32),(R Z1522 u32 32)⟩,(R u63 Z3024 63),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨Z967,(R Z6466 u104 104),Z967,Z967⟩,⟨Z2050,(R Z7424 u98 98),Z2050,Z2050⟩,(R u127 Z3258 127),(R (R (R Z5142 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5262 u32 32) u96 96) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z6530 u94 94),Z1025,Z1025⟩,⟨Z2204,Z7484,Z2204,Z2204⟩,Z3378⟩,⟨⟨Z281,(R (R Z5539 u32 32) u96 96),Z281,Z281⟩,⟨Z1236,(R Z6908 u99 99),Z1236,Z1236⟩,⟨(R u113 Z2536 113),(R Z7728 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3684⟩,⟨⟨(R u79 Z550 79),(R Z6064 u98 98),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,Z7117,Z1388,Z1388⟩,(R u63 Z2815 63),(R Z4254 u87 87)⟩,⟨⟨(R u15 Z759 15),(R Z6260 u99 99),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),(R Z7256 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3151 127),(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5326 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1079 24),(R Z6568 u98 98),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2348,(R Z7614 u104 104),Z2348,Z2348⟩,Z3464⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5661 u32 32) u96 96) u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1285,Z6974,Z1285,Z1285⟩,⟨(R u113 Z2574 113),(R Z7768 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3763⟩,⟨⟨(R u79 Z647 79),Z6112,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1422,(R Z7157 u104 104),Z1422,Z1422⟩,(R (R Z2909 u88 88) u104 104),(R (R Z4470 u32 32) u96 96)⟩,⟨⟨Z864,(R Z6338 u116 116),Z864,Z864⟩,⟨(R u38 Z1936 38),Z7295,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3199,(R (R (R Z4964 u76 76) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5408 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,Z6628,Z1096,Z1096⟩,⟨Z2401,(R (R Z7645 u98 98) u104 104),Z2401,Z2401⟩,Z3519⟩,⟨⟨(R u1 Z414 1),(R (R Z5746 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R Z6999 u98 98),Z1301,Z1301⟩,⟨(R Z2673 u36 36),(R (R Z7830 u104 104) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3843⟩,⟨⟨Z694,(R Z6158 u116 116),Z694,Z694⟩,⟨Z1499,Z7194,Z1499,Z1499⟩,(R Z2989 u42 42),(R (R (R Z4546 u32 32) u96 96) u124 124)⟩,⟨⟨Z917,Z6442,Z917,Z917⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z7352 u94 94),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u63 Z3237 63),(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5458 u32 32) u87 87) u96 96) u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z6700,Z1155,Z1155⟩,⟨(R u49 Z2515 49),Z7687,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3595⟩,⟨⟨(R Z483 u42 42),Z5891,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1330,(R Z7042 u94 94),Z1330,Z1330⟩,(R u38 Z2767 38),Z3880⟩,⟨⟨(R u15 Z727 15),Z6202,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7235 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3062 127),(R Z4795 u112 112)⟩,⟨⟨Z972,(R Z6482 u116 116),Z972,Z972⟩,⟨(R Z2108 u42 42),(R (R Z7434 u94 94) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3264,(R (R Z5147 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5266 u32 32) u96 96) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1048,(R Z6538 u98 98),Z1048,Z1048⟩,⟨Z2300,Z7574,Z2300,Z2300⟩,Z3418⟩,⟨⟨Z290,(R Z5581 u112 112),Z290,Z290⟩,⟨Z1262,Z6915,Z1262,Z1262⟩,⟨Z2541,(R Z7744 u98 98),Z2541,Z2541⟩,Z3706⟩,⟨⟨Z577,Z6086,Z577,Z577⟩,⟨Z1393,(R Z7124 u94 94),Z1393,Z1393⟩,(R u127 Z2840 127),Z4282⟩,⟨⟨(R u15 Z765 15),(R Z6282 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R Z7269 u116 116),Z1923,Z1923⟩,(R u127 Z3162 127),Z4880⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5352 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1083,(R (R Z6590 u99 99) u116 116),Z1083,Z1083⟩,⟨(R u38 Z2356 38),(R Z7631 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3489⟩,⟨⟨(R u79 Z331 79),(R Z5707 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,Z6980,Z1289,Z1289⟩,⟨(R u49 Z2597 49),(R Z7799 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3773⟩,⟨⟨(R u79 Z658 79),Z6124,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z7176,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,(R u49 Z2920 49),Z4494⟩,⟨⟨Z888,Z6402,Z888,Z888⟩,⟨(R u38 Z1940 38),Z7305,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3208,(R (R (R Z5004 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z5416,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨Z1112,(R (R Z6642 u104 104) u116 116),Z1112,Z1112⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7651 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3536⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5750 u32 32) u96 96) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z7012,Z1305,Z1305⟩,(R u49 Z2719 49),Z3854⟩,⟨⟨Z702,Z6168,Z702,Z702⟩,⟨Z1508,Z7200,Z1508,Z1508⟩,Z2998,(R (R Z4552 u32 32) u96 96)⟩,⟨⟨Z940,(R Z6450 u94 94),Z940,Z940⟩,⟨(R u38 Z2032 38),(R (R Z7363 u99 99) u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z3250 127),(R Z5090 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z5462 u32 32) u87 87) u96 96) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1188 24),Z6710,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u49 Z2524 49),(R (R Z7695 u94 94) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u106 Z495 106),Z6032,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1337 u94 94),Z7052,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2783,(R (R Z4006 u32 32) u96 96)⟩,⟨⟨(R u79 Z743 79),Z6218,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7239 u94 94) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3086,(R (R Z4815 u32 32) u96 96)⟩,⟨⟨Z979,Z6492,Z979,Z979⟩,⟨(R Z2135 u107 107),(R (R Z7441 u94 94) u116 116),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u63 Z3269 63),(R Z5210 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5307 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u87 87),(R Z6546 u98 98),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2330,(R Z7580 u94 94),Z2330,Z2330⟩,Z3434⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5604 u32 32) u96 96) u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1268,(R Z6929 u116 116),Z1268,Z1268⟩,⟨(R u49 Z2545 49),(R (R Z7750 u98 98) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3733⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z6094,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1398,(R Z7136 u98 98),Z1398,Z1398⟩,Z2859,Z4303⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6302,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1928 38),(R (R Z7275 u104 104) u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3166 127),(R Z4901 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5368 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1088 24),(R Z6600 u99 99),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z2363 38),(R Z7635 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3496⟩,⟨⟨(R Z349 u87 87),(R (R Z5731 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1293,(R (R Z6985 u94 94) u104 104),Z1293,Z1293⟩,⟨(R u113 Z2635 113),(R Z7805 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3797⟩,⟨⟨Z671,(R Z6132 u98 98),Z671,Z671⟩,⟨Z1453,(R Z7181 u104 104),Z1453,Z1453⟩,(R u113 Z2943 113),(R (R Z4524 u32 32) u96 96)⟩,⟨⟨Z903,(R Z6412 u98 98),Z903,Z903⟩,⟨(R u38 Z1944 38),(R Z7332 u94 94),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3220,(R (R (R Z5009 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R Z5430 u87 87),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨(R Z1125 u88 88),Z6658,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2476 u44 44),Z7666,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3553⟩,⟨⟨(R u65 Z447 65),(R Z5832 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,(R (R Z7019 u104 104) u116 116),Z1316,Z1316⟩,(R u113 Z2733 113),Z3863⟩,⟨⟨Z712,Z6186,Z712,Z712⟩,⟨Z1518,(R Z7217 u98 98),Z1518,Z1518⟩,(R u106 Z3010 106),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z963,(R Z6458 u99 99),Z963,Z963⟩,⟨Z2039,(R (R Z7380 u104 104) u116 116),Z2039,Z2039⟩,(R u127 Z3254 127),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5504 u87 87) u112 112) u124 124),Z247,Z247⟩,⟨(R u24 Z1195 24),(R Z6890 u94 94),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u113 Z2528 113),(R Z7708 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3639⟩,⟨⟨(R u106 Z505 106),Z6044,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1341,(R Z7100 u104 104),Z1341,Z1341⟩,Z2794,(R (R (R Z4079 u32 32) u76 76) u96 96)⟩,⟨⟨(R u79 Z747 79),Z6228,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7245 u94 94) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3095 u44 44),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u24 Z988 24),(R Z6504 u94 94),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u106 Z2168 106),(R Z7451 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z5231 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5250,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1010 68),(R (R Z6522 u94 94) u116 116),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7470 u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3325⟩,⟨⟨Z268,(R (R Z5534 u32 32) u96 96),Z268,Z268⟩,⟨(R u24 Z1205 24),Z6905,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u113 Z2533 113),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3672⟩,⟨⟨(R u15 Z518 15),(R Z6058 u94 94),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1370,(R Z7111 u104 104),Z1370,Z1370⟩,(R Z2804 u102 102),(R (R Z4210 u32 32) u96 96)⟩,⟨⟨(R u79 Z753 79),Z6246,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R Z7253 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3127 63),(R (R (R Z4853 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5316 u32 32) u87 87) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z6562 u98 98),Z1076,Z1076⟩,⟨Z2344,(R Z7596 u98 98),Z2344,Z2344⟩,Z3456⟩,⟨⟨(R u15 Z309 15),(R (R Z5658 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,Z6970,Z1280,Z1280⟩,⟨(R u49 Z2550 49),(R Z7764 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3760⟩,⟨⟨(R u15 Z634 15),Z6104,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1409,(R Z7152 u104 104),Z1409,Z1409⟩,Z2880,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6326,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),(R Z7290 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3196,(R (R (R Z4941 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5393 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z6622,Z1093,Z1093⟩,⟨Z2384,(R Z7642 u94 94),Z2384,Z2384⟩,Z3506⟩,⟨⟨(R u68 Z390 68),(R (R (R Z5742 u32 32) u96 96) u107 107),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1298,(R (R Z6994 u98 98) u104 104),Z1298,Z1298⟩,⟨(R Z2670 u36 36),(R Z7821 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3829⟩,⟨⟨Z690,Z6148,Z690,Z690⟩,⟨(R Z1495 u94 94),(R Z7191 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2961,(R (R (R Z4540 u32 32) u96 96) u112 112)⟩,⟨⟨Z913,Z6434,Z913,Z913⟩,⟨Z1990,(R Z7345 u94 94),Z1990,Z1990⟩,(R Z3229 u94 94),(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5452 u87 87) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1133 24),Z6694,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u49 Z2510 49),Z7683,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3578⟩,⟨⟨Z459,(R Z5870 u112 112),Z459,Z459⟩,⟨Z1324,Z7036,Z1324,Z1324⟩,(R u113 Z2745 113),Z3875⟩,⟨⟨(R Z722 u94 94),(R Z6196 u98 98),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1526 u32 32),(R Z7228 u98 98),(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R u63 Z3025 63),Z4776⟩,⟨⟨(R Z969 u87 87),Z6470,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,(R Z7425 u99 99),Z2083,Z2083⟩,(R u127 Z3260 127),(R (R (R Z5144 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5263 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,(R Z6532 u94 94),Z1044,Z1044⟩,⟨(R Z2212 u44 44),Z7488,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3395⟩,⟨⟨Z284,(R (R (R Z5540 u32 32) u96 96) u124 124),Z284,Z284⟩,⟨Z1248,Z6909,Z1248,Z1248⟩,⟨(R u113 Z2537 113),(R Z7729 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3697⟩,⟨⟨(R u79 Z555 79),Z6070,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R (R Z7118 u94 94) u98 98),Z1389,Z1389⟩,(R u63 Z2826 63),Z4266⟩,⟨⟨(R u15 Z760 15),Z6262,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R (R Z7258 u99 99) u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3152 127),(R (R (R Z4857 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5329 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1080 24),(R (R Z6576 u99 99) u104 104),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z2350 38),(R Z7616 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3465⟩,⟨⟨(R u15 Z318 15),(R (R Z5662 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1286,(R Z6975 u104 104),Z1286,Z1286⟩,⟨(R u113 Z2576 113),(R Z7774 u99 99),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3764⟩,⟨⟨(R u79 Z648 79),Z6118,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7170 u116 116),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z4471 u32 32) u96 96)⟩,⟨⟨Z885,Z6342,Z885,Z885⟩,⟨(R u38 Z1937 38),(R Z7296 u94 94),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3200,(R (R (R Z4968 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5409,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,(R Z6632 u104 104),Z1101,Z1101⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7648 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3521⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1302,(R Z7000 u98 98),Z1302,Z1302⟩,⟨Z2700,(R Z7832 u104 104),Z2700,Z2700⟩,Z3847⟩,⟨⟨Z695,Z6162,Z695,Z695⟩,⟨Z1505,(R Z7195 u104 104),Z1505,Z1505⟩,(R Z2990 u42 42),(R (R (R Z4548 u32 32) u96 96) u124 124)⟩,⟨⟨Z922,Z6444,Z922,Z922⟩,⟨(R (R Z2025 u99 99) u104 104),(R (R Z7355 u98 98) u104 104),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u63 Z3247 63),Z5083⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5459 u32 32) u87 87) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1183 24),(R Z6702 u116 116),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u49 Z2516 49),(R (R Z7689 u94 94) u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3596⟩,⟨⟨(R Z484 u42 42),(R Z5918 u99 99),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1334,(R Z7043 u98 98),Z1334,Z1334⟩,(R u38 Z2773 38),Z3881⟩,⟨⟨(R u15 Z731 15),Z6204,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7236,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3073,(R Z4799 u87 87)⟩,⟨⟨Z974,Z6486,Z974,Z974⟩,⟨(R u106 Z2115 106),(R (R Z7435 u94 94) u99 99),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3265 63),Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5267 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,(R Z6540 u98 98),Z1057,Z1057⟩,⟨Z2319,(R Z7575 u116 116),Z2319,Z2319⟩,Z3420⟩,⟨⟨Z294,(R (R Z5587 u32 32) u96 96),Z294,Z294⟩,⟨Z1264,Z6916,Z1264,Z1264⟩,⟨(R u49 Z2542 49),(R (R Z7745 u98 98) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3716⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z6088,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1394,(R Z7126 u94 94),Z1394,Z1394⟩,(R u127 Z2846 127),Z4294⟩,⟨⟨(R u15 Z767 15),Z6286,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1925 38),Z7270,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u127 Z3163 127),Z4895⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5358,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1084,(R Z6594 u99 99),Z1084,Z1084⟩,⟨(R u38 Z2357 38),Z7632,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3491⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5728 u32 32) u96 96) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1290,(R (R Z6982 u94 94) u98 98),Z1290,Z1290⟩,⟨(R u49 Z2598 49),(R (R Z7800 u104 104) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3774⟩,⟨⟨(R u79 Z659 79),(R Z6126 u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z7177 u94 94),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,(R u49 Z2921 49),(R Z4498 u112 112)⟩,⟨⟨Z889,(R Z6406 u94 94),Z889,Z889⟩,⟨(R u38 Z1941 38),Z7306,(R u38 Z1941 38),(R u38 Z1941 38)⟩,Z3211,(R (R (R (R Z5006 u32 32) u76 76) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z5418 u87 87),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1121,(R (R Z6644 u104 104) u116 116),Z1121,Z1121⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7660 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3545⟩,⟨⟨(R u65 Z440 65),(R (R Z5751 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,Z7014,Z1306,Z1306⟩,(R u113 Z2727 113),Z3858⟩,⟨⟨Z704,Z6170,Z704,Z704⟩,⟨Z1509,Z7201,Z1509,Z1509⟩,(R u106 Z3001 106),(R Z4737 u76 76)⟩,⟨⟨Z941,(R Z6452 u94 94),Z941,Z941⟩,⟨(R u38 Z2033 38),Z7373,(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3251 127),(R (R (R Z5091 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5463 u32 32) u87 87) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1189 24),Z6712,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2525 113),(R (R Z7696 u94 94) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3632⟩,⟨⟨Z502,Z6034,Z502,Z502⟩,⟨Z1338,Z7067,Z1338,Z1338⟩,Z2788,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u79 Z744 79),Z6220,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7240 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3092 u44 44),Z4818⟩,⟨⟨(R u24 Z981 24),(R (R Z6494 u94 94) u98 98),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z7442 u94 94),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u63 Z3270 63),(R (R (R Z5211 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5308 u112 112) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u87 87),(R Z6554 u98 98),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2338,(R (R Z7581 u94 94) u104 104),Z2338,Z2338⟩,Z3437⟩,⟨⟨(R Z298 u102 102),(R (R Z5605 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1271,Z6934,Z1271,Z1271⟩,⟨(R u49 Z2546 49),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3735⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z6096,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1402,(R Z7143 u99 99),Z1402,Z1402⟩,(R u24 Z2872 24),(R (R (R Z4326 u32 32) u87 87) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6306 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1929 38),(R Z7276 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3177,(R (R (R Z4910 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5369 u32 32) u96 96) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1089 24),(R Z6604 u104 104),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2364,(R (R Z7636 u94 94) u104 104),Z2364,Z2364⟩,Z3498⟩,⟨⟨Z353,(R (R (R Z5738 u32 32) u96 96) u107 107),Z353,Z353⟩,⟨Z1294,(R (R Z6989 u94 94) u116 116),Z1294,Z1294⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7812 u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3799⟩,⟨⟨Z677,(R Z6136 u99 99),Z677,Z677⟩,⟨Z1469,Z7184,Z1469,Z1469⟩,(R u113 Z2947 113),(R (R (R Z4532 u32 32) u96 96) u107 107)⟩,⟨⟨Z904,(R Z6414 u99 99),Z904,Z904⟩,⟨(R u38 Z1945 38),(R Z7333 u98 98),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R Z3225 u94 94),(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z5431 u87 87),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6660,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2477 u44 44),(R Z7669 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3557⟩,⟨⟨(R u65 Z449 65),(R Z5837 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,(R Z7020 u104 104),Z1317,Z1317⟩,(R u113 Z2738 113),Z3866⟩,⟨⟨Z715,Z6188,Z715,Z715⟩,⟨Z1519,(R Z7220 u104 104),Z1519,Z1519⟩,(R u106 Z3011 106),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R Z964 u87 87),(R Z6460 u99 99),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z2044 38),Z7397,(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 Z3255 127),(R (R Z5127 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5507 u87 87),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1198 24),(R Z6894 u104 104),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u113 Z2529 113),(R (R Z7709 u94 94) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3641⟩,⟨⟨(R Z506 u76 76),Z6050,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1343,Z7106,Z1343,Z1343⟩,Z2797,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨(R u79 Z748 79),Z6230,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7246 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3096 u44 44),(R Z4836 u124 124)⟩,⟨⟨(R Z994 u4 4),(R Z6510 u94 94),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨(R u106 Z2169 106),(R (R Z7458 u99 99) u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3317,Z5234⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22640 ok22640)
